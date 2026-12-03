#!/usr/bin/env python3
"""BDdG exact rank verification, pinned to the 387 premises at 887599d.
Run from anywhere. No network access, no Lean installation required.
Completed assertions and cyclic blocks are persisted on disk.
"""
import argparse,contextlib,hashlib,json,math,os,re,shutil,signal,sqlite3,subprocess,sys,time,traceback
from collections import Counter,defaultdict
from pathlib import Path
from backends import binding as b, original, binary

ROOT=Path(__file__).resolve().parent
INPUTS=ROOT/'inputs'
FAMILIES=('original','seed','direct','cyclic','nested')
COUNTS={'original':139,'seed':48,'direct':20,'cyclic':59,'nested':121}
SCHEMA='bdd-387-exact-rank-v1'


def require(ok,msg):b.require(ok,msg)
def atomic_json(path,obj):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True);tmp=path.with_name(path.name+f'.{os.getpid()}.tmp')
    with tmp.open('w',encoding='utf-8',newline='\n') as f:json.dump(obj,f,indent=2,ensure_ascii=False,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
    os.replace(tmp,path)


def source_hash(path):return hashlib.sha256(path.read_bytes()).hexdigest()


def code_fingerprint():
    h=hashlib.sha256();h.update(SCHEMA.encode());h.update(b.COMMIT.encode());h.update(str(b.SEED_IDS).encode())
    for path in sorted([ROOT/'verify_bdd.py',*(ROOT/'backends').glob('*.py'),ROOT/'backends/nested.cpp']):
        h.update(str(path.relative_to(ROOT).as_posix()).encode()+b'\0'+path.read_bytes()+b'\0')
    return h.hexdigest()


def make_jobs(originals,archives,seeds):
    jobs=[]
    for e in originals:
        a={'id':e['id'],'family':'original','prime':e['prime'],'rows':e['rows'],'columns':e['columns'],'target':e['target'],'lean_premise':e['lean_matrix'],'source_sha256':e['data_sha256']}
        jobs.append({'id':e['id'],'family':'original','source':'original/'+e['data'],'source_sha256':e['data_sha256'],'entries':[a],'original_entry':e})
    for c in seeds:
        n=c['n'];i=c['id'];a={'id':f'seed-{i:02d}','family':'seed','prime':2,'rows':math.comb(n,3),'columns':c['target'],'target':c['target'],'lean_premise':f'SeedRankOK {i}','source_sha256':c['sha256']}
        jobs.append({'id':a['id'],'family':'seed','source':'seeds/archived_seed_inputs/'+c['file'],'source_sha256':c['sha256'],'entries':[a],'seed_id':i})
    groups=defaultdict(list)
    for i,e in enumerate(archives):groups[e['literal']].append((i,e))
    for source,entries in groups.items():
        kind=entries[0][1]['kind'];a=[]
        for i,e in entries:
            k,d,r=e['key'];a.append({'id':f'archived-{k}-{d}-{r}','family':kind,'prime':e['p'],'rows':e['ambient_rows'],'columns':e['full_tangent_columns'],'target':e['rank_target'],'lean_premise':f'ArchivedMatrices.archivedRankOK {i}','source_sha256':e['sha256'],'key':e['key'],'order':r})
        jobs.append({'id':Path(source).stem,'family':kind,'source':'archive/'+source,'source_sha256':entries[0][1]['sha256'],'entries':a})
    a=[e for j in jobs for e in j['entries']]
    require(len(a)==len({e['id'] for e in a})==387 and Counter(e['family'] for e in a)==COUNTS,'wrong exact rank census')
    require(len(jobs)==len({j['id'] for j in jobs})==299,'wrong job census')
    return jobs


def job_signature(fingerprint,job):
    return hashlib.sha256((fingerprint+'\n'+json.dumps(job,sort_keys=True,ensure_ascii=True,separators=(',',':'))).encode()).hexdigest()


def ensure_source(job):
    p=(INPUTS/job['source']).resolve();require(p.is_relative_to(INPUTS.resolve()),'source path escapes input bundle');require(source_hash(p)==job['source_sha256'],'source hash changed after validation');return p


@contextlib.contextmanager
def exclusive_lock(path):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('a+b') as f:
        f.seek(0,os.SEEK_END)
        if f.tell()==0:f.write(b'0');f.flush()
        f.seek(0)
        try:
            if os.name=='nt':
                import msvcrt;msvcrt.locking(f.fileno(),msvcrt.LK_NBLCK,1)
            else:
                import fcntl;fcntl.flock(f.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
        except OSError as ex:raise RuntimeError('Another verifier is using this state directory. Use a different --state directory or stop it.') from ex
        try:yield
        finally:
            f.seek(0)
            if os.name=='nt':msvcrt.locking(f.fileno(),msvcrt.LK_UNLCK,1)
            else:fcntl.flock(f.fileno(),fcntl.LOCK_UN)


def open_db(state,fingerprint):
    state.mkdir(parents=True,exist_ok=True);db=sqlite3.connect(state/'ledger.sqlite3',timeout=30)
    db.execute('PRAGMA journal_mode=WAL');db.execute('PRAGMA synchronous=FULL')
    db.execute('CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL)')
    db.execute('CREATE TABLE IF NOT EXISTS results (id TEXT PRIMARY KEY, job TEXT NOT NULL, signature TEXT NOT NULL, record TEXT NOT NULL)')
    db.execute('CREATE TABLE IF NOT EXISTS attempts (job TEXT PRIMARY KEY, status TEXT NOT NULL, detail TEXT NOT NULL, updated REAL NOT NULL)')
    previous=db.execute("SELECT value FROM meta WHERE key='fingerprint'").fetchone()
    if previous and previous[0]!=fingerprint:
        db.close();raise RuntimeError('Ledger belongs to a different verifier code revision. Keep it for reference; choose a fresh --state directory.')
    with db:db.execute("INSERT OR IGNORE INTO meta VALUES ('fingerprint',?)",(fingerprint,));db.execute("INSERT OR IGNORE INTO meta VALUES ('commit',?)",(b.COMMIT,))
    return db


def checked_result(result,job,signature):
    require(result['schema']==SCHEMA and result['commit']==b.COMMIT and result['job']==job['id'] and result['signature']==signature,'result provenance mismatch')
    require(type(result['engine']) is str and bool(result['engine']),'missing computation engine')
    actual=result['assertions'];expected={e['id']:e for e in job['entries']};require(len(actual)==len(expected) and {e['id'] for e in actual}==set(expected),'result assertion census')
    for e in actual:
        spec=expected[e['id']];require(all(e[k]==v for k,v in spec.items()),'result premise metadata mismatch')
        rank=e['rank_lower_bound'];require(type(rank) is int and 0<=rank<=min(e['rows'],e['columns']),'invalid computed rank')
        require(e['status']==('pass' if rank>=e['target'] else 'fail'),'result status not supported by rank')
    return actual


def store_result(db,result,job,signature):
    records=checked_result(result,job,signature)
    with db:
        for r in records:
            # Never downgrade a valid completed assertion if a later retry is interrupted.
            old=db.execute('SELECT record FROM results WHERE id=?',(r['id'],)).fetchone()
            if old and json.loads(old[0])['status']=='pass' and r['status']!='pass':
                raise RuntimeError('A repeated computation contradicted a completed passing rank; investigate before continuing.')
            record={**r,'engine':result['engine'],'seconds':result['seconds'],'job':job['id'],'signature':signature}
            db.execute('INSERT OR REPLACE INTO results VALUES (?,?,?,?)',(r['id'],job['id'],signature,json.dumps(record,sort_keys=True)))
        db.execute('INSERT OR REPLACE INTO attempts VALUES (?,?,?,?)',(job['id'],'pass' if all(r['status']=='pass' for r in records) else 'fail','computed rank result',time.time()))
    return all(r['status']=='pass' for r in records)


def load_records(db,jobs,fingerprint):
    expected={e['id']:(e,j) for j in jobs for e in j['entries']};out={}
    for id_,jobid,sig,txt in db.execute('SELECT id,job,signature,record FROM results'):
        require(id_ in expected,'ledger contains unexpected assertion');e,j=expected[id_];r=json.loads(txt)
        require(jobid==j['id'] and sig==job_signature(fingerprint,j) and all(r[k]==v for k,v in e.items()),'ledger binding mismatch');rank=r['rank_lower_bound'];require(type(rank) is int and 0<=rank<=min(r['rows'],r['columns']) and r['status']==('pass' if rank>=r['target'] else 'fail'),'ledger rank/status mismatch');out[id_]=r
    return out


def report(db,jobs,fingerprint,bindings,state,emit=True):
    records=load_records(db,jobs,fingerprint);all_specs=[e for j in jobs for e in j['entries']];rows=[records.get(e['id'],{**e,'status':'pending'}) for e in all_specs];stats={f:dict(Counter(r['status'] for r in rows if r['family']==f)) for f in FAMILIES};count=Counter(r['status'] for r in rows);passed=count['pass'];attempts={i:{'status':s,'detail':d,'updated':t} for i,s,d,t in db.execute('SELECT job,status,detail,updated FROM attempts')};out={'schema':SCHEMA,'pinned_commit':b.COMMIT,'verifier_sha256':fingerprint,'required_count':387,'verified_count':passed,'all_required_ranks_pass':passed==387 and len(records)==387,'status_counts':dict(count),'families':stats,'source_binding':bindings,'reviewed_semantic_blobs':b.SEMANTIC_BLOBS,'assertions':rows,'attempts':attempts,'trust_boundary':'Exact external finite-field computation and source binding, not Lean kernel proof; does not execute the 71961-key Lean archive checker.'}
    atomic_json(state/'report.json',out)
    if emit:
        print(f'\nRANK COVERAGE {passed}/387; failed {count["fail"]}; pending {count["pending"]}',flush=True)
        for f in FAMILIES:print(f'  {f:9s} {stats[f].get("pass",0):3d}/{COUNTS[f]:3d} passed',flush=True)
        print('ALL REQUIRED RANKS PASS:',out['all_required_ranks_pass'],flush=True)
        print('Report:',state/'report.json',flush=True)
    return out


def worker(job_path,work,signature,cyclic_engine,nested_engine,threads,native):
    with exclusive_lock(work/'worker.lock'):
        return worker_locked(job_path,work,signature,cyclic_engine,nested_engine,threads,native)


def worker_locked(job_path,work,signature,cyclic_engine,nested_engine,threads,native):
    job=json.loads(job_path.read_bytes());require(job_signature(code_fingerprint(),job)==signature,'worker code/metadata fingerprint mismatch');p=ensure_source(job);data=json.loads(p.read_bytes());start=time.monotonic();family=job['family'];entries=job['entries'];print('Job:',job['id'],'source',job['source'],flush=True)
    if family=='original':
        e=job['original_entry'];res=original.verify(INPUTS/'original',e,False,False);ranks={entries[0]['id']:res['rank_lower_bound']};engine='python-exact-binary-or-prime'
    elif family=='seed':ranks={entries[0]['id']:binary.seed(data)};engine='python-packed-GF2'
    else:
        orders=sorted(e['order'] for e in entries)
        if family=='direct':out=binary.direct(data,orders);engine='python-packed-GF2'
        elif family=='cyclic':
            from backends import cyclic
            engine,_=cyclic.select_engine(cyclic_engine);out=cyclic.verify(data,orders,work/'characters',signature,engine,threads);engine='cyclic-'+engine
        else:
            from backends import nested
            if nested_engine=='native':out=nested.verify_native(data,orders,native,work);engine='nested-C++-GF3'
            else:out=nested.verify_python(data,orders);engine='nested-python-GF3'
        ranks={e['id']:out[e['order']] for e in entries}
    require(source_hash(p)==job['source_sha256'],'source changed during computation')
    assertions=[{**e,'rank_lower_bound':int(ranks[e['id']]),'status':'pass' if ranks[e['id']]>=e['target'] else 'fail'} for e in entries]
    res={'schema':SCHEMA,'commit':b.COMMIT,'job':job['id'],'signature':signature,'engine':engine,'seconds':round(time.monotonic()-start,3),'assertions':assertions}
    checked_result(res,job,signature);atomic_json(work/'result.json',res)
    for e in assertions:print(e['status'].upper(),e['id'],e['rank_lower_bound'],'>=',e['target'],flush=True)
    return 0 if all(e['status']=='pass' for e in assertions) else 2


def estimate_mib(job,nested_engine):
    """Scheduling estimate, not an operating-system memory limit."""
    M=max(e['rows'] for e in job['entries']);C=max(e['columns'] for e in job['entries']);f=job['family']
    if f in ('original','seed','direct'):
        return int(128+M*min(M,C)/8/2**20*1.6)
    data=json.loads(ensure_source(job).read_bytes());n,k=data['n'],data['k'];D=k*(n-k)+1
    if f=='cyclic':
        G=data.get('group_order',n);block=math.ceil(M/G)+n*n;rem=max(e['order'] for e in job['entries'])-G*len(data['seeds']);return int(256+12*block*(block+max(0,rem)*D)/2**20+20*M*(k+len(data['seeds'])+len(data['general_points']))/2**20)
    G=data['initial_group'];counts=[[0]*G for _ in range(k+1)];counts[0][0]=1
    for w in data['weights']:
        for d in range(k,0,-1):
            a,c=counts[d],counts[d-1]
            for i,v in enumerate(c):a[i^w]+=v
    lens=counts[k];si=0;seeds=data['accepted'];basis=0
    while G:
        basis+=sum(l*math.ceil(l/64)*16 for l in lens);number=0
        while si<len(seeds) and seeds[si]['group']==G:number+=1;si+=1
        left=[max(0,l-number*D) for l in lens]
        if G==1:break
        G//=2;lens=[left[i]+left[i+G] for i in range(G)]
    ext=sum(math.comb(n,i)*(16+12*i) for i in range(1,k+1));packed=M*D/4*3
    estimate=256+(basis+ext+packed)/2**20
    return int(estimate*(2.5 if nested_engine=='python' else 1.25))


def terminate(proc):
    if proc.poll() is not None:return
    try:
        if os.name=='nt':subprocess.run(['taskkill','/PID',str(proc.pid),'/T','/F'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=10)
        else:os.killpg(proc.pid,signal.SIGTERM)
    except (OSError,subprocess.SubprocessError):proc.terminate()
    try:proc.wait(timeout=5)
    except subprocess.TimeoutExpired:
        if os.name!='nt':
            try:os.killpg(proc.pid,signal.SIGKILL)
            except OSError:pass
        else:proc.kill()
        proc.wait()


def run_scheduler(args,db,jobs,selected,fingerprint,bindings,state):
    # Recover a worker that finished and atomically published its result before
    # the parent committed the ledger (e.g. interrupted after worker exit).
    records=load_records(db,jobs,fingerprint)
    for j in selected:
        sig=job_signature(fingerprint,j);work=state/'jobs'/j['id'];res=work/'result.json'
        if res.exists() and not all(records.get(e['id'],{}).get('status')=='pass' for e in j['entries']):
            try:
                result=json.loads(res.read_bytes());checked_result(result,j,sig)
            except (OSError,ValueError,TypeError,KeyError):print('Ignoring stale/corrupt worker result',j['id'],flush=True)
            else:
                if all(e['status']=='pass' for e in result['assertions']):store_result(db,result,j,sig);print('Recovered completed worker',j['id'],flush=True)
    records=load_records(db,jobs,fingerprint);pending=[j for j in selected if not all(records.get(e['id'],{}).get('status')=='pass' for e in j['entries'])];skipped=len(selected)-len(pending)
    print(f'Selected {sum(len(j["entries"]) for j in selected)} rank assertions in {len(selected)} jobs; {skipped} completed jobs skipped; {len(pending)} to run.',flush=True)
    if not pending:return True
    native=None;nested_engine=args.nested_engine
    if any(j['family']=='nested' for j in pending):
        from backends import nested
        if nested_engine=='auto':nested_engine='native' if shutil.which(args.compiler) else 'python'
        if nested_engine=='native':native=nested.compile_native(ROOT/'backends/nested.cpp',state/'native',args.compiler)
        else:print('NOTICE: Python GF(3) fallback is exact but may be much slower. Install a 64-bit g++ for the native engine.',flush=True)
    if any(j['family']=='cyclic' for j in pending):
        from backends import cyclic
        engine,_=cyclic.select_engine(args.cyclic_engine)
        if engine=='numpy':print('NOTICE: python-flint unavailable/not selected. Exact NumPy elimination is usable, but large cyclic jobs may be very slow.',flush=True)
    if args.order=='small-first':pending.sort(key=lambda j:(max(e['rows'] for e in j['entries']),j['id']))
    elif args.order=='large-first':pending.sort(key=lambda j:(-max(e['rows'] for e in j['entries']),j['id']))
    estimates={j['id']:estimate_mib(j,nested_engine) if args.memory_gib>0 else 0 for j in pending};budget=args.memory_gib*1024;active=[];success=True;finished=0
    def log_progress(a,drain=False):
        chunk=a['reader'].read();a['remainder']+=chunk
        lines=a['remainder'].split(b'\n');a['remainder']=lines.pop()
        if drain and a['remainder']:lines.append(a['remainder']);a['remainder']=b''
        if not args.quiet:
            for line in lines:print(f'[{a["job"]["id"]}] '+line.decode('utf-8','replace'),flush=True)
    def launch(j):
        sig=job_signature(fingerprint,j);work=state/'jobs'/j['id'];work.mkdir(parents=True,exist_ok=True)
        # If a prior parent was forcibly killed, its child may still hold the
        # worker lock. Do not remove its data or start a competing calculation.
        try:
            with exclusive_lock(work/'worker.lock'):
                (work/'result.json').unlink(missing_ok=True);atomic_json(work/'job.json',j)
        except RuntimeError:
            print('BLOCKED',j['id'],': previous worker is still running; rerun after it has exited.',flush=True)
            with db:db.execute('INSERT OR REPLACE INTO attempts VALUES (?,?,?,?)',(j['id'],'blocked','existing worker lock',time.time()))
            return None
        log=work/f'attempt-{time.time_ns()}.log' 
        cmd=[sys.executable,'-u',str(ROOT/'verify_bdd.py'),'_worker',str(work/'job.json'),str(work),sig,'--cyclic-engine',args.cyclic_engine,'--nested-engine',nested_engine,'--threads',str(args.threads)]
        if native:cmd.extend(['--native',str(native)])
        with log.open('wb') as out:
            kw={'creationflags':subprocess.CREATE_NEW_PROCESS_GROUP} if os.name=='nt' else {'start_new_session':True}
            proc=subprocess.Popen(cmd,stdout=out,stderr=subprocess.STDOUT,**kw)
        with db:db.execute('INSERT OR REPLACE INTO attempts VALUES (?,?,?,?)',(j['id'],'running',str(log),time.time()))
        print(f'START {j["id"]}: '+', '.join(e['id'] for e in j['entries'])+(f' (~{estimates[j["id"]]} MiB estimated)' if budget else ''),flush=True)
        return {'job':j,'sig':sig,'work':work,'proc':proc,'log':log,'reader':log.open('rb'),'remainder':b''}
    try:
        while pending or active:
            while pending and len(active)<args.workers:
                used=sum(estimates[x['job']['id']] for x in active);index=next((i for i,j in enumerate(pending) if not budget or used+estimates[j['id']]<=budget),None)
                if index is None:
                    if active:break
                    j=pending.pop(0);success=False;print(f'BLOCKED {j["id"]}: estimated memory exceeds --memory-gib; raise it or omit that limit.',flush=True)
                    with db:db.execute('INSERT OR REPLACE INTO attempts VALUES (?,?,?,?)',(j['id'],'blocked','estimated memory exceeds scheduler budget',time.time()))
                    if args.stop_on_failure:pending.clear();break
                    continue
                a=launch(pending.pop(index))
                if a is None:
                    success=False
                    if args.stop_on_failure:pending.clear();break
                else:active.append(a)
            for a in active[:]:
                log_progress(a);code=a['proc'].poll()
                if code is None:continue
                log_progress(a,True);a['reader'].close();active.remove(a);j=a['job'];ok=False
                try:
                    require(code in (0,2),'worker exit '+str(code));result=json.loads((a['work']/'result.json').read_bytes());ok=store_result(db,result,j,a['sig']);require(ok==(code==0),'exit/result disagreement')
                except (OSError,ValueError,TypeError,KeyError) as ex:
                    print('ERROR',j['id'],str(ex),'log',a['log'],flush=True)
                    with db:db.execute('INSERT OR REPLACE INTO attempts VALUES (?,?,?,?)',(j['id'],'error',str(ex)+'; '+str(a['log']),time.time()))
                finished+=1;success&=ok
                out=report(db,jobs,fingerprint,bindings,state,False);print(f'{"PASS" if ok else "NOT PASSED"} {j["id"]}; global coverage {out["verified_count"]}/387',flush=True)
                if not ok and args.stop_on_failure:pending.clear()
            if active:time.sleep(.25)
    except KeyboardInterrupt:
        print('\nInterrupted. Stopping active workers; completed jobs and cyclic blocks are preserved.',flush=True)
        for a in active:
            terminate(a['proc']);a['reader'].close()
            with db:db.execute('INSERT OR REPLACE INTO attempts VALUES (?,?,?,?)',(a['job']['id'],'interrupted',str(a['log']),time.time()))
        report(db,jobs,fingerprint,bindings,state)
        raise
    finally:
        for a in active:
            terminate(a['proc']);a['reader'].close()
    return success


def select_jobs(jobs,args):
    families=set(args.family or []);families=(families-{'additional'})|({'seed','direct','cyclic','nested'} if 'additional' in families else set());ids=set(args.id or []);known={e['id'] for j in jobs for e in j['entries']}|{j['id'] for j in jobs};require(ids<=known,f'unknown id(s): {sorted(ids-known)}');return [j for j in jobs if (not families and not ids) or j['family'] in families or j['id'] in ids or any(e['id'] in ids for e in j['entries'])]


def main():
    if len(sys.argv)>1 and sys.argv[1]=='_worker':
        p=argparse.ArgumentParser();p.add_argument('job',type=Path);p.add_argument('work',type=Path);p.add_argument('signature');p.add_argument('--cyclic-engine',required=True);p.add_argument('--nested-engine',required=True);p.add_argument('--threads',type=int,required=True);p.add_argument('--native',type=Path);a=p.parse_args(sys.argv[2:]);return worker(a.job,a.work,a.signature,a.cyclic_engine,a.nested_engine,a.threads,a.native)
    p=argparse.ArgumentParser(description=__doc__);sub=p.add_subparsers(dest='command',required=True)
    for name in ('validate','list','status','run'):
        q=sub.add_parser(name);q.add_argument('--state',type=Path,default=ROOT/'verification_state',help='persistent ledger and work directory')
        if name in ('list','run'):
            q.add_argument('--family',action='append',choices=(*FAMILIES,'additional'),help='select families (repeatable); additional means the 248 added ranks');q.add_argument('--id',action='append',help='select a job or rank assertion (repeatable; whole source job is run)')
        if name=='run':
            q.add_argument('--workers',type=int,default=1);q.add_argument('--threads',type=int,default=1,help='FLINT threads per cyclic worker');q.add_argument('--memory-gib',type=float,default=0,help='optional estimated aggregate worker memory budget (0=off)');q.add_argument('--compiler',default='g++');q.add_argument('--nested-engine',choices=('auto','native','python'),default='auto');q.add_argument('--cyclic-engine',choices=('auto','flint','numpy'),default='auto');q.add_argument('--order',choices=('small-first','large-first','manifest'),default='small-first');q.add_argument('--quiet',action='store_true');q.add_argument('--stop-on-failure',action='store_true')
    args=p.parse_args();state=args.state.expanduser().resolve();require(not sys.flags.optimize,'Do not run with python -O: assertions in the retained reference verifier must remain enabled.')
    print('Validating literal source data against commit',b.COMMIT,flush=True);orig,arch,seeds,bindings=b.validate(INPUTS);jobs=make_jobs(orig,arch,seeds);fp=code_fingerprint();print('Source binding PASS:',len(bindings),'pinned Git blobs;',len(orig)+len(arch)+len(seeds),'rank premises;',len(jobs),'jobs.',flush=True)
    if args.command=='validate':
        print('This is source validation only; no rank has been computed.');return 0
    if args.command=='list':
        for j in select_jobs(jobs,args):
            for e in j['entries']:print(f'{e["id"]:29s} {e["family"]:9s} GF({e["prime"]}) {e["rows"]} x {e["columns"]}, rank >= {e["target"]}, job {j["id"]}')
        return 0
    if args.command=='status':
        db=open_db(state,fp)
        try:report(db,jobs,fp,bindings,state)
        finally:db.close()
        return 0
    require(args.workers>=1 and args.threads>=1 and math.isfinite(args.memory_gib) and args.memory_gib>=0,'invalid resource options')
    selected=select_jobs(jobs,args);require(bool(selected),'empty selection')
    with exclusive_lock(state/'run.lock'):
        db=open_db(state,fp)
        try:
            ok=run_scheduler(args,db,jobs,selected,fp,bindings,state);out=report(db,jobs,fp,bindings,state);records=load_records(db,jobs,fp);all_selected=all(records.get(e['id'],{}).get('status')=='pass' for j in selected for e in j['entries']);print('Selected assertions all pass:',all_selected);return 0 if ok and all_selected else 2
        finally:db.close()


if __name__=='__main__':
    try:sys.exit(main())
    except KeyboardInterrupt:sys.exit(130)
    except Exception as e:
        print(f'ERROR: {type(e).__name__}: {e}',file=sys.stderr,flush=True)
        if len(sys.argv)>1 and sys.argv[1]=='_worker':traceback.print_exc()
        sys.exit(1)
