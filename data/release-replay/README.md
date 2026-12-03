# v1.0 finite replay inputs

The release verifier reads two gzip-compressed JSON Lines files. Together
they supply one accepted route for each of the 71,481 keys outside the
proved chunks and pilots. The Lean definition `finalArchiveProvedKeys`
supplies the other 480 keys.

| Input | Routes | Source |
|---|---:|---|
| `strict.jsonl.gz` | 70,930 | One raw historical root per selected key, using the accepted source references from the strict replay scan. Each selected input line was matched to the SHA-256 recorded by that scan. |
| `annotated.jsonl.gz` | 551 | Selected normalized ordinary cubic routes and alternatives with correlated configurations. Each line carries its own plans and links. |

From the repository root, run `python tools/verify_finite_replay.py` in PowerShell or Bash. The [Python launcher](../../tools/verify_finite_replay.py) checks both SHA-256 sums and streams the decompressed records directly to Lean.
The executable decodes each line, evaluates `FiniteRoute.check`, and
collects the key from the decoded route. It rejects a parse error or failed
route. It then invokes `checkFinalReplayCoverage` on those keys.
The [Lean statement](../../BDdGLeanFormalization/GeneralDegree/CubicAlternative/QuarticMarkedPilot.lean)
combines those same predicates in `checkFinalReplay` and proves their
mathematical consequence under `ExtendedComputeOK`.

The SHA-256 file identifies the packaged replay inputs. The checker
recomputes route acceptance and coverage from those inputs.

## Reproduction on a fresh clone

On 3 December 2026, a fresh public clone of `v1.0` at commit
`0a9ade101e84d4a0659ddd05ea3c2f8053fdf6db` passed both Lake builds and
the single advertised replay command. The run used Lean 4.36.0 on Linux x86-64
with a four-CPU quota and 32 GiB of memory. Dependencies and previously
built project artifacts were staged from a checkout with byte-identical Lean
sources and Lake configuration. Both build timings are for cached builds.

| Command | Wall time |
|---|---:|
| `lake build` (cached) | 6.8 s |
| `lake --wfail build` (cached) | 4.6 s |
| `python tools/verify_finite_replay.py` | 25 min 13 s |
| `lake env lean --run tools/ExportFiniteReplayKeys.lean --test-coverage` | 11.5 s |

These times exclude cloning and staging the caches. The replay initially
shared the runner with a separate build attempt. It
checked both archive hashes and printed:

```text
Accepted 71481 routes. All 71961 required keys are covered.
```

The earlier review ran the strict routes in three batches and checked the
annotated routes separately. It also checked the exact union against the
[required-key manifest](CoveredKeys.json) and tested rejection of an altered
route and an incomplete archive.
