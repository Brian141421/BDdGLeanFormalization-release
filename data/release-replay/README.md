# v1.0 finite replay inputs

The release verifier reads two gzip-compressed JSON Lines files. Together
they supply one accepted route for each of the 71,481 keys outside the
proved chunks and pilots. The Lean definition `finalArchiveProvedKeys`
supplies the other 480 keys.

| Input | Routes | Source |
|---|---:|---|
| `strict.jsonl.gz` | 70,930 | One raw historical root per selected key, using the accepted source references from the strict replay scan. Each selected input line was matched to the SHA-256 recorded by that scan. |
| `annotated.jsonl.gz` | 551 | Selected normalized ordinary cubic routes and marked alternatives. These use the cubic plans and normalized records from Packet 21R, the Packet 22–23 legacy replay inputs, and the later checked witness batches. Each line carries its own plans and links. |

From the repository root, run `python tools/verify_finite_replay.py` in PowerShell or Bash. The [Python launcher](../../tools/verify_finite_replay.py) checks both SHA-256 sums and streams the decompressed records directly to Lean.
The executable decodes each line, evaluates `FiniteRoute.check`, and
collects the key from the decoded route. It rejects a parse error or failed
route. It then invokes `checkFinalReplayCoverage` on those keys.
The [Lean statement](../../BDdGLeanFormalization/GeneralDegree/CubicAlternative/QuarticMarkedPilot.lean)
combines those same predicates in `checkFinalReplay` and proves their
mathematical consequence under `ExtendedComputeOK`.

The SHA-256 file identifies the packaged replay inputs. The checker
recomputes route acceptance and coverage from those inputs.

## Verification for the private v1.0 review

On 3 December 2026, the release route predicates accepted all 70,930
strict records in three batches and all 551 selected annotated records.
The Lean coverage check returned `true` for their key union with the
480 proved keys. The union matched the [required-key manifest](CoveredKeys.json)
exactly. The release executable also rejected an altered route and an
incomplete archive. These are executable verification results.
