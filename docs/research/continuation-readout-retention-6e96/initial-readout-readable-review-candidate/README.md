# Initial readout selection: exact readable verifier candidate

This candidate specializes the approved central-9 readable verifier at `14376be39516e60ff41f1954b031edd32e16c356` (SHA256 `a7b4863eb94d8e9036edcb0434ff13a871edd84dafe1ff34d29bca5facd7c24b`) to the actual initial-selection run `48705471207/1`.

The complete verifier is `verify-hosted-initial-readout-selection-readable-2aef5526-48705471207.py`: 16,457 bytes, SHA256 `5e624c7c16a3ae1844dbe0c336622c02d3c8312e7a7fa3a8487d5dd7a3b3b0a2`. The copied audit parser is the exact reviewed `176696a6da381cb97777523f5626c853c7d3463c1970d99b73abde01622496e1` source from proof `2aef552629013e1b14ecb2326714e190bc2d3071`.

Fifteen explicit string substitutions cover 23 positions. They replace identities, source inventory, expected file labels and the manifest/base/control pins. The functions, conditions, source-Git verification, canonical path checks, owned-root exclusion, receipt matching, every-owner fresh audit import requirement, and audit parser invocation remain unchanged. Applying the substitutions in order yields the candidate; reversing them in reverse order recovers every accepted baseline byte.

The exact consumer workflow-control pin is `e192af5936d91b85dcf5ac3ff03b3aa3d5a708ebc39da7f63db4900d5a357599`. The donor's historical `1810ad...` workflow is not the consumer's proof source. Six other driver/config pins are unchanged. All 19 required public proof/source/manifest/parser/control paths have been read and rehashed, and the manifest uses its singular action field with exactly nine implementation roots plus the audit.

Fresh public terminal metadata binds run `48705471207/1`, job `149715400324`, producer `63b69beecdd054b157484c3e001a6afedecaaba6`, the exact initial-selection workflow and branch, and successful build/fresh steps. The original readable artifact is `16484212743`, 1,979,443 bytes, SHA256 `fd08360e909cfe1edf536e6a0d96b6d33c9208ae66fb44a5450498e0077efd3d`. These metadata observations do not replace the verifier's original-ZIP and receipt checks.

The pre-existing exact source-object DB is `/tmp/jain-6e96-initial-2aef-source-objects/source.git`. It was populated with 23 OID-checked original objects before the outage; its readiness report hash is recorded in `binding-metadata.json`. An eventual invocation must pass that repository explicitly via `--git-repo`, along with the actual preserved packet and this exact parser.

The native environment is offline. This preparation executed JavaScript hashes and full forward/reverse textual checks, with public immutable source/API reads. No Python AST check, verifier invocation, archive download, compiler execution or mathematical acceptance is claimed. Independent design review must precede use, and the full actual mathematical contracts remain a separate review.
