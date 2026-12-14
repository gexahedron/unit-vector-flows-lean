# Checking Jain’s first conjecture with Lean Comparator

[Challenge.lean](Challenge.lean) poses the graph problem using only Mathlib imports. Read it first. It specifies arbitrary finite vertex and edge types, the cut condition, vectors in real Euclidean three-space, unit norms and equality of incoming and outgoing sums. It introduces no assumption about the analytic proof.

The [configuration](../comparator.json) asks Lean 4.36.0 to compare the statement of `JainFirst.jainFirstConjecture` with that challenge, check its transitive axioms against `propext`, `Quot.sound` and `Classical.choice`, and replay the proof with Lean’s kernel. There are no definition holes. The [solution](../JainFirst/Unconditional/FinalTheorem/Main.lean) is the original theorem.

The challenge has one deliberate `sorry`. [NegativeControl.lean](NegativeControl.lean) is a second, deliberately unproved input that uses the project’s actual [graph definitions](../JainFirst/Graph.lean). This tests whether the comparison reaches the axiom check and rejects `sorryAx`. Neither file is imported by the proof. The separate [audit](../JainFirst/Unconditional/FinalTheorem/Audit.lean) also checks an expanded statement with explicit sums and traces the geometric results used in the proof.

## Verification on 14 December 2026

**Two independent kernels accepted the exported proof.** `lake comparator` [matched the theorem to the challenge and checked the axiom list](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean#L514-L527) before starting Lean’s default kernel. We stopped that replay after 35 minutes. Lake reports the termination signal (SIGTERM, exit 143) as a rejection. The default kernel gave no proof verdict.

The command `python3 comparator/run.py --check bundle` ran on Linux with Lean 4.36.0 and bubblewrap 0.8.0. Comparator first rejected the deliberately unproved control for `sorryAx` (exit 1). The two kernels below ran alongside Comparator on the same 3,768,329,951-byte solution export. Times exclude the control and transfer.

| Checker | Deliberately unproved control | Proof | Elapsed |
| --- | --- | --- | --- |
| con-leche `--verified`, 64 workers | Declined the target because of `sorryAx` (exit 2) | Accepted 180,339 declarations (exit 0) | 4 min 48 s |
| Nanoda, 96 workers | Rejected `sorryAx` (exit 1) | Accepted (exit 0) | 9 min 7 s |

The [Lean proof](https://github.com/gexahedron/unit-vector-flows-lean/commit/d88f2321c291f0e6ff3393016f6b7f801d660a8a) was unchanged in the [export checkout](https://github.com/gexahedron/unit-vector-flows-lean/commit/f8e7788008bc921a5e61f8cb1534d1efc9a6ba6f). The [driver and test inputs](https://github.com/gexahedron/unit-vector-flows-lean/tree/d4fbf06281b8ef01b18ff9900d9c2159a86c7dd7/comparator) match the files used for export. Two exports on macOS (arm64) and the copies checked on Linux (x86-64) gave the same SHA-256 digests for the uncompressed files.

```text
87344566f65e7aa9eb48dea3f6e3cf8fbe7d8e31594e1724ae4df13af66afb73  challenge.ndjson
b8f382bd08b76ed37f723f9f7d2439db58ff098e76c935fc5b21b209fe009f32  negative.ndjson
851a4c5ec9c83011fdcd1f40be7a94460590248318e319dba0c9723cd0ea933b  solution.ndjson
```

## Direct check on Linux

Use a trusted copy of this driver, configuration, challenge and pinned toolchain. Use a dedicated checkout with a compatible build of the final theorem as described in [the build guide](../docs/build-cache.md). The runner checks for the final module before starting a source build to avoid an accidental cold rebuild.

Install Python 3, Git and bubblewrap with support for `--clearenv` and user namespaces. Bubblewrap 0.8.0 worked in the Linux test. From the repository root run

```sh
python3 comparator/run.py
```

The runner stages the challenge under the pinned Lake library and invokes `lake comparator` with its standard sandbox. The ordinary project build does not depend on these fixtures. Use a checkout with no other writers. The runner refuses to overwrite a staged source and removes its own unchanged copy when it exits. Pass `--paranoid` to request the five additional checkers bundled with Lean.

## Export and check on separate machines

This mode supports a trusted Mac build and a Linux verifier with more memory. It also checks the negative control. Use an isolated checkout with a verified warm dependency baseline. From the root of the source checkout, choose a **new** directory outside the repository.

```sh
python3 comparator/run.py --export ../jain-exports
cat ../jain-exports/exported.sha256
```

The driver uses [local_ci.py](../tools/lean/local_ci.py) for the three modules. It calls the pinned `leanexport` with the declarations selected by Lake’s [Comparator implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean), streams the results into gzip files and writes both sets of SHA-256 digests. Successful export alone gives no verdict.

Transfer the whole export directory to Linux. Use the same trusted versions of `comparator/run.py`, `comparator.json` and `lean-toolchain` there. No project build or Mathlib checkout is needed on that machine. Check the digest list against the one from the producer through a trusted channel. Checksums shipped with the files detect corruption but cannot authenticate their origin.

```sh
python3 comparator/run.py --check ../jain-exports
```

Allow about 4 GB of free temporary storage for decompression in addition to the compressed inputs. Set `TMPDIR` to a suitable volume if necessary. The driver checks the policy, both digest lists and the negative control before asking Lake to judge the solution. A rejection of the control for a different reason stops the run. The two comparisons use the same challenge.

```sh
lake comparator --challenge-from-export=challenge.ndjson --solution-from-export=negative.ndjson
lake comparator --challenge-from-export=challenge.ndjson --solution-from-export=solution.ndjson
```

These last commands show what the runner invokes on the unpacked inputs. The first should exit 1 with `Illegal axiom detected: 'sorryAx'`. The second should exit 0 with `Your solution is okay!`. In this mode Lake judges the supplied exports. Reproduce the exports or use the direct check to establish the connection to a particular source checkout. The [fresh compilation and declaration audits](../docs/validation/jain-first-ea58/README.md) are complementary checks.

To test just the runner’s safeguards, run `python3 -B -m unittest discover -s comparator` from the repository root.

## Parallel replay

Lean 4.36.0 [runs the checkers in sequence](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean#L463-L472). Its [default replay](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Replay.lean#L176-L192) checks one declaration at a time. The two parallel runs above used the bundled binaries directly, each inside a separate bubblewrap sandbox with no network and read-only input. They check the proof. Comparator also checks that the proof answers the challenge.

To reproduce the parallel runs, make the verified, uncompressed `solution.ndjson` available as `/tmp/input.ndjson` inside the sandbox. Run `con-leche --verified --jobs=64 --progress=20000 /tmp/input.ndjson` and `nanoda_bin /tmp/config.json`. Use the following [Nanoda settings](https://github.com/ammkrn/nanoda_lib#configuration-options) in `/tmp/config.json`.

```json
{
  "export_file_path": "/tmp/input.ndjson",
  "use_stdin": false,
  "num_threads": 96,
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true
}
```

For the negative control, mount `negative.ndjson` at the same input path. On a smaller machine, reduce `--jobs` and `num_threads`.
