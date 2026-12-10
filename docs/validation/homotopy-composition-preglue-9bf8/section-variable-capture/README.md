# Section-variable capture diagnostic

This evidence isolates the elaboration failure found while checking the composition preglue. It is a compiler diagnostic, not acceptance evidence for a theorem.

The failing and passing examples differ in one line. Both declare `n : Nat` and local notation `Amb := Fin n`. The failing example uses `variable (input : Amb)`; the passing example writes the original type explicitly as `variable (input : Fin n)`. On the pinned Lean 4.36.0 compiler, the first form prints `input : Fin sorry` and later declarations report a recovered `sorry`. The explicit form passes with warnings treated as errors.

## Recorded checks

- Lean version: 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Compiler SHA256: `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
- Unchanged common gate SHA256: `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.
- Shared gate: one worker, 512 MiB. Arguments: `-DwarningAsError=true -j1 -M512`.
- Failing example exit status: 1.
- Explicit-type example exit status: 0.

The complete sources, command arguments, output text, and SHA256 hashes are in `diagnostic.json`. The two text files preserve executable Lean source without placing the failing example under a production Lean root.

## Consequence for the formalization

The original selected-data module used variable-dependent notation inside later `variable` command types: the selected families referred to `WB` and `A`, while endpoint and index variables referred to chord and strip notation. Inlining those expressions in the variable-command types preserves the exact retained data, comparison families, chords, and index functions. It adds no premise and changes no proof option or mathematical contract.

A separate reduced check of the actual native `MatchedPair` carrier passed after only inlining `WB` and `A` in the two family-variable types, using the unchanged gate at 4096 MiB and the original source options. The carrier then registered under its intended full name and printed the original two-strip Sigma type without a recovered `sorry`.

The complete Selected/Main/Audit fresh checks and independent original-contract review are still required. This diagnostic explains a recovered elaboration term; it does not establish a mathematical axiom, a manuscript mismatch, or proof acceptance.
