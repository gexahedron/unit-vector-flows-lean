# Selected-section instance visibility repair

This source-only repair is saved at `27c8d2d6d9324f68a64a100d88e7b35532c49afb`, a one-file child of the exact failed proof source `76346cdf54ba0aabcb6d44825fd600c2ab84a3be`. **Compilation remains pending.**

The actual compiler reports that the public scalar Module projections cannot access the private derivative and Jet NormedSpace providers. The patch makes the existing Feature, derivative and Jet providers public while retaining local instance activation and every canonical structure body. Feature is the dependency of the other providers. No scalar action, norm, operator, reference or selected witness is changed. The finite-dimensional proof and Module projection bodies remain byte-identical; its downstream mismatch is expected to resolve once the provider definitions elaborate, but this packet does not claim that compiler result.

The existing nonnegativity premise of `genericChosen` remains in exactly the same position and with exactly the same type. Its unused binder is renamed from `hδ` to `_hδ`, together with the original `clear` command. The complete immutable caller scan finds two actual calls, both positional, and only definition/audit-name references otherwise. No current caller needs an API edit.

`source.diff` contains the entire five-line replacement. Reversing precisely those edits recovers every byte of the original file. `immutable-caller-scan.txt` preserves the full read-only Git result with lazy fetching disabled. `review.json` binds the exact source, actual complete compiler output, caller inventory and limitations. This is an author change-and-caller review; independent source review and the unchanged hosted fresh gate remain separate requirements.
