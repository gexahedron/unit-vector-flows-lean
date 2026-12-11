# Preserve the retained data while introducing the point variable

The original HALF23 build now compiles CentreCovariance. Its final HalfStripSymbol owner fails because the next `intro` names a goal-local frame definition `z`, then names the recovered coordinate function `hz`. Both signed theorem statements put four `let` expressions between the retained neck proof and the quantified point.

This proposal makes the same two proof-local corrections: introduce the neck proof, reduce those goal lets, then introduce the point and its membership/side hypotheses. Every byte outside the two `intro` replacements is unchanged. Both complete public theorem headers and the existing scalar majorant/readback helpers are unchanged. The original Q, C, T, radius, weight, Hamiltonian, physical germ, complete half-strips and full-jet errors stay fixed.

The exact failure is bound at `8b414ed25167ece6f9903d418bb274d0adf36fed`; the selected diagnostics and original record hashes are referenced in REPAIR.json. Pinned Lean's introduction code confirms that a let binder consumes an introduction name. This is a source diagnosis and proposed repair, not a successful compiler run.

The existing 12-root fresh scope and exhaustive audit/parser remain mandatory. Action #213 stays Open. No complete original runtime record or archive is copied here.
