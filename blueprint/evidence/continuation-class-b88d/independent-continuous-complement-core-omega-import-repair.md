# Independent import-only correction

Source: JainFirst/Unconditional/ContinuationLevelClass/ContinuousComplementCutReadings.lean.
Old blob: 05ff6583a089f0161a7be6a02bc8052888ee8991.
Final blob: 0a4122b1fdff2df03b7a0891abaf2d64adfd7778.

The complete before and after sources were fetched independently. The final text is exactly the old text with the single import Mathlib.Tactic.Omega replaced by Lean.Elab.Tactic.Omega. Every theorem statement, proof, private helper, option, and axiom print is byte-identical.

The former path does not exist at the repository's pinned mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842; this was confirmed by the GitHub contents API and the pinned local source file list. The replacement exists at the pinned Lean toolchain v4.36.0: leanprover/lean4 src/Lean/Elab/Tactic/Omega.lean, blob708d3657f2995a06b489e781f8739c80c7b7b8b1. Its public import is Lean.Elab.Tactic.Omega.Frontend.

This resolves the concrete import-path defect without altering any mathematical contract or using accidental transitive tactic visibility. The new source's computed Git blob identity matches 0a4122b1fdff2df03b7a0891abaf2d64adfd7778. Compiler acceptance remains pending. The upcoming forest/collar inventory is bound to this final source, not05ff.
