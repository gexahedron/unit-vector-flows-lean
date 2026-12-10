# Actual ordinary comparison on growing overlaps

Status: source candidate, UNCOMPILED and not proof acceptance. The full action `continuation-maps--breaking-sliced-inverse` in issue #213 remains Open.

The two new theorems extend the physical ordinary-component comparison from the saved narrow splice window to `|s ± R/2| ≤ R/4`. They retain the original actual preglue, source translation `±R`, original endpoint-rate supplier and exact collar. One positive rate strictly above the original weight and one bound are chosen before the neck length.

The proof splits the *closed* window `|s ± R/2| ≤ 1` from its strict complement. In the ordinary region, the original `beyond` equality gives a neighborhood germ and hence zero ambient difference and full derivative. In the central region, the original `central` equality gives a neighborhood germ; the two matched complete time-dependent chord profiles cancel in value and in their full first derivatives. Both tail coordinates have absolute value at least `R/4`. Taking the minimum of the two obtained rates retains positivity and the strict original weight gap.

This file proves neither boundary trace transport nor a completed Sobolev comparison/inverse. It is intended to supply the expanding overlap needed for long cutoffs; the existing same-Q finite recovery and coefficient estimates must subsequently be instantiated on that overlap. No blueprint or paper status has changed.

Base: independently source-reviewed ordinary-splice checkpoint `8d7032bccce47558ddc5b85416777ad322d7ed07` (itself still uncompiled). This source-only document subtree does not change its seven implementation/audit roots or contribution manifest.

Source `JainFirst/Unconditional/ContinuationPreglueResidual/AmbientOrdinaryGrowingOverlap.lean`:
- SHA256 `6cef30a2245eb6ef7075e51f5015156406fade969f8efd3cfe1140c963a3458e`
- Git blob `9f33538ea6a5f6667589eb2d8beb54f2f370cdea`
- 15448 UTF-8 bytes, 304 physical lines ending in LF.
- Two public theorem heads, three private helper theorems.
- No axiom, sorry or admission introduced.

Compiler checks and exhaustive actual-environment audits remain required before production acceptance.
