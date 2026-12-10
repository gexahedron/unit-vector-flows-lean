# Bounded paper revision review

Baseline: `717b24503cb7d36351ad7780c12c8680666de581`, `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`.

`replacements.json` contains exact old/new TeX strings and reasons. `candidate.tex` applies all seven replacements to the complete baseline paper. No theorem labels, displayed equation labels, bibliography keys, theorem statements, field definitions or algebraic proof route were changed.

## Convention audit

- Ivan Smith, [A symplectic prolegomenon](https://arxiv.org/abs/1401.0269), sections 3.1, 3.3.4 and 3.4.1, treats strip counts modulo translation, the curvature obstruction from Maslov-two discs, equal-potential pairs, and the additional role of an energy bound in finiteness. This supports distinguishing the cochain space and its counting operator from a square-zero complex, and naming all the inputs to finite counts.
- Evans–Lekili, [Floer cohomology of the Chiang Lagrangian](https://arxiv.org/abs/1401.4073), Definition 1.1.1 and Lemma 3.3.1, uses homogeneous Lagrangians and boundary-generating holomorphic vector fields to prove regularity. The paper's existing citation to that lemma is appropriate. The triangle orbit in the product of three spheres is not being identified with the Chiang Lagrangian in projective three-space; no such identification should be introduced.
- Jack Smith, [Floer cohomology of Platonic Lagrangians](https://arxiv.org/abs/1510.08031), sections 4.1–4.2, distinguishes unparametrized Maslov-two discs, the once-marked moduli space and its evaluation map. The present paper already states these point constraints accurately. No imported axial-disc classification is needed for the limited revisions here.

The baseline paper contains no uses of native, packet, readout or certificate. Its custom terms `disc weight`, `weighted Lagrangian` and its labelled mapping-cone classes are introduced explicitly. The names equilateral-triangle Lagrangian and antidiagonal sphere are defined when first used. `Maslov-two discs` is preferable to the existing heading `Minimal discs` because it specifies the exact index used.

The replacements keep the rational function field, full signed labelled classes, side labels, full end chords, fixed boundary structures and original count matrices. They do not replace the kernel/image argument or introduce a Fukaya-category, Novikov-field or pearl-complex dependency.

## Exact geometric simplification expressed in prose

The revised boundary paragraph applies the parity theorem to each compactified class fibre. It still requires the actual gluing collars, boundary exhaustion and original topology; a formalization status claim is not inserted into the paper.

The inserted disc paragraph assumes the corrected-strip class identity, compares with the same-ended stationary strip, and deduces full index two and energy 2pi. These conclusions hold at the class identity's existing threshold. It does not assert a new construction of the corrected family or discard its continuity, injectivity, openness or endpoint convergence obligations.

## Selected comparison Hamiltonians

At zero neck, `g(0)=0` makes the displayed auxiliary Hamiltonian zero for every relative parameter. At a fixed relative parameter and large neck, `g=1` and `alpha` tends to zero. Recentring the left and right windows recovers respectively the already selected plus and minus Hamiltonian families; the other translated contribution leaves each compact window because the auxiliary families have the stated stationary tails. The bounded replacement states this fixed-parameter quantifier and keeps the selected members fixed.

This statement should not be read as uniform convergence for arbitrary unbounded relative parameters `c(T)`: such a claim is neither needed nor inserted. The following curvature estimate already bounds the relative parameter norms before asserting a common allowance. The compact fixed-boundary comparisons remain the separate construction in the next paragraph.

## Validation

All seven exact search strings occurred once in the baseline. The candidate is an editorial/mathematical-prose proposal, not a compiled PDF or new Lean proof. The final integration should render the TeX and compare labels/cross-references. The immutable source audit for the collar/parity reuse is saved separately on `codex/simplify-external-reuse-2653`.
