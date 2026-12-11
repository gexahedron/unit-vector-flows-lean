# Independent unbroken homotopy convergence subcheck

Base checkout: `/Users/n.ulyanov/.codex/worktrees/proof-reduction-20261211-b3c/unit-vector-flows-lean`, base `5540b7a7cd6707adc3952da36af914702e7d9579`.

Scope: the retirement of `continuation-homotopies--parameter-unbroken-convergence`; read-only raw-contract/source-body check. No code from the author was run, no Lean/Lake process was started, and no canonical file was edited. This subcheck is conditional on the parent referee's verification of the full varying-datum near-chord argument A.

Verdict: **ESTABLISHED conditional on A's stated dependent-family near-chord deduction, with the explicit all-tolerances exhaustion clause retained.** B itself needs no new independent analytic or topological supplier. It does not assert weighted chart convergence, native atlas convergence, energy convergence, or full topology construction.

## Original contract and scope

The raw node in `blueprint/milestones.json` says exactly:

> If the retained extraction subsequence has one central native level (tau-infinity,u), with tau-infinity finite, and no bubbles or additional levels, then along that subsequence tau-k tends to tau-infinity and the original unshifted maps u-k tend uniformly on the compactified square to u.

Its assumptions require the original selected family and complete endpoints, the canonical unshifted central level, convergence along the already extracted subsequence, and derived uniform tail control rather than solution-dependent end constants. No weighted-chart conclusion occurs. The proposed conclusion has exactly this strength.

`parameter-equation-passage` explicitly supplies local uniform convergence on the closed strip (and all derivatives) on the already selected subsequence. `parameter-ordered-levels` supplies the finite parameter limit and fixed original extraction. The precise raw template `OrderedLevels/Interfaces.lean:92-95` is all-eta LevelsExhaust: for every eta>0 there exist R and eventual n such that every radius-two window far from all retained centres has mass below eta. B requires this full clause. Merely excluding masses above one fixed hbar would not suffice.

## Exact finite-parameter tails

A convergent finite nonnegative tau sequence is eventually bounded by one T0. For every retained c*, `NativeRelativeContinuationMovingRelative.lean:112-115` supplies exact autonomous A coefficients on `(-infinity,-tau] union [tau+1,infinity)`. Its only neck restriction is `0 <= tau`; it works for short and zero necks too, and places no restriction on c*.

`ContinuationHomotopySmallEnergy/TranslatedTracks.lean:198-216` gives the same original starting lower support on both rays. Thus after discarding a finite initial segment, all n have exactly the same autonomous datum and the same two labels on `s<=-T0` and `s>=T0+1`. The upper brane is the original fixed one. No limiting-coefficient substitute is used.

The raw endpoint passage is genuinely dependent in D: `ContinuationEndWindowPassage/PaperInterface.lean:73-87` quantifies `D : Nat -> ContinuationData`, all actual lower/upper families, endpoints and their native maps, requiring only eventual exactness on each shifted compact window. This supports A's stated repair; B does not misapply the fixed-D outer wrapper in Neck.lean.

For the retained cylindrical A, zero endpoint Hamiltonian is available literally: `ContinuationCentralEquationPassage/CylindricalTailRealization.lean:289` uses `retainedData_hamiltonian_zero hQ W s p b`; the finite complete-chord carrier is `:250-257` with the original proper-stage hypothesis `edge notin s`, including base stage.

## Tail-label argument independent of rates

For an arbitrary epsilon smaller than half the finite full-chord separation, A's dependent near-chord argument gives one R and one eventual n threshold such that every exterior slice is epsilon-close to some complete starting chord. In the one-central-level case every escaping slice has distance to the single centre zero tending to infinity. B uses no total neck-energy estimate.

For each n separately the strip definition (`Floer/ContinuationCore.lean:91-105`) includes an actual continuous compactified map with the exact two endpoint columns. The generic slice lemmas have no special datum restriction:

- `ContinuationChordMatching/Neck.lean:82-83`: the actual slice path is continuous;
- `:86-93`: that n-th path tends to its output at negative infinity;
- `:96-103`: it tends to its input at positive infinity.

Apply these lemmas to `D := D n` separately; no family continuity adapter or uniform endpoint rate is needed. Given a negative slice s<=-R, choose a<=s sufficiently far toward negative infinity so the n-th slice at a is epsilon-close to the prescribed original output chord. Every slice in [a,s] remains in the same exterior near-chord region. `Generic.lean:72-112` forces the chord label near s to equal that endpoint. Choose b>=s on the positive side and repeat. The choices a and b may depend on n,s; that does not alter the uniform exterior estimate at s. Epsilon may be arbitrarily small, below the fixed separation bound.

This proves eventual uniform control of both full tails by the original full chord paths. All auxiliary subsequences needed to prove near-chord control occur only inside contradictions; the asserted tail estimate holds eventually on the entire original extraction subsequence.

## Compactified-square estimate

Matching A identifies the completed central level's endpoint paths with the original paths. Choose R large enough for its own two tails to lie within a chosen tolerance of those paths, and large enough for the just-derived uniform source-tail estimate. On the compact central rectangle use the original local uniform convergence from the retained extraction. On each tail use the triangle inequality through its fixed full chord path. The two infinite columns are literally equal to those same paths by the ContinuationStrip fields. Every point of the compactified square is in one of these regions. This gives uniform square convergence, including the transverse boundary edges and infinite columns. Parameter convergence is already retained. No further subsequence is selected as output.

## Supplier accounting and consumers

The raw B prerequisites are exactly:

1. `parameter-ordered-levels`;
2. `parameter-level-chord-matching`;
3. `central-level-chord-ends`;
4. `end-jets`;
5. `parameter-sections`.

Expanding A's original prerequisites and taking the union gives exactly the author's proposed five suppliers:

- `continuation-homotopies--parameter-ordered-levels`;
- `continuation-maps--central-removable-singularities`;
- `continuation-maps--central-level-chord-ends`;
- `continuation-analysis--end-jets`;
- `continuation-analysis--parameter-sections`.

At this base, central-removal, chord-end completion, end-jets, and parameter-data have status proved. Ordered-levels and parameter-sections remain Open and must be explicitly forwarded unchanged; ordered-levels retains the Open equation-passage supplier and its unchanged ancestry; parameter-confinement and parameter-small-energy are already Proved at this base. The proof of C0 convergence needs no new uniform end-jet estimate. Keeping end-jets and parameter-sections in the replacement union preserves the old dependency ancestry without pretending to close those producers.

I independently enumerated consumers in raw milestones JSON: the only two are `continuation-homotopies--parameter-convergence-topology` and `continuation-homotopies--end-breaking-preglue-error`. Replace B in each by that five-node union, preserving all other existing prerequisites and the full original B conclusion as a deduction. Topology construction remains Open; uniform C0 maps and tau convergence do not establish its exact convergence relation/native atlas agreement.

Adapter cost specifically for B: finite-parameter eventual boundedness and exact-ray bookkeeping; use of A's dependent-family near-chord proof; per-n generic slice/endpoint lemmas; one compact-rectangle/two-tail estimate. These are explicit deductions, not a new independent Open obligation. The net Open contribution of B is -1 if A's supplier audit is accepted. No claim is made here about a fresh kernel-checked exported wrapper.
