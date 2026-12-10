# Original ordinary symbol comparison on the whole half-strip

Status: **UNCOMPILED research source; independent review pending.** This checkpoint adds one owner under action `continuation-maps--breaking-sliced-inverse` (#213). It does not change production, a contribution manifest, a workflow, or the blueprint.

## Exact result

`NativeContinuationPreglueOrdinaryHalfStripSymbol.lean` contains two public theorems:

- `exists_negative_originalOrdinary_halfStrip_symbol_small` applies on every interior point with `z.1 ≤ -(R / 4)`, using the original source shift `+R`.
- `exists_positive_originalOrdinary_halfStrip_symbol_small` applies on every interior point with `R / 4 ≤ z.1`, using the original source shift `-R`.

Both use the original ordinary section `C`, its original completed weight `δ` and tube radius, the same already fixed finite recovery `Q`, and the actual member `W = T.frames R hR` of the original preglue frame family. They choose a positive constant `B` before the accuracy `ε` and before `R`. For every positive `ε`, eventually every admissible neck has smooth actual frame fields `M,N` on the indicated half-strip, with

\[
\|M\|+\|DM\|\leq B,\qquad
\|N\|+\|DN\|\leq B,
\qquad \|J_M\|,\|J_N\|\leq B.
\]

Here `J_M` and `J_N` are the literal production `stripFibreJetField` values, including the source derivatives of the frames. For every raw jet `j`, the two conclusions are

\[
\|D_{\rm pre}(J_Mj)-M(D_{\rm ord}j)\|\leq\varepsilon\|j\|,
\qquad
\|D_{\rm ord}(J_Nj)-N(D_{\rm pre}j)\|\leq\varepsilon\|j\|.
\]

`Dpre` is the actual four-term `spatialCoefficientFirstJet` at `W.background z,0,0`. `Dord` is the original `ordinaryFiniteFirstJet` at the literal shifted source and original ordinary centre coordinate `0,0`. These two expressions are functions of a raw jet. This source does not silently give them a continuous-linear-map type. Only the frame fields and their genuine production jet lifts use operator norms.

## Same initial recovery and exact premises

There is no `choose`, new recovery `obtain`, or replacement chart in either theorem. The inputs retain precisely these projections of the stronger initial recovery supplier:

1. `ρ > 0` and one fixed global function `Q`.
2. `hRecover`: for every original compact source point and every sufficiently close physical point, this same `Q` belongs to the ball of the original `C.tube.radius`, and its literal original compact tube reads back that physical point.
3. `Brec > 0` and `hRecovery`: the regional first-jet estimate and smoothness for that same `Q`, every source translation, and every smooth ambient difference of norm at most `ρ/2`.

These are projections of `exists_originalOrdinary_regionalRecovery_withTrace` at the original joint choice of `ρ,U,Q,B,ε`. Its regional tuple also contains a pointwise physical-readback conclusion; projecting its first two entries supplies `hRecovery` here. The global `hRecover` is retained separately from that same tuple. This is not an assertion that an arbitrary previously chosen weak recovery can be enriched. The unused open-set, zero, and trace certificates stay available to other clients of that initial choice; they are not hypotheses of this interior estimate.

The other premises are the actual `NegativeBreakingFrames` or `PositiveBreakingFrames`, the original `EndpointRateSupplier` at `δ`, the corresponding full exact collar, and the explicit original ordinary Hamiltonian equality `hH`. The geometry is the existing sphere-product graph target. The finite preglue feature space and coordinate space are finite-dimensional, as in the existing suppliers used here.

## Derivation and uniformity

The original regional finite-readout theorem supplies an auxiliary estimation radius and a constant `Bframe`, uniformly before every member of the fixed preglue family, source shift, and local displacement. The whole-half-strip ambient comparison supplies

\[
a(R)=B_a e^{-\mathrm{rate}_a R/4},\qquad
\|e(z)\|+\|De(z)\|\leq a(R),
\]

with a positive rate above the original weight. The same initial recovery estimate therefore gives

\[
q(R)=B_{\rm rec}a(R),\qquad
\|\xi(z)\|+\|D\xi(z)\|\leq q(R).
\]

For large necks this is less than both existing estimation radii and `1`. Taking `B = 2 * Bframe` proves the two full frame bounds. The production `norm_stripFibreJetField_le` immediately proves the corresponding full jet-lift bounds. No bound for these actual fields is assumed.

`AmbientGlobal` supplies an independent positive rate, also above the original weight, and

\[
p(R)=B_p e^{-\mathrm{rate}_p R/2}
\]

bounding the norm of the actual embedded continuation residual at every interior point. The two rates need not agree. The original preglue residual is retained throughout the covariance calculation; it is not set to zero on the splice.

`exists_originalOrdinary_centreCovariance_bound` supplies both actual full-jet covariance inequalities with their two reader corrections and original-centre coefficient difference. The private real-order helper bounds both displayed factors by

\[
B\big((1+B^2)p(R)+q(R)\big).
\]

Thus one scalar function

\[
\operatorname{error}(R)
=B_{\rm cov}B\big((1+B^2)p(R)+q(R)\big)
\]

tends to zero. The final eventual threshold enforces `error(R) < ε`, the original recovery smallness condition, both finite estimation radii, and `R ≥ 4`. The factor `B` itself was chosen earlier and does not depend on `ε` or `R`.

## Physical germ and full collar

The actual ambient difference is smooth at each interior point by the accepted original Recovery owner's private `ambient_translatedDifference_contDiffAt`, made available by a direct `import all` of that owner. Its proof already contains the diagnosed explicit strip-membership normalization. The positive application also explicitly normalizes `q - (R,0)` to `q + (-R,0)` in the entire function goal.

Continuity of this actual difference gives a source neighborhood on which its norm is below `ρ`. At every point of that neighborhood, `hRecover` and the literal `C.tube.compactTube_pullback` plus `C.compactTube_eq` give exact physical readback. This proves the source germ required by covariance without importing the unfinished local-frame/trace package or assuming physical equality as a new premise. The neighborhood is not required to stay in a closed splice window.

For `R ≥ 4`, the whole negative half-strip lies in `Iic 0`; the whole positive half-strip lies in `Ici 1`. The proof uses `hcol.coefficients` on those exact full production collar domains. It does not extrapolate a width-one or width-two `splice_exact` statement. All physical maps, shifts, coefficients, and frame fields appearing in covariance are the same ones in the conclusion.

## Checks and remaining work

The source has two public theorem heads, two private theorem helpers, one named local proper-space instance, and the local exponent `Fact` instance. No source-written axiom, `sorry`, unsafe declaration, witness choice, coefficient-bound premise, or inverse premise is introduced. The proof-only hypotheses `hρ`, `hRecover`, `hBrec`, and `hRecovery` are retained by explicit `include` commands. `hH`, `hRate`, and `hcol` are declaration-local binders. Ambient variable commands spell the original sphere-product model and target literally, avoiding the previously diagnosed captured-notation binder pattern.

The two direct readout/covariance research dependencies and the global residual dependency have not thereby become compiler accepted. The current repaired whole-half-strip ambient source is independently source-reviewed; its gate status is separate. The new source has not been compiled. Its direct `import all` also means the accepted Recovery owner's private smoothness helper is a real dependency, explicitly pinned in the provenance.

This closes a concrete source-level estimate needed on the entire ordinary cutoff support. The subsequent identification with the actual bounded raw coefficient, multiplication by the auxiliary cuts, weighted/gauged operator defects, phase column, kernel/rank argument, and final sliced right inverse are separate integration tasks. No weighted translation isometry is asserted. Existing boundary-compatible completed cutoff maps can use the same initial Q without changing its choice. No paper statement has been altered; this is the estimate required to justify the paper's breaking/gluing step on the original retained data.
