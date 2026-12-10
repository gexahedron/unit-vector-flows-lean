# Full first-jet covariance on actual continuation central collars

**UNCOMPILED source candidate. Independent source/API review and compiler acceptance
are pending.** This source-only extension belongs to action #213 and leaves all
production modules, accepted evidence, contribution manifests, workflows, and frozen
research sources unchanged.

## Concrete mathematical advance

The actual negative and positive central collars now have a prospective proof of the
full four-term coefficient identity, beyond equality of their physical source
derivatives. For the same retained continuation chart `C` and state `x`, write
`ξ = C.tube.fullBoundedValue x`. Let `W = T.frames R hR` be the actual retained preglue
section at its actual centre zero, and let `M` be the already uniformly bounded finite
readout expression `componentToPreglueReadout T.coefficients g W x 0`.

The new public statements prove

\[
 \mathcal L_W\!\left(z;0,0;\operatorname{jet}(M)(z)j\right)
 =
 M(z)\,\mathcal L_C\!\left(z;\xi(z),\partial_t\xi(z);j\right)
\]

on the strict negative central region `-(R/2)+1 < z.1` and the strict positive central
region `z.1 < R/2-1`, respectively, for every `z ∈ openStrip` and every raw variation
jet `j = (j₀,jₛ,jₜ)`. Here the actual symbol is

\[
 \mathcal L(z;v,v_t;j)
   = j_s + G(q,v)j_t
       + \bigl(D_vG(q,v)[j_0]\bigr)(v_t)
       + D_vF(q,v)[j_0],
\]

and the transported raw jet is exactly

\[
 \operatorname{jet}(M)(z)j
  = \left(Mj_0,\; Mj_s+(\partial_sM)j_0,\;
                    Mj_t+(\partial_tM)j_0\right).
\]

The third term of the symbol is retained at the off-centre continuation state.
Both derivatives of the actual frame field are retained. No global equality of the
preglue and continuation maps, and no global preglue equation, is assumed.

## Files and proof route

### SpatialTubeHamiltonianLocalIntertwining

The production `shiftedPairFirstJet_intertwines` uses its whole-strip physical and
frame equalities only to obtain neighbourhood germs at the point being differentiated.
The new `shiftedPairFirstJet_intertwines_of_eventuallyEq` localizes exactly these two
premises. It otherwise follows the existing common-coordinate-chart proof.

The unchanged hypotheses are smooth coordinate fields on the closed strip, original
fibre-ball membership, a differentiable frame field at the chosen point, and the two
shifted residuals being zero **at that point**. The actual caller proves all these
from retained data. The helper does not assume the desired jet covariance.

The proof still passes through the real coordinate-tube vertical derivatives and
their inverse frames, then applies the existing `framedFirstJet_change` product rule.
It does not infer a derivative identity from equality at one point.

### NativeContinuationPreglueReadoutCentralJet

The two public heads are:

- `negative_central_readout_geometricFirstJet`;
- `positive_central_readout_geometricFirstJet`.

A private coefficient lemma proves that the literal `FramedSectionAt` principal and
zeroth functions have the same full fibre germs at the fixed source point as the
existing fixed-point frozen Hamiltonian datum. It uses `principal_native` and
`zeroth_native` on the original entire fibre ball. This is an equality of coefficient
germs, so differentiation in the fibre is justified.

A private assembly lemma obtains the component coordinate smoothness and the actual
comparison-field smoothness from the previously retained readout construction. The
preglue coordinate field is its original `fullBoundedValue 0`, hence the constant zero
field. Original-region ball membership is obtained from each actual tube.

The actual collar equality gives the common physical and frame germs. The component
zero equation is `w.equation` at the unchanged current parameter `a`. The preglue zero
equation is the previously derived strict-central `off_splice` consequence. Both
coefficients are then read through the same fixed-point frozen datum. The auxiliary
datum is used solely to reuse the existing geometric calculation at that point; it
does not replace the continuation family or its selected member.

### SpatialChartHamiltonianResidualCorrection

This separate analytic lemma retains the term that the production at-zero formula
cancels. If `RΦ` is the actual perturbed chart residual and `H` is its output reader,
the full product rule is

\[
 D_v(HR_\Phi)[e]
   = H\,D_vR_\Phi[e] + \bigl(D_vH[e]\bigr)R_\Phi.
\]

The source expands the first term into the actual mixed tube derivatives, derivative
of the almost-complex coefficient, and derivative of the Hamiltonian vector field.
The second term remains explicit. There is no zero-equation assumption.

Its regularity inputs are exactly differentiability of the displayed coefficient
functions and reader, and twice differentiability of the displayed chart map. This is
a general calculus identity, not a certificate asserting an unproved comparison
bound.

## Same-witness and parameter audit

The public collar theorems retain:

- the original `T` and literal `T.frames R hR`;
- the original family, `family.data a`, and one actual parameter `a`;
- the original component `C`, state `x`, and certificate `C.tube.map x = w.map`;
- the exact `g : ChartReadoutGeometry incl C` on that same chart;
- the original `x ∈ C.tube.core` and full end-jet hypothesis for that same `w`;
- the original `δ`, both lower/upper tracks and branes, and all original full end paths;
- the continuation shift zero and the original radii and completed carriers.

The explicit geometric hypotheses are nondegeneracy of the original two-form and the
same boundaryless manifold setting as the production Hamiltonian first-jet proof.
There is no new parameter selection, chart selection, retained-frame choice, or
replacement endpoint family. In particular the reference parameter stored in the
relative chart is not identified with the current parameter.

The preceding native relative-state derivative package is still needed to identify
the component symbol with the derivative of its original relative section.
`FramedSectionAt.hasFDerivAt_sectionMap_zero` supplies the preglue's original restored
derivative at zero. This checkpoint does not assemble those facts into a completed
localized operator identity.

## What remains on the splice window

The strict central regions exclude the splice windows. In a splice window the
preglue need not satisfy its continuation equation, and its physical map need not
equal either original component. Thus neither the local zero theorem nor the
two-native-zero conjugacy theorem may be applied there.

The new residual lemma specifies the missing term without dropping it. A complete
splice comparison still has to:

1. Identify the literal finite-readout coefficient variation with the corresponding
   framed physical variation at the actual preglue centre.
2. Bound the fibre derivative of the output reader uniformly using the fixed
   `FixedCoefficients.featureSet` and original readout.
3. Combine that bound with the existing actual ambient residual decay on the moving
   width-two splice window.
4. Control the remaining coefficient differences from the actual cutoff coordinate
   and original component tail jets.
5. Assemble the original weighted cut/patch operators and the sliced inverse.

The first-jet source bound from the preceding readout package alone does not establish
item 2: that bound differentiates along the source strip, while the residual correction
uses a fibre derivative. The fixed smooth readout and compact feature set provide a
route to the additional bound; it should be derived, not assumed.

The existing ordinary stage patch comparison and middle-window machinery are useful
precedents. They do not authorize replacing the autonomous ordinary endpoint's
original operator, weight, index-one/kernel, or phase data by a regularized
continuation operator. No weighted translation isometry is used here.

## Source status

The three files were prepared against exact immutable production/research sources.
Preparation began while the workspace was offline; after it recovered, the source was
also materialized in a separate candidate directory and production source bytes were
cross-checked. No compiler was run. Source/API inspection and public hash readback do
not constitute Lean acceptance.

The prospective imports require a later explicit research overlay. The corrected
`RegionalReadoutJets` dependency remains the immutable implementation at
`4dd8c3d1a9bb53528d3d1195623e15d55562dca2` with SHA256
`a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`.
This checkpoint changes neither its production placement nor its acceptance status.

The exact source identities and direct proof inputs are recorded in `PROVENANCE.json`.
