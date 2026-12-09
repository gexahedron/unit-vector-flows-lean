# Independent mathematical source review: native disc energy and area

Date: 9 December 2026. Reviewer: `claims_audit`, a separate agent from the disc-core authors. This reviewer authored strip-side and final assembly code; the review below concerns only the independently authored disc-energy and disc-area source modules.

## Exact reviewed source

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscEnergyCore.lean` | `21b50e438584a9e7d8db36bdaf19404ab81ade5834dbc910f5c10219d35e8e42` |
| `JainFirst/Unconditional/NativeLimitUniqueness/DiscAreaCore.lean` | `f78f548888943c50a771804a750e5e98773a00e72135fd592b91f0ae3eef42de` |

The companion JSON records SHA256s of every inspected supporting module. The two target hashes were checked again before saving this review. A later source change requires a renewed review or a documented review of that change.

## Verdict and evidence boundary

The mathematical argument in the reviewed source is sound at the source-review level. I found no zero-Hamiltonian replacement, altered density normalization, loss of a Jacobian, reversal of area orientation, reselection of the disc representative, reselection of the nodes or scales, or hidden exhaustion/uniqueness premise. Both boundary sides and arbitrary time-dependent Hamiltonian pair data are covered by the stated existing APIs.

The final elaboration-only changes were independently reviewed: exposing the existing affine footprint, proving the same continuity from the existing derivative theorem, normalizing addition by zero, and using the explicit neighborhood lemma `lt_mem_nhds`. No mathematical statement or hypothesis changed. Strict compiler receipts for the current hashes were independently inspected: both exit 0 with stable inputs and warnings treated as errors. Those receipts provide kernel elaboration evidence; exhaustive recursive axiom audits and complete-action acceptance remain separate obligations. This review does not cover the later disc/disc scale-comparison theorem or the entire limit-uniqueness action.

## Original arbitrary-Hamiltonian density

`physicalDisc_coreMass_tendsto` starts with actual strips `w n : Strip A x x` for one unchanged `A`. Its conclusion integrates `(w n).complexDensity` on the actual physical image `boundaryAffine upper (node n) (scale n) '' K`.

The auxiliary sequence is exactly `(w n).longitudinalShift (node n)`. Longitudinal translation is legitimate for the repository's strip datum: the Hamiltonian and complex structure depend on transverse time and target, with no longitudinal source parameter. The shift keeps the same datum and full chord endpoints. `boundaryAffine_add_node` proves the literal coordinate identity between a core at zero in the shifted strip and a core at the supplied moving node in the original strip. `Strip.longitudinalShift_mass` is a unit-Jacobian change of source variables for the original zero-extended Hamiltonian density. The final set identity restores the original unshifted physical footprint exactly.

The accepted `discCoreMassTendsto_of_originalJets` is itself stated for arbitrary `StripData`, with no assumption that its Hamiltonian is zero. Its source first straightens by the original Hamiltonian flow, uses the exact equality `chordFlowStraightenedStrip_complexDensity`, and then transports area back using the symplectic-flow pullback identity. The intermediate zero-Hamiltonian problem is therefore an exact change of coordinates, not a replacement of the original datum or an unproved assertion that original geometric energy equals uncorrected symplectic area.

## Compact jets and both boundary orientations

The two helper theorems make valid conversions from the supplied compact half-plane readings. Compact uniform value convergence on a closed Euclidean source, together with continuity of the limit, gives convergence with moving source points. For a fixed target chart, continuity gives a relative source neighborhood whose image lies in that chart. Intersecting the half-plane with a sufficiently small closed ball gives a compact set lying in that chart and a neighborhood in the required relative topology. Thus the original compact chart-jet hypothesis supplies precisely the locally uniform chart jets required by `CoreReadback`.

The upper-side insertion is `s + i - scale*z`; the lower-side insertion is `s + scale*z`. Both are holomorphic affine maps. The upper map rotates both real source directions by a sign; it does not conjugate the source, so its real Jacobian is positive `scale^2`. The accepted compact-core theorem accounts for that Jacobian. `boundaryAffine_dist_same_node` gives radius multiplication by `abs scale`, and the positive-scale premise changes this to `scale`. No sign of area is lost at the upper edge.

## Exhaustion and the exact total area

`physicalDisc_exteriorMass_small` uses the compact exhaustion `K k = HP ∩ closedBall 0 (k+1)`. Integrability of the actual half-plane density makes these core integrals tend to its full integral. The explicit `harea` identifies that integral with `area`; the explicit `htotal` makes the original strip energies tend to the same number. These are the only energy-exhaustion inputs.

For any positive tolerance, a single exhaustion radius makes the limiting total-minus-core difference smaller than that tolerance. Compact-core mass convergence and the original total-energy convergence then make the actual total-minus-core mass eventually smaller than the same tolerance. The affine core lies in the stated shrinking ball at the original moving node. Every set outside that ball lies outside the affine core. Original-density nonnegativity and the integral decomposition into the core and its complement give the desired bound for every such set. The argument does not require the moving nodes to be bounded and does not extract a further subsequence.

The radius may depend on the supplied reading and the tolerance; no unsupported uniformity over all readings is claimed. The result crucially uses the exact total-area limit. In `DiscEnergy.lean`, the adapter supplies it from the original reading's `R.energy`, while retaining `R.node`, `R.scale`, and the original nonstationary strip sequence. The proof does not derive no-loss exhaustion merely from local jet convergence.

## Positive mass and nonconstancy

`physicalDisc_positiveCore` uses the same integrable half-plane exhaustion. Positive full area ensures that some compact core has integral strictly above half the full area. Original compact-core convergence then makes its physical mass eventually exceed that threshold. Nonnegativity of the original strip density lets the proof enlarge the affine core to its containing shrinking ball. This positive-capture theorem correctly does not need the total strip-energy limit; that additional input is needed only for exhaustion.

`halfPlane_nonconstant_of_positive_area` is also mathematically valid. If the map were constant on the half-plane, its derivative within that set would vanish, so its literal boundary-area density and integral would vanish. The positive prescribed integral excludes this. No extra regularity or independent nonconstancy witness is introduced.

## The actual marked representative

The inspected `DiscArea.lean` adapter uses the original attached disc `d` at its original mark: `z ↦ d.disc (d.mark * standardCayley z)`. Its area, integrability, and smoothness are provided by `actualMarkedDisc_halfPlane_smooth_area`. That accepted theorem uses the actual unit rotation at the mark and the standard Cayley coordinate; Cayley misses one boundary point, a measure-zero set. It concludes the area of that same disc, with its original normalization. Neither a cutoff nor a different disc representative appears in the area identity.

Thus the reviewed wrappers connect the generic core statements to the supplied native `StripDiscReading` without replacing its representative, node sequence, positive scale sequence, source strips, side, datum, or total area.

## Remaining verification

The exact current target bytes have strict, stable compilation receipts in the companion JSON. Run the complete declaration/axiom audit. Any subsequent elaboration repair must be checked against this mathematical review, particularly preservation of original density in the final shifted-mass equality. Review the later disc/disc scale comparison independently. No paper correction is indicated by these two reviewed modules.
