module

public import JainFirst.Native.BlockCEnergy
public import JainFirst.Native.BlockCDiscIndices
public import JainFirst.Native.BlockCSpheres

/-!
# SLC partial results, source contracts and unresolved acceptance statements

This is a partial delivery of C0--C7. It does not prove stable extraction,
exhaustive boundary identification, a compactified one-manifold, finite rigid
strip counts, or the square of the differential. In particular, the requested
unconditional vertex-block slice is not complete.

## Actual carriers and proved results

`Slice.Block.AllStrips t` consists of the actual native strips together with
their input and output chords. Its energy is `allStripEnergy` and its class is
`allStripClass`, in `NativeInterface.RelativeClass` for the two distinct labels.
Stationary strips remain in this carrier; no index or compactness assertion is
part of its definition.

`BlockCEnergy` proves the exact zero-Hamiltonian analytic energy/area identity,
area integrability, vanishing individual-strip tails and rectangular exhaustion.
The identity is between actual integrals. It has not been identified with an
additive labelled-class area evaluation or with the full integer Fredholm index.

`BlockCDiscIndices` proves that every nonconstant actual disc on either boundary
costs at least two Maslov units, in all classes. The lower result uses the moved
Clifford support; `Torus.movedSupport_vertexRotations` identifies it with the
actual vertex torus. The upper result uses the nested triangle coordinates of
SLICE2. It does not replace the upper coordinate transport to the block carrier.

`BlockCSpheres` proves area quantization in `4π ℤ` and the actual `4π` threshold
for every nonconstant sphere at the block's fixed product structure. This is an
area theorem, not a comparison of the sphere's Chern number with the strip's
Fredholm index. It does not exclude spheres from arbitrary bounded-energy limits.

## C0 source, hypotheses, adaptation and acceptance

Source: Seidel (8g), PDF pages 113--114 / printed 105--106. The source action
identity uses exact primitives; those are unavailable on the closed sphere
product. The native general Hamiltonian rectangle theorem is reused instead.
The block's Hamiltonian integrals vanish literally; no end-reference or
curvature allowance is needed in this unperturbed strip calculation.

`energyIndexBound_of_energy_index_difference` concludes the exact frozen
`NativeInterface.EnergyIndexBoundAcceptance allStripEnergy index lower upper`
on all native block strips, uniformly over the four chords. It uses the finite
chord theorem and chooses one reference strip for each nonempty endpoint pair.
There is exactly one open mathematical premise in this conditional result:

```
hdifference : ∀ (input output : Chord t)
  (u v : NativeInterface.Strip input output),
  u.energy - v.energy = Real.pi *
    ((index ⟨input, output, u⟩ : ℝ) - (index ⟨input, output, v⟩ : ℝ))
```

Its geometric hypotheses are `t ≠ 0` and `t ^ 2 < 3`. The function
`index : AllStrips t → ℤ` is an explicit parameter. Applying the conditional
theorem to C0 requires the SLF integer Fredholm index, its identification with
that parameter, and a proof of the displayed difference identity for that index.
No arbitrary integer function is claimed to be the Fredholm index. Neither
labelled area/class normalization nor this comparison is proved by this file.
Thus C0 is not closed by the acceptance reduction.

## C1--C6 source, hypotheses, adaptation and acceptance

Verified source passages: McDuff--Salamon Theorem 4.1.1 (PDF 91), Lemma 4.3.1
(PDF 100), Lemma 4.3.4 (PDF 103), Theorem 4.4.1 (PDF 107), boundary-puncture
estimates in section 4.5 (PDF 111--114), and Theorem 4.6.1 (PDF 114).
These require compact target and boundary geometry, a tame structure, finite
energy, and either a local gradient bound or the concentration/removal argument
that supplies it. The boundary is smooth and Lagrangian; a flat boundary-plane
theorem cannot be applied without constructing its charts.

Frauenfelder--Zehmisch, arXiv:1403.6139v2, was fetched from arxiv.org. Theorem
1.1 is on PDF page 2; stable trees and convergence are on pages 3--4; the
boundary no-loss and matching argument is in section 3, pages 7--15. Its
theorem concerns unpunctured discs with one boundary submanifold, not strips
with two labelled sides and two distinguished transverse ends. Applying it
requires those strip and labelled-class adaptations. Oh II Theorem 14.2.17
(PDF 116) and section 14.3 (PDF 118--121) describe levels and cusp trajectories.

The block fixes `H = 0` and `J = J₀` everywhere, which removes the varying-K
adaptation. The integrated library already contains local boundary removal,
smooth disc/sphere compactification, derivative-blowup rescaling and neck
estimates. `StripBubble4Blowup.exists_bubble_of_native_boundary_derivative_blowup`
constructs an actual disc or sphere from blowup, with its displayed embedding
and Lagrangian hypotheses. `StripLevels` explicitly leaves maximal geometric
level extraction open. `StripCompactness.class_eq_sum_of_prism` requires a
displayed integral prism, which must still be constructed from convergence.

No full native building carrier or its geometric convergence relation has been
constructed in these SLC files. In particular there is no instance of
`StableExtractionAcceptance` or `GromovTopologyAcceptance` here. The carrier
must include all sphere and disc classes and constant stabilizers before any
low-index exclusion. Vanishing tails of one fixed strip do not give uniform
vanishing neck energy in a sequence of strips.

## C7 source, hypotheses, adaptation and acceptance

Oh II Theorem 16.4.4, PDF 195 / printed 170, states the retained unary ledger;
its proof is on PDF 196--197. It assumes monotone Lagrangians and regular
strip/evaluation data. Remark 16.4.5 on PDF 196 explains why the stationary
strip with its attached disc is a stable component. Seidel (9l), PDF 138--140,
states topological compactification properties without their full proofs and
explains the zero- and one-dimensional consequences. These source statements
are not kernel proofs of their block adaptations.

The new disc bounds discharge the disc lower-bound input in the existing
integer budget. `StripCompactness.index_two_components` still requires actual
component index balance, positivity of every nonconstant strip level and the
sphere contribution lower bound. It gives a nonconstant-component list, not
an exhaustive boundary identification, matching nodes, automorphism quotient,
or ghost stabilization. The sphere area theorem here cannot be silently
substituted for its sphere Fredholm-index hypothesis.

Retained geometric boundary targets remain two index-one strip levels with
the actual middle chord, and one Maslov-two disc on either boundary of the
unique stationary corner strip. The latter two actual evaluation fibres and
their coefficients are supplied by SLICE2. One unbroken index-two strip is an
interior point, not a boundary face. Higher discs, spheres and simultaneous
degenerations still require exclusions on the full carrier. No
`BoundaryExhaustionAcceptance` or `CompactificationAcceptance` is proved here.
SLG's actual collars and inverse gluing, and SLF's actual strip regularity and
integer-index results, remain separate; these files do not re-prove them.

## Precise interface scope mismatch

The generic energy, extraction and exhaustion acceptances can be instantiated
on a strip carrier. In contrast, `NativeInterface.CompactificationAcceptance`
literally quantifies over `∀ n, 0 < n`, all ordered label tuples, all generators
and all classes in one `Geometry`. It has no unary-only argument. A block-strip
result can establish its body at `n = 1`; it cannot establish this globally
quantified acceptance from a strip-only slice. Likewise
`bubbleInclusive_of_compactification` expects the global proposition. This is
a scope mismatch for assembly of a strip-only result, not a counterexample to
the expected strip theorem. The frozen interface has not been modified and no
empty higher-arity model has been substituted to make it vacuous.

## Remaining obstruction estimates

These are estimates of new Lean after reuse, with overlaps, not measured sizes:

* C0 integral mapping-cone area normalization and the actual affine integer
  Fredholm/area comparison: 600--1800 lines, shared with SLF.
* C1--C3 simultaneous boundary chart/extraction coverage for both actual labels,
  including smooth removable limits and all-order off-node convergence:
  1500--4000 lines after the existing local results.
* C4--C6 full stable carrier, a common subsequence, maximal ordered levels,
  matching, uniform no-loss necks and eventual integral prisms: 3000--6500 lines.
* C7 actual sphere index comparison, ghost/unstable-main exclusion, realization
  and injectivity of every retained face, and the geometric Hausdorff compact
  one-manifold topology: 1500--3500 lines, overlapping SLF and SLG.

Finite isolated strip quotients and the differential-square theorem require
these missing results and the other lanes' work. No analytic acceptance has
been recorded as closed solely by defining a predicate or assuming its target.
No additional unavailable source is currently needed for this partial report.

Source receipts and extracted passages are in `.lake/scratch_SLC/sources.json`
and adjacent text files. The printed signatures below are the exact exported
statements; their axiom output is recorded in `.lake/scratch_SLC/BlockCAudit.txt`.
-/

#check @JainFirst.Native.Slice.Block.chord_hamiltonianIntegral_eq_zero
#print axioms JainFirst.Native.Slice.Block.chord_hamiltonianIntegral_eq_zero
#check @JainFirst.Native.Slice.Block.strip_density_eq_area
#print axioms JainFirst.Native.Slice.Block.strip_density_eq_area
#check @JainFirst.Native.Slice.Block.strip_area_integrable
#print axioms JainFirst.Native.Slice.Block.strip_area_integrable
#check @JainFirst.Native.Slice.Block.strip_energy_eq_area
#print axioms JainFirst.Native.Slice.Block.strip_energy_eq_area
#check @JainFirst.Native.Slice.Block.strip_area_integrable_closed
#print axioms JainFirst.Native.Slice.Block.strip_area_integrable_closed
#check @JainFirst.Native.Slice.Block.strip_area_tails_tendsto_zero
#print axioms JainFirst.Native.Slice.Block.strip_area_tails_tendsto_zero
#check @JainFirst.Native.Slice.Block.strip_area_rectangles_tendsto_energy
#print axioms JainFirst.Native.Slice.Block.strip_area_rectangles_tendsto_energy
#check @JainFirst.Native.Slice.Block.AllStrips
#check @JainFirst.Native.Slice.Block.allStripEnergy
#check @JainFirst.Native.Slice.Block.allStripClass
#print axioms JainFirst.Native.Slice.Block.allStripClass
#check @JainFirst.Native.Slice.Block.energyIndexBound_of_energy_index_difference
#print axioms JainFirst.Native.Slice.Block.energyIndexBound_of_energy_index_difference
#check @JainFirst.Native.Slice.Block.torus_maslov_even
#print axioms JainFirst.Native.Slice.Block.torus_maslov_even
#check @JainFirst.Native.Slice.Block.torus_disc_maslov_nonneg
#print axioms JainFirst.Native.Slice.Block.torus_disc_maslov_nonneg
#check @JainFirst.Native.Slice.Block.torus_disc_two_le_maslov
#print axioms JainFirst.Native.Slice.Block.torus_disc_two_le_maslov
#check @JainFirst.Native.Slice.Block.moved_torus_maslov_even
#print axioms JainFirst.Native.Slice.Block.moved_torus_maslov_even
#check @JainFirst.Native.Slice.Block.moved_torus_disc_two_le_maslov
#print axioms JainFirst.Native.Slice.Block.moved_torus_disc_two_le_maslov
#check @JainFirst.Native.Slice.Block.triangle_disc_two_le_maslov
#print axioms JainFirst.Native.Slice.Block.triangle_disc_two_le_maslov
#check @JainFirst.Native.Slice.Block.block_sphere_area_mem_four_pi
#print axioms JainFirst.Native.Slice.Block.block_sphere_area_mem_four_pi
#check @JainFirst.Native.Slice.Block.block_sphere_area_pos
#print axioms JainFirst.Native.Slice.Block.block_sphere_area_pos
#check @JainFirst.Native.Slice.Block.block_sphere_four_pi_le_area
#print axioms JainFirst.Native.Slice.Block.block_sphere_four_pi_le_area
