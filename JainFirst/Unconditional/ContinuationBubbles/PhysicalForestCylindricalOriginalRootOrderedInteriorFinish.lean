module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedInterior
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootOrderedInteriorTests
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneCleanMassInput

/-! Consume the same native clean-test maximality statement used for
nearest packed planes, here on the actual first-root finite telescope.
The moving source never changes either the Hamiltonian or its clock. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {η : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u η N} {inner : Fin N}
  {a : ℕ → ℝ} {q : R2} {K : Set M} {x y : M} {f : ℝ → M}

theorem NativePackedPlaneFixedCleanMass.original_root_physical_tests
    (h : NativePackedPlaneFixedCleanMass P a inner) :
    OriginalMovingRootInteriorCompactMassExclusion P inner a := by
  intro ν hν d hd hd₀ hInner hAd F hF hLens hInside T hT hTF
  let c (n : ℕ) := P.center inner (ν n)-(a (ν n):ℂ)
  have hc (n : ℕ) : ((a (ν n):ℝ):ℂ)+c n = P.center inner (ν n) := by simp [c]
  refine (h ν hν d hd hd₀ hInner hAd F hF hLens hInside T hT hTF).congr' ?_
  filter_upwards [hInside T hT] with n hn
  have hClosed : physicalBubbleFootprint (↑(a (ν n))+c n) (d n) T ⊆ closedStrip := by
    rintro z ⟨_,⟨t,ht,rfl⟩,rfl⟩
    have hz := hn ht
    change (planeRescale (c n) (d n) t).im ∈ Ioo (0:ℝ) 1 at hz
    change ((a (ν n):ℂ)+c n+d n • t).im ∈ Icc (0:ℝ) 1
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add,planeRescale] using Ioo_subset_Icc_self hz
  have he := integral_selected_native_affineFootprint u (P.subsequence ∘ ν) (a ∘ ν) n
    hT.measurableSet (c n) (hd n).ne' hClosed
  rw [show ((a ∘ ν) n:ℂ)+c n = P.center inner (ν n) from hc n] at he
  exact he.symm

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- End-to-end interior original root, from the actual paired rays and
the single selected native maximality test, without any extra per-gap
or per-occupied-width mass premise. -/
theorem OriginalMovingRootOrderedTelescope.interior_chain_of_native_maximal_tests
    (C : OriginalMovingRootOrderedTelescope P inner a L (fun n ↦ P.center inner n-(a n:ℂ)) K x y f)
    (hRoot : ¬∃ j,NativeAffineParent P.center P.scale P.attachment inner j)
    (hq : q ∈ openStrip)
    (hAnchor : NativeAffineRootAnchor a (P.center inner) (P.scale inner) q)
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u P.subsequence a (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence a n) closedStrip K)
    {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    (hMass : NativePackedPlaneFixedCleanMass P a inner) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (P.subsequence ∘ C.preselect ∘ C.bands.select ∘ τ) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ C.preselect ∘ C.bands.select ∘ τ) y x) := by
  let P' := P.refineOriginal C.preselect C.prestrict
  let sel := C.preselect ∘ C.bands.select
  have hSel : StrictMono sel := C.prestrict.comp C.bands.strict
  have hRoot' : ¬∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j := by
    rintro ⟨j,hj⟩
    exact hRoot ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) C.prestrict hj⟩
  have hAnchor' : NativeAffineRootAnchor (a ∘ C.preselect) (P'.center inner) (P'.scale inner) q :=
    ⟨hAnchor.1.comp C.prestrict.tendsto_atTop,hAnchor.2.comp C.prestrict.tendsto_atTop⟩
  obtain ⟨hOcc,hGap⟩ := C.bands.interior_compact_tests_of_mass_exclusion hRoot'
    (Eventually.of_forall fun _ ↦ rfl) hq hAnchor'
    (hMass.refine C.prestrict).original_root_physical_tests
  have hc := hAnchor.1.comp hSel.tendsto_atTop
  have hClear := compact_original_shrinking_interior_ball_eventually_clear hq hc
    (C.bands.width_zero (Fin.last C.bands.m))
  exact C.interior_chain_of_clean_tests hω D' hK (hData.refineOriginalForPackedPlane hSel)
    (fun n ↦ hConf (sel n)) he hc hClear hOcc hGap

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePackedPlaneFixedCleanMass.original_root_physical_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePackedPlaneFixedCleanMass.original_root_physical_tests

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_chain_of_native_maximal_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedTelescope.interior_chain_of_native_maximal_tests
