module

public import JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Pairwise.TrineHeightGluingLocalModels

/-! Recover the already-proved comparison estimates for every packet of
the original retained inverse family, not a newly selected geometry. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "eL" => I.left_alignment
local notation "eR" => I.right_alignment
local notation "Packet" => TrineGluingNonlinearTubeData
  L.component R.component ψ B eL eR I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius
local notation "J" => chordSplicedFibreJacobian D hσ ψ L.component.tube R.component.tube eL eR
local notation "Out" => fun ℓ i ↦ spatialSpliceToWholeFrame eL eR (J ℓ) i
local notation "In" => fun ℓ i ↦ spatialSpliceFromWholeFrame eL eR (J ℓ) i
local notation "shift" => fun ℓ : ℝ ↦ (![ℓ, 0, -ℓ] : Fin 3 → ℝ)
local notation "N" => trineHeightGluingLocalCoefficients L R ψ

/-- Uniform frame bounds on the exact retained physical tube. -/
theorem exists_retainedPhaseInverse_frameBounds :
    ∃ M₀ M₁ M₂ M₃ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ 0 ≤ M₃ ∧
      ∀ᶠ ℓ : ℝ in atTop, ∀ i, ∀ z ∈ spatialSpliceFramePatch ℓ i ∩ Floer.openStrip,
        ‖Out ℓ i z‖ ≤ M₀ ∧ ‖fderiv ℝ (Out ℓ i) z‖ ≤ M₁ ∧
        ‖In ℓ i z‖ ≤ M₂ ∧ ‖fderiv ℝ (In ℓ i) z‖ ≤ M₃ := by
  have hTubes : ∀ᶠ ℓ : ℝ in atTop, Nonempty (Packet ℓ) :=
    I.eventual_inverse.mono (fun _ h ↦ h.1)
  obtain ⟨M₀,M₁,M₂,M₃,hM₀,hM₁,hM₂,hM₃,hAll⟩ :=
    exists_trineSpatial_uniform_gluingFrame_bounds D L.representative R.representative
    L.transport R.transport L.component.tube R.component.tube ψ eL eR
    L.component.background R.component.background
    L.component.background_jet R.component.background_jet I.radius_pos
    I.neighbourhood_open I.splice_smooth I.stationary_mem
    (fun a ha ↦ (I.finite_regular a ha 0 (mem_ball_self I.radius_pos)).2) (by
      filter_upwards [hTubes] with ℓ hC z hz hs
      simpa only [spatialSpliceMiddleFeature, trineSpatialResidualFeatureMap,
        Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] using
        ((Classical.choice hC).frame_literal z hz hs).1)
  exact ⟨M₀,M₁,M₂,M₃,hM₀,hM₁,hM₂,hM₃,hAll.mono fun _ h ↦ h.2.2⟩

/-- The existing forward comparison recovers a genuine small defect on
all three exact frames, for *every* original retained packet at the neck. -/
theorem eventually_retainedPhaseInverse_forwardComparison
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hδ : 0 ≤ δ)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∀ η > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ C : Packet ℓ, ∀ i : Fin 3,
      ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ i →
        ‖(stripSmoothWeightSpliceSymbol C.coefficient δ z).comp
          (stripFibreJetField (Out ℓ i) z) -
          (Out ℓ i z).comp (N i (z + (shift ℓ i, 0)))‖ ≤ η := by
  classical
  have hTubes : ∀ᶠ ℓ : ℝ in atTop, Nonempty (Packet ℓ) :=
    I.eventual_inverse.mono (fun _ h ↦ h.1)
  let Φ := compactChordSplice
    (trineGluingChordReadout L.representative.map D ψ)
    (trineGluingChordReadout R.representative.map D ψ) eL eR
  let 𝒥 := triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
  let q := spatialSpliceMiddleFeature
    (trineSpatialResidualFeatureMap L.representative.map L.transport)
    (trineSpatialResidualFeatureMap R.representative.map R.transport)
  let coeff (ℓ : ℝ) : Symbol := if h : Nonempty (Packet ℓ) then
    (Classical.choice h).coefficient else constantStripJetSymbol (0 : Fibre →L[ℝ] Fibre)
  have hCoeff (ℓ : ℝ) (h : Nonempty (Packet ℓ)) :
      coeff ℓ = (Classical.choice h).coefficient := by simp only [coeff, dite_eq_left h]
  have hExterior : ∀ᶠ ℓ : ℝ in atTop,
      (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 0 → ∀ j : Fibre × Fibre × Fibre,
        coeff ℓ z ((eL).symm j.1,(eL).symm j.2.1,(eL).symm j.2.2) =
          (eL).symm (L.coefficient (z+(ℓ,0)) j)) ∧
      (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 2 → ∀ j : Fibre × Fibre × Fibre,
        coeff ℓ z ((eR).symm j.1,(eR).symm j.2.1,(eR).symm j.2.2) =
          (eR).symm (R.coefficient (z+(-ℓ,0)) j)) := by
    filter_upwards [hTubes, eventually_ge_atTop (16 : ℝ)] with ℓ hC hLong
    rw [hCoeff ℓ hC]
    exact (Classical.choice hC).raw_exterior_conjugacy hLong L.coefficient R.coefficient
      L.coefficient_ae_eq_physical R.coefficient_ae_eq_physical
      L.physicalZeroth_differentiableAt_zero R.physicalZeroth_differentiableAt_zero
  have hMid : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 1 →
      ∃ J₀ K₀ : Fibre →L[ℝ] Fibre,
        (∀ j : Fibre × Fibre × Fibre, coeff ℓ z j = j.2.1+J₀ j.2.2+K₀ j.1) ∧
        compactSpliceCentreModel Φ 𝒥 (q ℓ z,fderivWithin ℝ (q ℓ) Floer.closedStrip z) =
          (J₀,K₀,(J ℓ z).inverse,fderiv ℝ (fun w ↦ (J ℓ w).inverse) z) := by
    filter_upwards [hTubes, eventually_ge_atTop (0 : ℝ)] with ℓ hC hLong
    rw [hCoeff ℓ hC]
    exact (Classical.choice hC).middle_symbol_readback hLong I.neighbourhood_open I.splice_smooth
      I.chart_target I.round_structure
  have hDefect := eventually_trineHeight_middleStationaryDefect_small
    L.representative R.representative L.transport R.transport ψ eL eR
    ε hε hπ hH hRound L.certified R.certified hx hzero I.aligned
  have hCompare := TrineGluing.eventually_spatialSplice_modelCommutators_of_finiteDefect
    δ hδ eL eR J coeff L.coefficient R.coefficient Φ 𝒥
    (fun ℓ z ↦ (q ℓ z,fderivWithin ℝ (q ℓ) Floer.closedStrip z))
    (hExterior.mono fun _ h ↦ h.1) (hExterior.mono fun _ h ↦ h.2) hMid hDefect
  intro η hη
  filter_upwards [hTubes, hCompare η hη] with ℓ hC hLocal C i
  rw [C.coefficient_eq (Classical.choice hC), ← hCoeff ℓ hC]
  exact hLocal i

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
