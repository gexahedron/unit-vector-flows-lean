module

public import JainFirst.Unconditional.TrineCollarSobolev.ExteriorCoordinates
public import JainFirst.Unconditional.TrineCollarSobolev.MiddleCoordinates
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
public import JainFirst.Unconditional.TrineCoherentCorrections.Regional

/-! Whole-source recovery of the exact corrected displacement and all three
original weighted Sobolev slots, including both splice joins. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {i m o : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip m o} {q₁ : IsolatedStrip i m} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- The exact original corrected displacement is smooth on the entire
closed strip; the middle chart covers both joins of the two exterior
translated component tubes. -/
theorem trine_regional_original_displacement_smooth
    {ℓ : ℝ} (Z : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 < δ) (hℓ : 6 ≤ ℓ) :
    ContDiffOn ℝ ∞ (Z.tube_data.tube.fullBoundedValue Z.correction : Point → Fibre) S := by
  let T := Z.tube_data.tube
  let KL : Set Point := {z | z.1 < -1}
  let KR : Set Point := {z | 1 < z.1}
  let K₀ : Set Point := {z | |z.1| < 2}
  have hOL : IsOpen KL := isOpen_lt continuous_fst continuous_const
  have hOR : IsOpen KR := isOpen_lt continuous_const continuous_fst
  have hO₀ : IsOpen K₀ := isOpen_lt continuous_fst.abs continuous_const
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (T.map Z.correction)) S :=
    Z.smooth hδ
  have hL := trine_exterior_original_displacement_smooth L.representative L.transport L.component
    T Z.correction_region ℓ I.left_alignment hSmooth (K := S ∩ KL) inter_subset_left
    (fun z hz x ↦ (Z.tube_data.literal (show (z,x) ∈ S ×ˢ univ from ⟨hz.1,mem_univ _⟩)).trans
      (chordFlowSplicedTube_left D hσ ψ L.component.tube R.component.tube
        I.left_alignment I.right_alignment ℓ x (le_of_lt hz.2)))
  have hR := trine_exterior_original_displacement_smooth R.representative R.transport R.component
    T Z.correction_region (-ℓ) I.right_alignment hSmooth (K := S ∩ KR) inter_subset_left
    (fun z hz x ↦ (Z.tube_data.literal (show (z,x) ∈ S ×ˢ univ from ⟨hz.1,mem_univ _⟩)).trans
      (by simpa only [sub_eq_add_neg, Prod.neg_mk,neg_zero] using
        (chordFlowSplicedTube_right D hσ ψ L.component.tube R.component.tube
          I.left_alignment I.right_alignment ℓ x (le_of_lt hz.2))))
  have h₀ := trine_middle_original_displacement_smooth Z hδ hℓ
  intro z hz
  by_cases hl : z.1 < -1
  · exact (hL z ⟨hz,hl⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hOL.mem_nhds hl))
  by_cases hr : 1 < z.1
  · exact (hR z ⟨hz,hr⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hOR.mem_nhds hr))
  have hm : |z.1| < 2 := abs_lt.mpr ⟨by linarith,by linarith⟩
  exact (h₀ z ⟨hz,hm⟩).mono_of_mem_nhdsWithin (inter_mem_nhdsWithin _ (hO₀.mem_nhds hm))

/-- The actual retained member on every chosen neck is in the original
smooth represented core and has exactly the original weighted jet, not a
new representative with changed derivatives. -/
theorem trine_retained_member_original_jet
    {rate : ℝ} {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) (hδ₀ : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    let Z := C.regionalZero b ℓ h
    let T := Z.tube_data.tube
    ContDiffOn ℝ ∞ (T.fullBoundedValue Z.correction : Point → Fibre) S ∧
      (Z.correction.val : Point → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
        stripJet δ (T.fullBoundedValue Z.correction : Point → Fibre) ∧
      Z.correction ∈ T.core := by
  let Z := C.regionalZero b ℓ h
  have hℓ : (6 : ℝ) ≤ ℓ := ((A.source_data b).neck_lower.trans (C.source_neck_le b)).trans h
  have hξ := trine_regional_original_displacement_smooth Z hδ₀ hℓ
  exact ⟨hξ,Z.tube_data.tube.fullBoundedValue_rawJet_of_contDiffOn hδ Z.correction hξ,
    Z.tube_data.tube.mem_core_of_fullBoundedValue_contDiffOn hδ Z.correction_region hξ⟩

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_retained_member_original_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_retained_member_original_jet
