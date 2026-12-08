module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceBackground
public import JainFirst.Analysis.BoundedOpenComposition
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentification

/-! Finite physical coefficients on a *supplied* local-S tube, without
packing a section or selecting its centre offset. Unlike the projection
used by section construction, keep the exact raw physical jet of the
same bounded background so the actual measured derivative can read it. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface NativeInterface.V2 Pairwise.TrineAmbient
open NativeDiscFacePreglue Pairwise.NativeBaseStage
open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Y" => StripLp (E := E₃) 4

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (NativeDiscFacePreglue.sideBrane globalTrine globalEquators upper) → ℤ}

variable (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
local notation "f" => preglue b node hε
local notation "A" => F.data a
local notation "Gₚ" => trineSpatialResidualPrincipal f A
local notation "Fₚ" => trineSpatialResidualZeroth f A

variable {b node hε} {δ : ℝ}

variable (b node hε) in
/-- One bounded physical background and its exact original coefficients,
for the literal given S and coefficient neighbourhood. -/
theorem exists_trine_supplied_face_coefficients_with_raw_jet
    (hεL : 0 < εL) (hπ : εL < Real.pi)
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (S : SpatialStripTube I₃ (M := TrineProduct) δ
      (trineSpatialPlanes f T (preglue_edges b node hε)))
    (hTube : S.compactTube = trineSpatialCompactTube f T)
    (U₀ : Set TrineSpatialFeatures)
    (hRange : range (trineSpatialFeatures f T) ⊆ U₀)
    (hProduct : U₀ ×ˢ ball (0:E₃) S.radius ⊆ trineSpatialResidualDomain f) :
    ∃ background : Point →ᵇ Jets,
      let U : Set Jets := Prod.fst ⁻¹' U₀
      (∀ z ∈ Floer.closedStrip, background z = trineSpatialResidualJetAt f T z) ∧
      background ∈ boundedCompositionDomain U ∧
      ContDiffOn ℝ ∞ Gₚ (U ×ˢ ball (0:E₃) S.radius) ∧
      ContDiffOn ℝ ∞ Fₚ (U ×ˢ ball (0:E₃) S.radius) ∧
        ∀ z ∈ Floer.openStrip, ∀ v ∈ ball (0:E₃) S.radius,
          Gₚ (background z,v) = S.pairPrincipalInFrame A z v ∧
            Fₚ (background z,v) = S.pairZerothResidualInFrame A z v := by
  have hf := preglue_smooth b node hε
  obtain ⟨background,hJet,hCompact⟩ := exists_completedTrineFaceJetBackground hεL hπ b node hε T
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hB : background ∈ boundedCompositionDomain U := fun _ hz ↦ hRange (hCompact hz)
  have hDomain : U ×ˢ ball (0 : E₃) S.radius ⊆
      (fun p : Jets × E₃ ↦ (p.1.1, p.2)) ⁻¹' trineSpatialResidualDomain f :=
    fun _ hz ↦ hProduct ⟨hz.1, hz.2⟩
  have hG := (contDiffOn_trineSpatialResidualPrincipal f A).mono hDomain
  have hF := (contDiffOn_trineSpatialResidualZeroth f A).mono hDomain
  have hC (z : Point) (v : E₃) (hv : v ∈ ball 0 S.radius) :
      (trineSpatialResidualFeatureMap f T z, v) ∈ trineSpatialResidualDomain f :=
    hProduct ⟨hRange (mem_range_self _), hv⟩
  have hCoe (z : Point) (hz : z ∈ openStrip) (v : E₃) (hv : v ∈ ball (0 : E₃) S.radius) :
      Gₚ (background z, v) = S.pairPrincipalInFrame A z v ∧
        Fₚ (background z, v) = S.pairZerothResidualInFrame A z v := by
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    rw [hJet z hc]
    exact ⟨completedTrineFaceResidualPrincipal_eq_pair f T S hTube z hc v hv (hC z v hv),
      completedTrineFaceResidualZeroth_eq_pair f T S hTube hf z hz v hv (hC z v hv)⟩

  exact ⟨background,hJet,hB,hG,hF,hCoe⟩

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_trine_supplied_face_coefficients_with_raw_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_trine_supplied_face_coefficients_with_raw_jet
