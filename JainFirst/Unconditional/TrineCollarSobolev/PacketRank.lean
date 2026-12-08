module

public import JainFirst.Unconditional.TrineCollarSobolev.PacketBoundary
public import JainFirst.Unconditional.CollarValueUniqueness.Trine
public import JainFirst.Unconditional.TrineCoherentCorrections.Regional
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts

/-! The three-dimensional trace planes are those of the original
source packet on both exterior strips and the actual middle chord chart. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option linter.unusedSectionVars false

local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "hω" => isSymplectic_trineProductForm
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" j => (if j then (1 : ℝ) else 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance (j : Bool) : (trineArcBrane j).model.Boundaryless :=
  trineArcBrane_boundaryless j
local instance (j : Bool) : IsManifold (trineArcBrane j).model ∞ (trineArcBrane j).carrier :=
  trineArcBrane_isManifold j

private theorem comap_equiv_finrank (P : Submodule ℝ Fibre) (e : Fibre ≃L[ℝ] Fibre) :
    Module.finrank ℝ (P.comap e.toLinearMap) = Module.finrank ℝ P := by
  calc
    Module.finrank ℝ (P.comap e.toLinearMap) =
        Module.finrank ℝ ((P.comap e.toLinearMap).map e.toLinearMap) :=
      (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm
    _ = _ := congrArg (fun Q : Submodule ℝ Fibre ↦ Module.finrank ℝ Q)
      (Submodule.map_comap_eq_of_surjective e.surjective P)

private theorem charted_trine_brane_plane_finrank
    (j : Bool) {f : (trineArcBrane j).carrier → TrineProduct}
    (hf : IsSmoothEmbedding (trineArcBrane j).model I₃ ∞ f)
    (ψ : Chart) {a : (trineArcBrane j).carrier} (ha : f a ∈ ψ.source) (P : Submodule ℝ Fibre)
    (hP : ψ.toOpenPartialHomeomorph.IsImage (range f) P) : Module.finrank ℝ P = 3 := by
  have he := adaptedChart_frame_tangent hf ha hP
  rw [← he, LinearEquiv.finrank_map_eq,
    LinearMap.finrank_range_of_inj (hf.isImmersion.mfderiv_injective (by simp) a)]
  exact trineArcBrane_finrank j

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

local notation "Planes" => JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes
local notation "branch" b => (A.branches b)

/-- Rank of either boundary plane in the actual chart of the original
middle chord, including the Hamiltonian-transported upper brane. -/
theorem trine_original_middle_chart_plane_rank
    (b : TrineHeightBrokenConfigurations D) (j : Bool) :
    Module.finrank ℝ ((branch b).splice.planes j) = 3 := by
  let ψ := (branch b).splice.chart
  let x := b.2.2.1.val chordStart
  have hx : x ∈ ψ.source := (branch b).splice.center_mem
  cases j
  · have hx₀ : x ∈ (trineArcBrane false).support := by
      rw [trineArcBrane_support false]
      exact b.2.2.1.property.1
    obtain ⟨a, ha⟩ := hx₀
    exact charted_trine_brane_plane_finrank false (trineArcBrane_isSmoothEmbedding false)
      ψ (ha.symm ▸ hx) ((branch b).splice.planes false)
      (by
        change ψ.toOpenPartialHomeomorph.IsImage (trineArcBrane false).support _
        rw [trineArcBrane_support false]
        exact (branch b).splice.lower)
  · let f := chordFlow D 1 0 ∘ (trineArcBrane true).embedding
    have hRange : range f = chordFlow D 0 1 ⁻¹' globalEquators := by
      rw [show f = chordFlow D 1 0 ∘ (trineArcBrane true).embedding from rfl,
        chordFlowReverse_range D hω]
      change chordFlow D 0 1 ⁻¹' (trineArcBrane true).support = _
      rw [trineArcBrane_support true]
      rfl
    have hx₁ : x ∈ range f := by
      rw [hRange]
      change chordFlow D 0 1 (b.2.2.1.val chordStart) ∈ globalEquators
      have h := chord_eq_flow D hσ b.2.2.1 chordFinish
      rw [show (chordFinish : ℝ) = 1 from rfl] at h
      rw [h]
      exact b.2.2.1.property.2.1
    obtain ⟨a, ha⟩ := hx₁
    exact charted_trine_brane_plane_finrank true
      (chordFlowReverse_lagrangianEmbedding D hω (trineArcBrane_lagrangian true) 1).isSmoothEmbedding
      ψ (ha.symm ▸ hx) ((branch b).splice.planes true)
      (by
        change ψ.toOpenPartialHomeomorph.IsImage (range f) _
        rw [hRange]
        exact (branch b).splice.upper)

/-- The three-dimensional source planes are unchanged at every chosen
neck and every boundary point. The source threshold already starts at
least at six, so the exact packet controls the entire middle segment without
restricting the chosen collar. -/
theorem trine_original_member_plane_rank
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ)
    (j : Bool) (s : ℝ) : Module.finrank ℝ (Planes A b ℓ j s) = 3 := by
  let Q := branch b
  let Z := C.regionalZero b ℓ h
  let P := chordSplicedPlanes D hσ Q.splice.chart Q.left.component.tube
    Q.right.component.tube Q.inverse.left_alignment Q.inverse.right_alignment Q.splice.planes ℓ j s
  have hClose (e : Fibre ≃L[ℝ] Fibre) (Q₀ : Submodule ℝ Fibre)
      (he : P = Q₀.comap e.toLinearMap) (hQ₀ : Module.finrank ℝ Q₀ = 3) :
      Module.finrank ℝ P = 3 :=
    (congrArg (fun S₀ : Submodule ℝ Fibre ↦ Module.finrank ℝ S₀) he).trans
      ((comap_equiv_finrank Q₀ e).trans hQ₀)
  change Module.finrank ℝ P = 3
  have hLong : (6 : ℝ) ≤ ℓ := ((A.source_data b).neck_lower.trans (C.source_neck_le b)).trans h
  by_cases hl : s ≤ -1
  · apply hClose Q.inverse.left_alignment
      (trineSpatialPlanes Q.left.representative.map Q.left.transport
        (trineSpatialStripEdges Q.left.representative) j (s + ℓ))
    · simp only [P,chordSplicedPlanes,ite_eq_left hl]
    · exact trineSpatialPlanes_finrank Q.left.representative.map Q.left.transport
        (trineSpatialStripEdges Q.left.representative) j (s + ℓ)
  · by_cases hr : 1 ≤ s
    · apply hClose Q.inverse.right_alignment
        (trineSpatialPlanes Q.right.representative.map Q.right.transport
          (trineSpatialStripEdges Q.right.representative) j (s - ℓ))
      · simp only [P,chordSplicedPlanes,ite_eq_right hl,ite_eq_left hr]
      · exact trineSpatialPlanes_finrank Q.right.representative.map Q.right.transport
          (trineSpatialStripEdges Q.right.representative) j (s - ℓ)
    · have hzs : (s,time j) ∈ Floer.closedStrip := by cases j <;> norm_num [Floer.closedStrip]
      have hlen : |s| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      obtain ⟨e, he⟩ := (Z.tube_data.frame_literal (s,time j) hzs hlen).2
      apply hClose e (Q.splice.planes j)
      · simp only [P,chordSplicedPlanes,ite_eq_right hl,ite_eq_right hr]
        rw [← he]
        rfl
      · exact trine_original_middle_chart_plane_rank (A := A) b j

/-- Both boundaries of the actual coherent correction are represented by
the true frame and exactly the original member planes. -/
theorem trine_original_member_frame_trace
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ) (h : C.neck ≤ ℓ)
    (j : Bool) (s : ℝ)
    (v : TangentSpace I₃ (stripMap (C.regionalZero b ℓ h).physicalMap (s,time j))) :
    (originalPacket A b ℓ (C.original_neck_le.trans h)).tube.frame
      (C.correction b ℓ h) (s,time j) v ∈ Planes A b ℓ j s ↔
      (trineArcBrane j).TangentAt (stripMap (C.regionalZero b ℓ h).physicalMap (s,time j)) v :=
  trine_original_packet_frame_trace_of_rank (C.regionalZero b ℓ h) hδ j s
    (trine_original_member_plane_rank C b ℓ h j s) v

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_original_member_frame_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_original_member_frame_trace
