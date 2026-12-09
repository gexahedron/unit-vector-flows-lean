module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryFixedGeometry
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingWindow

/-! Boundary puncture removal for the actual fixed compact comparison:
each boundary is its unchanged closed embedded Lagrangian, while the
central Hamiltonian and almost-complex family remain nonautonomous. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable
open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Y B H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ B H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

set_option maxHeartbeats 8000000 in
theorem fixed_boundary_remove_native_puncture
    (hf : form.IsNondegenerate) (hform : form.IsClosed) (D : ContinuationData form)
    {ι : M → Y} (hi : IsSmoothEmbedding I 𝓘(ℝ,Y) ∞ ι)
    {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) (hclosed : IsClosed (range j))
    {K : Set M} (hK : IsCompact K) (upper : Bool) {p : R2}
    (hp : p.2 = if upper then 1 else 0) {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    {v : R2 → M}
    (hv : ContMDiffOn Ib I ∞ v ((closedStrip ∩ ball p R) \ {p}))
    (hEq : ∀ z ∈ openStrip ∩ ball p R, LocalContinuationEquation D v z)
    (henergy : IntegrableOn (localContinuationDensity D v) (closedStrip ∩ ball p R))
    (hconf : MapsTo v ((closedStrip ∩ ball p R) \ {p}) K)
    (htrace : ∀ z ∈ ball p R \ {p}, z.2 = p.2 → v z ∈ range j) :
    ∃ x ∈ range j, x ∈ K ∧ ∃ r ∈ Ioo 0 R,
      ContMDiffOn Ib I ∞ (Function.update v p x) (closedStrip ∩ ball p r) := by
  let A := closedBall p R
  let J := continuationPhysicalGraphACS hf D
  have hA : IsCompact A := isCompact_closedBall _ _
  obtain ⟨C,hC,U,hGU,_,_,_,_,_,_,_,hTame⟩ :=
    exists_fixed_boundary_graph_geometry hf hform D hi hj hclosed p.2 hA hK
  let Ω := (graphPlaneForm C hC.ne').prod form
  let hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate C hC.ne').prod hf
  let jG := Prod.map (graphBoundaryLine p.2) j
  have hjG : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' p.2 hf hj
  let G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M) := Diffeomorph.refl _ _ ∞
  let a : R2 := (p.1 + R / 2,p.2)
  have ha : a ∈ (closedStrip ∩ ball p R) \ {p} := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change p.2 ∈ Icc (0 : ℝ) 1
      cases upper <;> simp [hp]
    · rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      constructor
      · change |p.1 + R/2 - p.1| < R
        rw [show p.1 + R/2 - p.1 = R/2 by ring, abs_of_pos (by linarith)]
        linarith
      · simpa [a] using hR
    · intro he
      have hh := congrArg Prod.fst (mem_singleton_iff.1 he)
      dsimp [a] at hh
      linarith
  let base : U := ⟨(a,v a),hGU ⟨ball_subset_closedBall ha.1.2,hconf ha⟩⟩
  have hTame' : ∀ q ∈ U, ∀ a ≠ 0, 0 < Ω.eval₂ q a
      (SmoothAlmostComplexStructure.pullback G J q a) := by
    intro q hq a ha
    rw [show SmoothAlmostComplexStructure.pullback G J = J from
      SmoothAlmostComplexStructure.pullback_refl J]
    exact hTame q hq a ha
  have hGraph : MapsTo (fun z ↦ G.symm (z,v z)) ((closedStrip ∩ ball p R) \ {p}) (A ×ˢ K) :=
    fun z hz ↦ ⟨ball_subset_closedBall hz.1.2,hconf hz⟩
  have hTraceGraph : ∀ z ∈ ball p R \ {p}, z.2 = p.2 → G.symm (z,v z) ∈ range jG := by
    intro z hz hzt
    obtain ⟨y,hy⟩ := htrace z hz hzt
    exact ⟨(z.1,y),Prod.ext (Prod.ext rfl hzt.symm) hy⟩
  obtain ⟨q,hq,hqK,_,r,hr,hsmooth⟩ := gauged_continuation_boundary_removable
    (Ω := Ω) (j := jG) (e := Prod.map (id : R2 → R2) ι)
    (K := K) (Kg := A ×ˢ K) (p := p) (R := R) (v := v)
    G hf D hΩ (fixed_physical_graph_closed C hC.ne' hform)
    U base hTame' hjG (graphProductLabel_closed p.2 hclosed)
    (fixed_physical_graph_smoothEmbedding hi) hK (hA.prod hK) hGU upper hp hR hR1
    hv hEq henergy hconf hGraph hTraceGraph
  change ContMDiffOn Ib I ∞ (Function.update v p q.2) _ at hsmooth
  obtain ⟨y,hy⟩ := hq
  exact ⟨q.2,⟨y.2,congrArg Prod.snd hy⟩,hqK.2,r,hr,hsmooth⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.fixed_boundary_remove_native_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.fixed_boundary_remove_native_puncture
