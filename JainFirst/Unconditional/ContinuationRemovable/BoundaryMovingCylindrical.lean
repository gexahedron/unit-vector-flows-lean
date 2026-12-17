module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingWindow
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingLabels
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryFixedGeometry
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingCentralGradient
public import JainFirst.Unconditional.CrossBlock.Energy.PairArea
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart

/-! A boundary puncture of the ordinary moving cylindrical datum is removed
in the actual prescribed tapered gauge, then read in its original physical
moving lower label or its unchanged upper label. Both directions use the
same proof; there is no stationarity or limit-value premise. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
  ContinuationCentralSmallEnergy JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]
  {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

/-- A source-preserving cylindrical gauge with standard horizontal and tame
vertical blocks needs no separate boundary regularity argument. -/
theorem cylindrical_gauged_boundary_realization
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    (hFirst : ∀ q : R2 × M, (G q).1 = q.1)
    (hHoriz : ∀ (q : R2 × M) (a : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D) q a).1 =
        (-a.1.2,a.1.1))
    (hVert : ∀ (q : R2 × M) (a : TangentSpace I q.2), a ≠ 0 →
      (0 : ℝ) < (form).eval₂ q.2 a
        ((SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D) q (0,a)).2))
    {j : N₀ → M} (hj : hf.IsLagrangianEmbedding I₀ j) (hCJ : IsClosed (range j))
    {K : Set M} (hK : IsCompact K) (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {v : R2 → M}
    (hv : ContMDiffOn Ib I ∞ v ((Floer.closedStrip ∩ ball p ρ) \ {p}))
    (hEq : ∀ z ∈ openStrip ∩ ball p ρ, LocalContinuationEquation D v z)
    (hEn : IntegrableOn (localContinuationDensity D v) (Floer.closedStrip ∩ ball p ρ))
    (hvK : MapsTo v ((Floer.closedStrip ∩ ball p ρ) \ {p}) K)
    (hTrace : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
      (G.symm (z,v z)).2 ∈ range j) :
    ∃ x ∈ range j, (G (p,x)).2 ∈ K ∧ ∃ r ∈ Ioo 0 ρ, ContMDiffOn Ib I ∞
      (Function.update v p (G (p,x)).2) (Floer.closedStrip ∩ ball p r) := by
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let A := closedBall p ρ
  let Kg := G.symm '' (A ×ˢ K)
  have hc : IsCompact Kg := ((isCompact_closedBall (x := p) (r := ρ)).prod hK).image
    G.symm.contMDiff.continuous
  obtain ⟨C,hC,U,hGU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph
    form J hHoriz hVert hc
  let Ω := (graphPlaneForm C hC.ne').prod form
  have hΩ : Ω.IsNondegenerate := (graphPlane_nondegenerate C hC.ne').prod hf
  have hClosed : Ω.IsClosed := fixed_physical_graph_closed C hC.ne'
    ((SmoothForm.isClosed_def _).2 (Unconditional.CrossBlock.nativeForm_closed F))
  have hi := fixed_physical_graph_smoothEmbedding
    (cobordismFixedBoundary_fullAmbientInclusion F).isSmoothEmbedding_toFun
  have hGK : MapsTo (fun z ↦ G.symm (z,v z)) ((Floer.closedStrip ∩ ball p ρ) \ {p}) Kg :=
    fun z hz ↦ ⟨(z,v z),⟨ball_subset_closedBall hz.1.2,hvK hz⟩,rfl⟩
  let jG := Prod.map (graphBoundaryLine p.2) j
  have hLG : hΩ.IsLagrangianEmbedding (𝓘(ℝ).prod I₀) jG :=
    graphProductLabel_isLagrangian C hC.ne' p.2 hf hj
  have hcG : IsClosed (range jG) := graphProductLabel_closed p.2 hCJ
  have hTrG : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 → G.symm (z,v z) ∈ range jG := by
    intro z hz hzp
    rw [show range jG = {q : R2 | q.2 = p.2} ×ˢ range j from graphProductLabel_range p.2 j]
    have hh := (hFirst (G.symm (z,v z))).symm.trans
      (congrArg Prod.fst (G.apply_symm_apply (z,v z)))
    exact ⟨(congrArg Prod.snd hh).trans hzp,hTrace z hz hzp⟩
  have hp0 : p ∈ Floer.closedStrip := by
    change p.2 ∈ Icc (0 : ℝ) 1
    rw [hp]
    cases upper <;> simp
  let z₀ : R2 := (p.1 + ρ/2,p.2)
  have hz0 : z₀ ∈ ((Floer.closedStrip ∩ ball p ρ) \ {p}) := by
    have hh : dist z₀ p = ρ/2 := by
      rw [Prod.dist_eq,Real.dist_eq]
      simp only [z₀,add_sub_cancel_left,dist_self,abs_of_pos (by linarith : 0 < ρ/2),
        max_eq_left (by linarith : 0 ≤ ρ/2)]
    refine ⟨⟨hp0,mem_ball.2 (hh.trans_lt (by linarith))⟩,?_⟩
    intro he
    have heq := congrArg Prod.fst (mem_singleton_iff.mp he)
    change p.1 + ρ/2 = p.1 at heq
    linarith
  let base : U := ⟨G.symm (z₀,v z₀),hGU (hGK hz0)⟩
  obtain ⟨q,hqj,hqK,hq,r,hr,hs⟩ := gauged_continuation_boundary_removable G hf D hΩ hClosed U base
    hTame hLG hcG hi hK hc hGU upper hp hρ hρ1 hv hEq hEn hvK hGK hTrG
  rw [show range jG = {q : R2 | q.2 = p.2} ×ˢ range j from graphProductLabel_range p.2 j] at hqj
  have hqf : q.1 = p := (hFirst q).symm.trans hq
  have hqq : q = (p,q.2) := Prod.ext hqf rfl
  have hval : (G q).2 ∈ K := by
    obtain ⟨w,hw,heq⟩ := hqK
    simpa only [← heq,G.apply_symm_apply] using hw.2
  exact ⟨q.2,hqj.2,hqq ▸ hval,r,hr,hqq ▸ hs⟩

/-- Smooth filling of either boundary puncture of an actual moving cylindrical
continuation map. Its value lies on the original lower track at the original
source, or on the literal unchanged upper label, and in the original limit
target. -/
theorem moving_cylindrical_continuation_boundary_removable
    (hf : SmoothTwoForm.IsNondegenerate form) (D : ContinuationData form)
    {P : Set ((UnitSphere × UnitSphere) × (F → UnitSphere))}
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hf.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hf.IsLagrangianEmbedding I₁ j₁) (hCJ₀ : IsClosed (range j₀)) (hCJ₁ : IsClosed (range j₁))
    (hLower : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile P)
    {K : Set M} (hK : IsCompact K) (upper : Bool) {p : R2} (hp : p.2 = if upper then 1 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {v : R2 → M}
    (hv : ContMDiffOn Ib I ∞ v ((Floer.closedStrip ∩ ball p ρ) \ {p}))
    (hEq : ∀ z ∈ openStrip ∩ ball p ρ, LocalContinuationEquation D v z)
    (hEn : IntegrableOn (localContinuationDensity D v) (Floer.closedStrip ∩ ball p ρ))
    (hvK : MapsTo v ((Floer.closedStrip ∩ ball p ρ) \ {p}) K)
    (hTrace : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
      v z ∈ if upper then range j₁ else
        cobordismFixedBoundaryLower (movingProfile W forward (stripParameter z.1)) P) :
    ∃ x ∈ (if upper then range j₁ else
      cobordismFixedBoundaryLower (movingProfile W forward (stripParameter p.1)) P),
      x ∈ K ∧ ∃ r ∈ Ioo 0 ρ, ContMDiffOn Ib I ∞ (Function.update v p x) (Floer.closedStrip ∩ ball p r) := by
  cases upper
  · have hp0 : p.2 = 0 := hp
    have hTr : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
        ((physicalGraphGauge W forward).symm (z,v z)).2 ∈ range j₀ := by
      intro z hz hzp
      rw [hLower]
      apply (physicalGraphGauge_lower_membership W forward P (hzp.trans hp0) _).1
      have hh := congrArg Prod.snd ((physicalGraphGauge (F := F) W forward).apply_symm_apply (z,v z))
      change (physicalGraphGauge W forward (z,((physicalGraphGauge W forward).symm (z,v z)).2)).2 =
        v z at hh
      rw [hh]
      exact hTrace z hz hzp
    obtain ⟨x,hx,hxK,r,hr,hs⟩ := cylindrical_gauged_boundary_realization
      (physicalGraphGauge W forward) hf D (physicalGraphGauge_first W forward)
      (gaugedGraphACS_horizontal W forward hf D) (gaugedGraphACS_vertical_tame W forward hf D)
      hj₀ hCJ₀ hK false hp hρ hρ1 hv hEq hEn hvK hTr
    refine ⟨(physicalGraphGauge W forward (p,x)).2,?_,hxK,r,hr,hs⟩
    exact (physicalGraphGauge_lower_membership W forward P hp0 x).2 (hLower ▸ hx)
  · have hp1 : p.2 = 1 := hp
    have hTr : ∀ z ∈ ball p ρ \ {p}, z.2 = p.2 →
        ((physicalGraphGauge W forward).symm (z,v z)).2 ∈ range j₁ := by
      intro z hz hzp
      have hh := congrArg Prod.snd ((physicalGraphGauge (F := F) W forward).apply_symm_apply (z,v z))
      change (physicalGraphGauge W forward (z,((physicalGraphGauge W forward).symm (z,v z)).2)).2 =
        v z at hh
      rw [physicalGraphGauge_upper_value W forward (hzp.trans hp1)] at hh
      rw [hh]
      exact hTrace z hz hzp
    obtain ⟨x,hx,hxK,r,hr,hs⟩ := cylindrical_gauged_boundary_realization
      (physicalGraphGauge W forward) hf D (physicalGraphGauge_first W forward)
      (gaugedGraphACS_horizontal W forward hf D) (gaugedGraphACS_vertical_tame W forward hf D)
      hj₁ hCJ₁ hK true hp hρ hρ1 hv hEq hEn hvK hTr
    rw [physicalGraphGauge_upper_value W forward hp1] at hs hxK
    exact ⟨x,hx,hxK,r,hr,hs⟩

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.moving_cylindrical_continuation_boundary_removable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.moving_cylindrical_continuation_boundary_removable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.cylindrical_gauged_boundary_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.cylindrical_gauged_boundary_realization
