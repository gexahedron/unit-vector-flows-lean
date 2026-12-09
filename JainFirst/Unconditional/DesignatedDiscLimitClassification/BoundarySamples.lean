module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BoundaryGauge
public import JainFirst.Floer.UnaryStripSides
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.NativeNullaryExclusion
import all JainFirst.NativeInterface.V2.Boundary

/-! Native disc sources supply infinitely many exact points on a literal
boundary label. Three surviving away from the finite true node flags
force each actual converging spherical gauge to preserve the full circle. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- Exact genuine boundary samples on one fixed actual side, in a spherical
Cayley coordinate. Injectivity supplies as many distinct points as needed. -/
structure NativeBoundarySampleFamily (c : BuildingComponent D J) where
  gauge : GL (Fin 2) ℂ
  realBoundary : ∀ p : OnePoint ℂ, gauge • p ∈ discSphereBoundary ↔ p ∈ extendedRealLine
  label : O
  x : ℝ → ℝ
  x_injective : Injective x
  point : ℝ → ℂ
  point_eq : ∀ t, gauge • ((x t : ℂ) : OnePoint ℂ) = (point t : OnePoint ℂ)
  point_source : ∀ t, (point t : OnePoint ℂ) ∈ c.source D J
  point_side : ∀ t, (point t : OnePoint ℂ) ∈ c.side D J label

/-- The original time-zero side of a true unary main component. The
parameter and side are the literal unary strip chart, not substitute ends. -/
def nativeBoundarySamples_main {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    (d : PolygonDomain 1)
    (u : FilledPolygon (D.expand 1 X d) (L ∘ FloerGeometry.sideLabels X) (D.endPaths X x z)) :
    NativeBoundarySampleFamily (.main 1 X x z d u : BuildingComponent D J) where
  gauge := upperGL d
  realBoundary := upperGL_mem_discSphereBoundary_iff d
  label := FloerGeometry.sideLabels X 1
  x := fun t ↦ -Real.exp (-Real.pi*t)
  x_injective := by
    intro t t' h
    have he : Real.exp (-Real.pi*t) = Real.exp (-Real.pi*t') := neg_injective h
    have hEq := Real.exp_injective he
    exact mul_left_cancel₀ (neg_ne_zero.2 Real.pi_pos.ne') hEq
  point := fun t ↦ unaryFullStripChart d (t,0)
  point_eq := by
    intro t
    have ht : (t,0) ∈ Floer.closedStrip := ⟨le_rfl,zero_le_one⟩
    simpa only [stripExp_zero,Complex.ofReal_neg] using upperGL_smul_stripExp d ht
  point_source := by
    intro t
    exact ⟨_,d.side_subset_surface 1 ((unaryFullStripChart_sides d t).1),rfl⟩
  point_side := by
    intro t
    exact ⟨_,⟨1,rfl,(unaryFullStripChart_sides d t).1⟩,rfl⟩

/-- Exact boundary points at the actual label of a native disc bubble. -/
def nativeBoundarySamples_disc (a : O) (d : HolomorphicDisc I (L a) (J a)) :
    NativeBoundarySampleFamily (.disc a d : BuildingComponent D J) := by
  classical
  let w (t : ℝ) : ℂ := ((t:ℂ)-Complex.I)/((t:ℂ)+Complex.I)
  have hw (t : ℝ) : cayleyGL • ((t:ℂ) : OnePoint ℂ) = (w t : OnePoint ℂ) :=
    cayleyGL_smul_coe (by simp)
  have hwB (t : ℝ) : w t ∈ discBoundary := by
    have h := (cayley_mem_discSphereBoundary_iff ((t:ℂ) : OnePoint ℂ)).2
      (Or.inr ⟨t,rfl⟩)
    rw [hw t] at h
    obtain ⟨z,hz,hzw⟩ := h
    rwa [← OnePoint.coe_injective hzw]
  refine ⟨cayleyGL,cayley_mem_discSphereBoundary_iff,a,id,injective_id,w,hw,?_,?_⟩
  · intro t
    exact ⟨w t,sphere_subset_closedBall (hwB t),rfl⟩
  · intro t
    change (w t : OnePoint ℂ) ∈ (if a = a then ((↑) : ℂ → OnePoint ℂ) '' discBoundary else ∅)
    rw [ite_eq_left rfl]
    exact ⟨w t,hwB t,rfl⟩

/-- Keep the supplied convergence gauge. The actual native boundary
readback at three compact singleton tests makes it boundary-preserving
eventually, although the carrier allowed arbitrary sphere gauges. -/
theorem eventual_native_boundary_preservation
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    {r : Fin (B.val.edges+1) → ℕ → SphereAutomorphism}
    (v : Fin (B.val.edges+1)) (W : NativeBoundarySampleFamily (B.val.component v))
    (hBoundary : ∀ a K, IsCompact K → K ⊆ smoothBuildingLocus D J B v →
      (∀ w ∈ K, (w : OnePoint ℂ) ∈ (B.val.component v).side D J a) →
      ∀ᶠ m in atTop, ∀ w ∈ K, ∃ j, FloerGeometry.sideLabels X j = a ∧
        (((r v m) (w : OnePoint ℂ)).elim 0 id) ∈ (u m).val.1.side j) :
    ∀ᶠ m in atTop, ∀ p : OnePoint ℂ, r v m p ∈ discSphereBoundary ↔ p ∈ discSphereBoundary := by
  classical
  let F := DesignatedBrokenPairLimits.building_node_flags B v
  have hF : F.Finite := DesignatedBrokenPairLimits.building_node_flags_finite B v
  have hPoint : Injective W.point := by
    intro t t' hEq
    apply W.x_injective
    apply Complex.ofReal_injective
    apply OnePoint.coe_injective
    exact smul_left_cancel W.gauge (by rw [W.point_eq,W.point_eq,hEq])
  let bad := W.point ⁻¹' F
  have hbad : bad.Finite := hF.preimage hPoint.injOn
  obtain ⟨t₁,ht₁⟩ := hbad.exists_notMem
  obtain ⟨t₂,ht₂⟩ := (hbad.insert t₁).exists_notMem
  obtain ⟨t₃,ht₃⟩ := ((hbad.insert t₁).insert t₂).exists_notMem
  have h₂₁ : t₂ ≠ t₁ := fun h ↦ ht₂ (by rw [h]; exact mem_insert t₁ bad)
  have h₃₁ : t₃ ≠ t₁ := fun h ↦ ht₃ (by rw [h]; exact mem_insert_of_mem _ (mem_insert t₁ bad))
  have h₃₂ : t₃ ≠ t₂ := fun h ↦ ht₃ (by rw [h]; exact mem_insert t₂ (insert t₁ bad))
  have ht₂' : t₂ ∉ bad := fun h ↦ ht₂ (mem_insert_of_mem _ h)
  have ht₃' : t₃ ∉ bad := fun h ↦ ht₃ (mem_insert_of_mem _ (mem_insert_of_mem _ h))
  have hRead (t : ℝ) (ht : t ∉ bad) :
      ∀ᶠ m in atTop, ∃ j : Fin 2,
        ((r v m) (W.gauge • ((W.x t : ℂ) : OnePoint ℂ))).elim 0 id ∈ (u m).val.1.side j := by
    let K := ({W.point t} : Set ℂ)
    have hK : IsCompact K := isCompact_singleton
    have hKL : K ⊆ smoothBuildingLocus D J B v := by
      intro w hw
      obtain rfl : w = W.point t := mem_singleton_iff.1 hw
      exact ⟨W.point_source t,fun e p q he ↦
        ⟨fun hp hpt ↦ ht ⟨e,p,q,he,Or.inl ⟨hp,hpt⟩⟩,
          fun hq hqt ↦ ht ⟨e,p,q,he,Or.inr ⟨hq,hqt⟩⟩⟩⟩
    have hKS : ∀ w ∈ K, (w : OnePoint ℂ) ∈ (B.val.component v).side D J W.label := by
      intro w hw
      obtain rfl : w = W.point t := mem_singleton_iff.1 hw
      exact W.point_side t
    filter_upwards [hBoundary W.label K hK hKL hKS] with m hm
    obtain ⟨j,_,hj⟩ := hm (W.point t) rfl
    exact ⟨j,by rw [W.point_eq]; exact hj⟩
  exact eventually_native_boundary_gauge_of_three_samples W.gauge W.realBoundary (r v)
    (fun m ↦ (u m).val.1)
    (fun h ↦ h₂₁ (W.x_injective h).symm) (fun h ↦ h₃₁ (W.x_injective h).symm)
    (fun h ↦ h₃₂ (W.x_injective h).symm)
    (hRead t₁ ht₁) (hRead t₂ ht₂') (hRead t₃ ht₃')

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.eventual_native_boundary_preservation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.eventual_native_boundary_preservation
