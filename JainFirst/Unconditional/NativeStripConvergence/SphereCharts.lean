module

public import JainFirst.Unconditional.NativeStripConvergence.Transfer
public import JainFirst.TrineTopologicalCore
public import JainFirst.Floer.SphereProduct
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Native strip convergence: two-point charts of the ambient sphere products

Blueprint action `collar-coverage--native-strip-convergence`.

The strip-level reading of native convergence uses `[CompactSpace M]` and `TwoPointCharts I M`.
Both hold for the ambient manifolds of the required pairs, with their actual (Mathlib) atlases:

* `twoPointCharts_unitSphere`: the round sphere `UnitSphere` with the stereographic charts
  (`chartAt v = stereographic' 2 (-v)`, source `{-v}ᶜ`);
* `TwoPointCharts.prod`, `TwoPointCharts.pi`: products and finite products, with the product
  charts;
* `twoPointCharts_trineProduct`: `TrineProduct` with the model `I₃`;
* `twoPointCharts_sphereProduct`: `D → UnitSphere` with `sphereProductModel D`;
* `compactSpace_trineProduct`, `compactSpace_sphereProduct`: compactness.
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false

theorem mem_chartAt_source_unitSphere (x₀ y : UnitSphere) :
    y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source ↔ (y : Vec3) ≠ -(x₀ : Vec3) := by
  have : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  change y ∈ (stereographic' 2 (-x₀)).source ↔ _
  rw [stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff, ← Subtype.coe_inj,
    coe_neg_sphere]

/-- A point of the sphere avoiding two given points. -/
theorem exists_unitSphere_ne (p q : UnitSphere) : ∃ y : UnitSphere, y ≠ p ∧ y ≠ q := by
  let e : Fin 3 → UnitSphere := fun i ↦ ⟨EuclideanSpace.single i 1, by simp⟩
  have key : ∀ i j : Fin 3, i ≠ j → e i ≠ e j := by
    intro i j hij h
    have h' := congrArg (fun z : UnitSphere ↦ (z : Vec3) i) h
    simp [e, hij] at h'
  by_cases h0 : e 0 ≠ p ∧ e 0 ≠ q
  · exact ⟨_, h0⟩
  by_cases h1 : e 1 ≠ p ∧ e 1 ≠ q
  · exact ⟨_, h1⟩
  by_cases h2 : e 2 ≠ p ∧ e 2 ≠ q
  · exact ⟨_, h2⟩
  exfalso
  rw [not_and_or, not_not, not_not] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    first
    | exact key 0 1 (by decide) (h0.trans h1.symm)
    | exact key 0 2 (by decide) (h0.trans h2.symm)
    | exact key 1 2 (by decide) (h1.trans h2.symm)

/-- **Two-point charts on the round sphere.** -/
theorem twoPointCharts_unitSphere : TwoPointCharts (𝓡 2) UnitSphere := by
  intro p q
  obtain ⟨y, hp, hq⟩ := exists_unitSphere_ne (-p) (-q)
  refine ⟨y, ?_, ?_⟩ <;> rw [extChartAt_source, mem_chartAt_source_unitSphere]
  · intro h
    apply hp
    apply Subtype.ext
    rw [coe_neg_sphere, h, neg_neg]
  · intro h
    apply hq
    apply Subtype.ext
    rw [coe_neg_sphere, h, neg_neg]

section Products

variable {E H M E' H' M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [MetricSpace M'] [ChartedSpace H' M']

/-- Products of manifolds with two-point charts have two-point charts. -/
theorem TwoPointCharts.prod (h : TwoPointCharts I M) (h' : TwoPointCharts I' M') :
    TwoPointCharts (I.prod I') (M × M') := by
  intro p q
  obtain ⟨y, hp, hq⟩ := h p.1 q.1
  obtain ⟨y', hp', hq'⟩ := h' p.2 q.2
  refine ⟨(y, y'), ?_, ?_⟩ <;>
    rw [extChartAt_source, prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source] <;>
    rw [extChartAt_source] at hp hq hp' hq'
  · exact ⟨hp, hp'⟩
  · exact ⟨hq, hq'⟩

/-- Finite products of manifolds with two-point charts have two-point charts. -/
theorem TwoPointCharts.pi {ι : Type} [Fintype ι] {Ei Hi Mi : ι → Type}
    [∀ i, NormedAddCommGroup (Ei i)] [∀ i, NormedSpace ℝ (Ei i)] [∀ i, TopologicalSpace (Hi i)]
    {Ii : ∀ i, ModelWithCorners ℝ (Ei i) (Hi i)} [∀ i, MetricSpace (Mi i)]
    [∀ i, ChartedSpace (Hi i) (Mi i)] (h : ∀ i, TwoPointCharts (Ii i) (Mi i)) :
    TwoPointCharts (ModelWithCorners.pi Ii) (∀ i, Mi i) := by
  intro p q
  choose y hp hq using fun i ↦ h i (p i) (q i)
  refine ⟨y, ?_, ?_⟩ <;> rw [extChartAt_source, piChartedSpace_chartAt] <;>
    simp only [OpenPartialHomeomorph.pi, PartialEquiv.pi_source, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  · exact fun i ↦ by simpa only [extChartAt_source] using hp i
  · exact fun i ↦ by simpa only [extChartAt_source] using hq i

end Products

/-- **Two-point charts on the trine product** with the model `I₃`. -/
theorem twoPointCharts_trineProduct :
    TwoPointCharts (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      TrineProduct :=
  twoPointCharts_unitSphere.prod (twoPointCharts_unitSphere.prod twoPointCharts_unitSphere)

/-- **Two-point charts on the sphere products** `D → UnitSphere` with `sphereProductModel D`. -/
theorem twoPointCharts_sphereProduct (D : Type) [Fintype D] :
    TwoPointCharts (Floer.sphereProductModel D) (D → UnitSphere) :=
  TwoPointCharts.pi fun _ ↦ twoPointCharts_unitSphere

theorem compactSpace_trineProduct : CompactSpace TrineProduct := inferInstance

theorem compactSpace_sphereProduct (D : Type) [Fintype D] : CompactSpace (D → UnitSphere) :=
  inferInstance

end JainFirst.Unconditional.NativeStripConvergence
