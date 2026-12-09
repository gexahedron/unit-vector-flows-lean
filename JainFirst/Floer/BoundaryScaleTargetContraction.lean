module

public import JainFirst.LagrangianBoundaryChart
public import JainFirst.Floer.StripDomain
import all JainFirst.LagrangianBoundaryChart

/-!
# Label-preserving contractions near the physical boundary value

A chosen genuine Lagrangian embedding and a frozen tame target structure
supply a centered boundary chart. On a sufficiently small metric ball,
radial contraction in that chart retains the literal boundary label and
can be made to stay in any neighborhood of the marked real node.
-/

public noncomputable section

open Filter Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN ∞ N]

/-- Small actual nodes of a smooth Lagrangian support can be filled inside
an arbitrarily small target neighborhood, without leaving their true label
on the physical boundary. -/
theorem exists_lagrangianBoundary_node_contraction {form : SmoothTwoForm IM M}
    (hω : form.IsNondegenerate) {J : SmoothAlmostComplexStructure IM M} (hJ : form.Tames J)
    {j : N → M} (hj : hω.IsLagrangianEmbedding IN j)
    {q : M} (hq : q ∈ range j) {η : ℝ} (hη : 0 < η) :
    ∃ (δ : ℝ), 0 < δ ∧ δ ≤ η ∧ ∃ T : C(ChordInterval × ball q δ, M),
      (∀ x, T (0, x) = x.val) ∧ (∀ x, T (1, x) = q) ∧
      (∀ τ x, x.val ∈ range j → T (τ, x) ∈ range j) ∧
      ∀ p, dist (T p) q < η := by
  obtain ⟨x₀, rfl⟩ := hq
  obtain ⟨ψ, hp, hψ0, hψL, _, _⟩ := exists_lagrangianBoundaryChart hω hJ hj x₀
  let k := finrank ℝ F
  let V := BoundaryCoordinates k
  let S := boundaryPlane k
  let q := j x₀
  let f := ψ.toOpenPartialHomeomorph
  change q ∈ f.source at hp
  change f q = 0 at hψ0
  change f.IsImage (range j) S at hψL
  have h0 : (0 : V) ∈ f.target := hψ0 ▸ f.map_source hp
  have hInv0 : f.symm (0 : V) = q := by rw [← hψ0, f.left_inv hp]
  have hψsymm : ContinuousAt f.symm (0 : V) :=
    f.continuousOn_symm.continuousAt (f.open_target.mem_nhds h0)
  have hNear : f.target ∩ (f.symm ⁻¹' ball q η) ∈ 𝓝 (0 : V) :=
    inter_mem (f.open_target.mem_nhds h0) <| hψsymm.tendsto (hInv0.symm ▸ ball_mem_nhds q hη)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.1 hNear
  have hψcont : ContinuousAt f.toFun q :=
    f.continuousOn.continuousAt (f.open_source.mem_nhds hp)
  have hBall : ball (0 : V) r ∈ 𝓝 (f q) := by rw [hψ0]; exact ball_mem_nhds 0 hr
  have hNear' : f.source ∩ (f ⁻¹' ball (0 : V) r) ∈ 𝓝 q :=
    inter_mem (f.open_source.mem_nhds hp) <| hψcont.tendsto hBall
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.1 hNear'
  let δ := min d η
  have hδ : 0 < δ := lt_min hd hη
  have hRead (x : ball q δ) : x.val ∈ f.source ∧ f x.val ∈ ball (0 : V) r :=
    hD (ball_subset_ball (min_le_left d η) x.property)
  let A (p : ChordInterval × ball q δ) : V := (1 - (p.1 : ℝ)) • f p.2.val
  have hA (p : ChordInterval × ball q δ) : A p ∈ ball (0 : V) r := by
    rw [mem_ball_zero_iff]
    change ‖(1 - (p.1 : ℝ)) • f p.2.val‖ < r
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [p.1.property.1])).trans_lt
      (mem_ball_zero_iff.1 (hRead p.2).2)
  have hAtarget (p : ChordInterval × ball q δ) : A p ∈ f.target := (hR (hA p)).1
  have hψ' : Continuous (fun x : ball q δ ↦ f x.val) :=
    (f.continuousOn.mono fun x hx ↦ (hRead ⟨x, hx⟩).1).domRestrict
  have hAcont : Continuous A := by
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hψ'.comp continuous_snd)
  let T : C(ChordInterval × ball q δ, M) :=
    ⟨fun p ↦ f.symm (A p), f.continuousOn_symm.comp_continuous hAcont hAtarget⟩
  refine ⟨δ, hδ, min_le_right d η, T, ?_, ?_, ?_, ?_⟩
  · intro x
    change f.symm ((1 - ((0 : ChordInterval) : ℝ)) • f x.val) = x.val
    simp only [Set.Icc.coe_zero, sub_zero, one_smul]
    exact f.left_inv (hRead x).1
  · intro x
    change f.symm ((1 - ((1 : ChordInterval) : ℝ)) • f x.val) = q
    simp only [Set.Icc.coe_one, sub_self, zero_smul]
    exact hInv0
  · intro τ x hx
    have hv : f x.val ∈ S := (hψL (hRead x).1).2 hx
    have hAv : A (τ, x) ∈ S := S.smul_mem _ hv
    exact (hψL.symm (hAtarget (τ, x))).2 hAv
  · intro p
    exact (hR (hA p)).2

end JainFirst.Floer.V4
