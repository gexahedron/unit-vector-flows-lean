module

public import JainFirst.NativeInterface.V2.ComponentClusterOrder
public import JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.V4.RelativeRescaling

/-!
In a same-arity limit, the three fixed parent punctures determine the gauge.
Uniform convergence in that gauge controls all moving punctures. The angle
coordinate on the closed normalized arc is a topological embedding.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private theorem normalized_puncture_reference {n : ℕ} (hn : 2 ≤ n) {d : Domain n}
    (hd : d ∈ NormalizedDomain n) (i : Fin 3) :
    d.puncture (frameIndex hn i) = normalizedTriangle.puncture i := by
  apply congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * I))
  fin_cases i
  · change d.angle 0 = normalizedTriangle.angle 0
    exact hd.1.trans normalizedTriangle_mem.1.symm
  · change d.angle (firstInput hn) = normalizedTriangle.angle 1
    exact (hd.2.2 (firstInput hn) rfl).trans (normalizedTriangle_mem.2.2 1 rfl).symm
  · change d.angle (Fin.last n) = normalizedTriangle.angle (Fin.last 2)
    exact hd.2.1.trans normalizedTriangle_mem.2.1.symm

private theorem normalized_angle_bounded {n : ℕ} {d : Domain n} (hd : d ∈ NormalizedDomain n)
    (i : Fin (n + 1)) : d.angle i ∈ Icc 0 (4 * Real.pi / 3) :=
  ⟨d.angle_nonneg i, (d.ordered.monotone (Fin.le_last i)).trans_eq hd.2.1⟩

private theorem normalizedDomain_tendsto_of_punctures {n : ℕ}
    (ds : ℕ → Domain n) (e : Domain n) (hds : ∀ k, ds k ∈ NormalizedDomain n)
    (he : e ∈ NormalizedDomain n)
    (hp : ∀ i, Tendsto (fun k ↦ (ds k).puncture i) atTop (𝓝 (e.puncture i))) :
    Tendsto ds atTop (𝓝 e) := by
  let K : Set ℝ := Icc 0 (4 * Real.pi / 3)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let phase : K → ℂ := fun θ ↦ Complex.exp ((θ.val : ℂ) * I)
  have hphase : Continuous phase := Complex.continuous_exp.comp
    ((Complex.ofRealCLM.continuous.comp continuous_subtype_val).mul continuous_const)
  have hinj : Injective phase := by
    intro a b hab
    apply Subtype.ext
    exact Circle.exp_injOn_Icc (a := 0) (b := 4 * Real.pi / 3) (by linarith [Real.pi_pos])
      a.property b.property (Subtype.ext hab)
  have hemb := hphase.isClosedEmbedding hinj
  have hind : IsInducing (fun d : Domain n ↦ d.angle) := IsInducing.induced _
  apply hind.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  let angles (k : ℕ) : K := ⟨(ds k).angle i, normalized_angle_bounded (hds k) i⟩
  let θ : K := ⟨e.angle i, normalized_angle_bounded he i⟩
  have h : Tendsto angles atTop (𝓝 θ) := hemb.tendsto_nhds_iff.mpr (hp i)
  exact continuous_subtype_val.continuousAt.tendsto.comp h

private theorem normalizedParents_tendsto_of_rescaled_punctures {n : ℕ} (hn : 2 ≤ n)
    (ds : ℕ → Domain n) (d : Domain n) (φ : ℕ → DiscAutomorphism)
    (hds : ∀ k, ds k ∈ NormalizedDomain n)
    (hφ : ∀ i, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop (𝓝 (d.puncture i))) :
    Tendsto ds atTop (𝓝 ((stableNormalizedDomain hn d).val)) := by
  let e := stableNormalizedDomain hn d
  let f (k : ℕ) := (φ k).symm.trans (stableNormalizer hn d)
  have hclosed (k : ℕ) (i : Fin (n + 1)) : (ds k).puncture i ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)
  have hlim (i : Fin (n + 1)) :
      Tendsto (fun k ↦ (f k).toFun ((ds k).puncture i)) atTop (𝓝 (e.val.puncture i)) := by
    have hin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hφ i)
      (Eventually.of_forall fun k ↦ (φ k).mapsTo_closed_inv (hclosed k i))
    have hc := (stableNormalizer hn d).continuous _ (sphere_subset_closedBall (d.puncture_mem_discBoundary i))
    simpa only [f, e, DiscAutomorphism.trans, DiscAutomorphism.symm, Function.comp_def,
      stableNormalizer_puncture] using hc.tendsto.comp hin
  let p := normalizedTriangle.puncture
  have href (k : ℕ) (i : Fin 3) : (ds k).puncture (frameIndex hn i) = p i :=
    normalized_puncture_reference hn (hds k) i
  have hrefe (i : Fin 3) : e.val.puncture (frameIndex hn i) = p i :=
    normalized_puncture_reference hn e.property i
  have hfixed (i : Fin 3) : Tendsto (fun k ↦ (f k).toFun (p i)) atTop (𝓝 (p i)) := by
    simpa only [href, hrefe] using hlim (frameIndex hn i)
  have hjet := Floer.V4.discAutomorphism_tendsto_jets_of_three_matches (S := closedDisc)
    (K := closedDisc) f (fun _ ↦ p) (fun k i ↦ (f k).toFun (p i)) p
    (Floer.V4.polygonDomain_puncture_injective normalizedTriangle) (fun _ ↦ tendsto_const_nhds) hfixed
    (fun _ i ↦ sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i))
    (fun _ _ ↦ rfl) Subset.rfl (Floer.V4.uniqueDiffOn_closedBall_of_pos (0 : ℂ) one_pos)
    (isCompact_closedBall 0 1) Subset.rfl 0
  have hu : TendstoUniformlyOn (fun k ↦ (f k).toFun) id atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hjet
  refine normalizedDomain_tendsto_of_punctures ds e.val hds e.property ?_
  intro i
  apply (hlim i).congr_dist
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with k hk
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
  exact hk ((ds k).puncture i) (hclosed k i)

/-- If the parents are already normalized, their own angle coordinates converge
to the normalized representative of the limiting component. -/
theorem normalizedParents_tendsto_of_componentLimit_same_arity {O : Type} {n : ℕ} (hn : 1 ≤ n)
    (X Y : Fin (n + 2) → O) (ds : ℕ → Domain (n + 1)) (d : Domain (n + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (n + 2))
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π) (hds : ∀ k, ds k ∈ NormalizedDomain (n + 1)) :
    Tendsto ds atTop (𝓝 (stableNormalizedDomain (by omega : 2 ≤ n + 1) d).val) := by
  have hπ := componentLimit_same_arity_cluster_eq_id X Y ds d φ π hφ
  refine normalizedParents_tendsto_of_rescaled_punctures (by omega) ds d φ hds ?_
  intro i
  simpa only [hπ, id_eq] using hφ.2.2.1 i

/-- Choosing a normalized representative of each parent yields convergence in
the normalized domain space without a normalization hypothesis on the parents. -/
theorem normalizedDomain_tendsto_of_componentLimit_same_arity {O : Type} {n : ℕ} (hn : 1 ≤ n)
    (X Y : Fin (n + 2) → O) (ds : ℕ → Domain (n + 1)) (d : Domain (n + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (n + 2))
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π) :
    Tendsto (fun k ↦ stableNormalizedDomain (by omega : 2 ≤ n + 1) (ds k))
      atTop (𝓝 (stableNormalizedDomain (by omega : 2 ≤ n + 1) d)) := by
  have hn' : 2 ≤ n + 1 := by omega
  let es (k : ℕ) := stableNormalizedDomain hn' (ds k)
  let ψ (k : ℕ) := (φ k).trans (stableNormalizer hn' (ds k))
  have hπ := componentLimit_same_arity_cluster_eq_id X Y ds d φ π hφ
  apply tendsto_subtype_rng.2
  refine normalizedParents_tendsto_of_rescaled_punctures hn' (fun k ↦ (es k).val) d ψ
    (fun k ↦ (es k).property) ?_
  intro i
  simpa only [ψ, es, DiscAutomorphism.trans, Function.comp_apply,
    stableNormalizer_inv_puncture, hπ, id_eq] using hφ.2.2.1 i


end JainFirst.NativeInterface.V2
