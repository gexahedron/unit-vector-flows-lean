module

public import JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.ComponentAngleConvergence
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence
import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.V5.Cards.ClassInvariantDomains
import all JainFirst.Floer.GeometricCounts

/-!
# Labels in a same-arity component limit

After normalizing the parents, the rescalings converge uniformly to the
fixed normalizer of the limiting representative. An interior test point
of each limiting side therefore lies on the corresponding parent side
eventually. The labels follow from the actual labelled component limit.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.NativeInterface.V2

open Floer

/-- Stable normalization sends each open side onto its corresponding normalized side. -/
theorem stableNormalizer_image_side {n : ℕ} (hn : 2 ≤ n) (d : Domain n) (i : Fin (n + 1)) :
    (stableNormalizer hn d).toFun '' d.side i = (stableNormalizedDomain hn d).val.side i := by
  let f := stableNormalizer hn d
  let e := stableNormalizedDomain hn d
  let hm := stableNormalizer_inv_puncture hn d
  have hside := pullbackNormalizedDomain_image_side d e f.symm hm e i
  have he : pullbackNormalizedDomain d e f.symm hm e = d :=
    pullbackNormalizedDomain_self d e f.symm hm
  rw [he] at hside
  change f.toFun '' d.side i = e.val.side i
  rw [← hside]
  exact f.inverse.2.image_image' (fun _ hz ↦ (e.val.side_subset_surface i hz).1)

private theorem angle_le_sideStart_of_lt {n : ℕ} (d : Domain n) {i j : Fin (n + 1)}
    (hij : i < j) : d.angle i ≤ Floer.V5.sideStart d j := by
  have hv : i.val < j.val := hij
  have hj : j.val ≠ 0 := by omega
  unfold Floer.V5.sideStart
  rw [ite_eq_right hj]
  apply d.ordered.monotone
  change i.val ≤ j.val - 1
  omega

private theorem sideStart_ge_period {n : ℕ} (d : Domain n) (i : Fin (n + 1)) :
    d.angle (Fin.last n) - 2 * Real.pi ≤ Floer.V5.sideStart d i := by
  unfold Floer.V5.sideStart
  split
  · exact le_rfl
  · exact (sub_nonpos.mpr (d.angle_lt (Fin.last n)).le).trans (d.angle_nonneg _)

private theorem side_index_eq {n : ℕ} (d : Domain n) {i j : Fin (n + 1)} {z : ℂ}
    (hi : z ∈ d.side i) (hj : z ∈ d.side j) : i = j := by
  rcases hi with ⟨θ, hθ, eqθ⟩
  rcases hj with ⟨η, hη, eqη⟩
  change θ ∈ Ioo (Floer.V5.sideStart d i) (d.angle i) at hθ
  change η ∈ Ioo (Floer.V5.sideStart d j) (d.angle j) at hη
  have hmem (k : Fin (n + 1)) {t : ℝ}
      (ht : t ∈ Ioo (Floer.V5.sideStart d k) (d.angle k)) :
      t ∈ Ico (d.angle (Fin.last n) - 2 * Real.pi) (d.angle (Fin.last n)) :=
    ⟨(sideStart_ge_period d k).trans ht.1.le,
      ht.2.trans_le (d.ordered.monotone (Fin.le_last k))⟩
  have heq : θ = η := Circle.exp_injOn_Ico (by ring_nf; exact le_rfl)
    (hmem i hθ) (hmem j hη) (Subtype.ext (eqθ.trans eqη.symm))
  rcases lt_trichotomy i j with hij | hij | hji
  · exfalso
    linarith [hθ.2, hη.1, angle_le_sideStart_of_lt d hij]
  · exact hij
  · exfalso
    linarith [hη.2, hθ.1, angle_le_sideStart_of_lt d hji]

private theorem continuous_angle {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun d : Domain n ↦ d.angle i) :=
  (continuous_apply i).comp continuous_induced_dom

private theorem continuous_sideStart {n : ℕ} (i : Fin (n + 1)) :
    Continuous (fun d : Domain n ↦ Floer.V5.sideStart d i) := by
  by_cases hi : i.val = 0
  · simpa only [Floer.V5.sideStart, hi, ite_true, Function.comp_def] using!
      (continuous_sub_right (2 * Real.pi)).comp (continuous_angle (Fin.last n))
  · simpa only [Floer.V5.sideStart, hi, ite_false] using
      continuous_angle (⟨i.val - 1, by omega⟩ : Fin (n + 1))

private theorem eventually_mem_side_of_tendsto {n : ℕ} {ds : ℕ → Domain n} {d : Domain n}
    {w : ℕ → Circle} {z : Circle} (hd : Tendsto ds atTop (𝓝 d)) (hw : Tendsto w atTop (𝓝 z))
    {i : Fin (n + 1)} (hz : (z : ℂ) ∈ d.side i) :
    ∀ᶠ j in atTop, (w j : ℂ) ∈ (ds j).side i := by
  rcases hz with ⟨θ, hθ, heq⟩
  change θ ∈ Ioo (Floer.V5.sideStart d i) (d.angle i) at hθ
  let l := (Floer.V5.sideStart d i + θ) / 2
  let r := (θ + d.angle i) / 2
  have hl : Floer.V5.sideStart d i < l := by dsimp [l]; linarith [hθ.1]
  have hr : r < d.angle i := by dsimp [r]; linarith [hθ.2]
  have hθ' : θ ∈ Ioo l r := by
    constructor <;> dsimp [l, r] <;> linarith [hθ.1, hθ.2]
  have hopen : IsOpen (Circle.exp '' Ioo l r) := Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo
  have hArc : z ∈ Circle.exp '' Ioo l r := ⟨θ, hθ', Subtype.ext heq⟩
  have hleft := (((continuous_sideStart i).tendsto d).comp hd).eventually (gt_mem_nhds hl)
  have hright := (((continuous_angle i).tendsto d).comp hd).eventually (lt_mem_nhds hr)
  filter_upwards [hw.eventually (hopen.mem_nhds hArc), hleft, hright] with j hj hlo hhi
  obtain ⟨u, hu, he⟩ := hj
  exact ⟨u, ⟨lt_trans hlo hu.1, lt_trans hu.2 hhi⟩, congrArg Subtype.val he⟩

private theorem normalizedParents_rescaling_tendstoUniformlyOn {n : ℕ} (hn : 2 ≤ n)
    (ds : ℕ → Domain n) (d : Domain n) (φ : ℕ → DiscAutomorphism)
    (hds : ∀ j, ds j ∈ NormalizedDomain n)
    (hp : ∀ i, Tendsto (fun j ↦ (φ j).invFun ((ds j).puncture i)) atTop (𝓝 (d.puncture i))) :
    TendstoUniformlyOn (fun j ↦ (φ j).toFun) (stableNormalizer hn d).toFun atTop closedDisc := by
  let f := stableNormalizer hn d
  let a (j : ℕ) := (φ j).symm.trans f
  let p := normalizedTriangle.puncture
  have hcl (i : Fin 3) : p i ∈ closedDisc :=
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)
  have href (j : ℕ) (i : Fin 3) : (ds j).puncture (frameIndex hn i) = p i :=
    normalized_puncture_reference hn (hds j) i
  have hfixed (i : Fin 3) : Tendsto (fun j ↦ (a j).toFun (p i)) atTop (𝓝 (p i)) := by
    have hlim : Tendsto (fun j ↦ (φ j).invFun (p i)) atTop (𝓝 (d.puncture (frameIndex hn i))) := by
      simpa only [href] using hp (frameIndex hn i)
    have hwin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (Eventually.of_forall fun j ↦ (φ j).mapsTo_closed_inv (hcl i))
    have hc := f.continuous _ (sphere_subset_closedBall (d.puncture_mem_discBoundary (frameIndex hn i)))
    have he : f.toFun (d.puncture (frameIndex hn i)) = p i :=
      (stableNormalizer_puncture hn d _).trans
        (normalized_puncture_reference hn (stableNormalizedDomain hn d).property i)
    simpa only [a, DiscAutomorphism.trans, DiscAutomorphism.symm, Function.comp_def, he] using!
      hc.tendsto.comp hwin
  have hjet := Floer.V4.discAutomorphism_tendsto_jets_of_three_matches (S := closedDisc)
    (K := closedDisc) a (fun _ ↦ p) (fun j i ↦ (a j).toFun (p i)) p
    (Floer.V4.polygonDomain_puncture_injective normalizedTriangle) (fun _ ↦ tendsto_const_nhds) hfixed
    (fun _ i ↦ hcl i) (fun _ _ ↦ rfl) Subset.rfl
    (Floer.V4.uniqueDiffOn_closedBall_of_pos (0 : ℂ) one_pos)
    (isCompact_closedBall 0 1) Subset.rfl 0
  have huni : TendstoUniformlyOn (fun j ↦ (a j).toFun) id atTop closedDisc := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hjet
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 huni ε hε] with j hj z hz
  have h := hj ((φ j).toFun z) ((φ j).mapsTo_closed hz)
  change dist ((φ j).toFun z) (f.toFun ((φ j).invFun ((φ j).toFun z))) < ε at h
  rw [(φ j).inverse.1 hz, dist_comm] at h
  exact h

private theorem normalizedParents_labels_eq {O : Type} {n : ℕ} (hn : 1 ≤ n)
    (X Y : Fin (n + 2) → O) (ds : ℕ → Domain (n + 1)) (d : Domain (n + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (n + 2))
    (hφ : V4.ComponentLimit X Y ds d φ π) (hds : ∀ j, ds j ∈ NormalizedDomain (n + 1)) : X = Y := by
  have hn' : 2 ≤ n + 1 := by omega
  let f := stableNormalizer hn' d
  let e := stableNormalizedDomain hn' d
  have hd : Tendsto ds atTop (𝓝 e.val) :=
    normalizedParents_tendsto_of_componentLimit_same_arity hn X Y ds d φ π hφ hds
  have hπ := componentLimit_same_arity_cluster_eq_id X Y ds d φ π hφ
  have huv : TendstoUniformlyOn (fun j ↦ (φ j).toFun) f.toFun atTop closedDisc := by
    apply normalizedParents_rescaling_tendstoUniformlyOn hn' ds d φ hds
    intro i
    simpa only [hπ, id_eq] using hφ.2.2.1 i
  have hlabel (i : Fin (n + 2)) : FloerGeometry.sideLabels X i = FloerGeometry.sideLabels Y i := by
    obtain ⟨θ, hlo, hhi⟩ := exists_between (Floer.V5.sideStart_lt d i)
    let z : Circle := Circle.exp θ
    have hz : (z : ℂ) ∈ d.side i := ⟨θ, ⟨hlo, hhi⟩, rfl⟩
    let z' : Circle := ⟨f.toFun z, f.boundary z.property⟩
    have hz' : (z' : ℂ) ∈ e.val.side i := by
      rw [← stableNormalizer_image_side hn' d i]
      exact mem_image_of_mem _ hz
    let w (j : ℕ) : Circle := ⟨(φ j).toFun z, (φ j).boundary z.property⟩
    have hw : Tendsto w atTop (𝓝 z') :=
      tendsto_subtype_rng.2 (huv.tendsto_at (sphere_subset_closedBall z.property))
    apply (eventually_const (f := (atTop : Filter ℕ))).mp
    filter_upwards [eventually_mem_side_of_tendsto hd hw hz', hφ.2.2.2 i _ hz] with j hi hj
    obtain ⟨i', hi', hl⟩ := hj
    rwa [side_index_eq (ds j) hi' hi] at hl
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa only [FloerGeometry.sideLabels, Fin.cases_zero] using hlabel 0
  · simpa only [FloerGeometry.sideLabels, Fin.cases_succ] using hlabel j.succ

/-- A same-arity stable component limit carries exactly the original label list. -/
theorem componentLimit_same_arity_labels_eq {O : Type} {n : ℕ} (hn : 1 ≤ n)
    (X Y : Fin (n + 2) → O) (ds : ℕ → Domain (n + 1)) (d : Domain (n + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (n + 2))
    (hφ : V4.ComponentLimit X Y ds d φ π) : X = Y := by
  have hn' : 2 ≤ n + 1 := by omega
  let es (j : ℕ) := stableNormalizedDomain hn' (ds j)
  let ψ (j : ℕ) := (φ j).trans (stableNormalizer hn' (ds j))
  have hψ : V4.ComponentLimit X Y (fun j ↦ (es j).val) d ψ π := by
    refine ⟨hφ.1, hφ.2.1, ?_, ?_⟩
    · intro i
      simpa only [ψ, es, DiscAutomorphism.trans, Function.comp_apply,
        stableNormalizer_inv_puncture] using hφ.2.2.1 i
    · intro i z hz
      filter_upwards [hφ.2.2.2 i z hz] with j hj
      obtain ⟨l, hl, hlabel⟩ := hj
      refine ⟨l, ?_, hlabel⟩
      change (stableNormalizer hn' (ds j)).toFun ((φ j).toFun z) ∈ (es j).val.side l
      rw [← stableNormalizer_image_side hn' (ds j) l]
      exact mem_image_of_mem _ hl
  exact normalizedParents_labels_eq hn X Y (fun j ↦ (es j).val) d ψ π hψ (fun j ↦ (es j).property)

end JainFirst.NativeInterface.V2
