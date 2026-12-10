module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRetention
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalOccupiedExceptionSources
import all JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows

/-! A nearest represented component excludes an intrusive occupied-lens
limit. The exclusion uses actual old-chart ancestry and the retained
finite lens classification, before any analytic image estimate. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

private theorem native_parent_and_intrusive_lens_not_distant
    {N : ℕ} {c : Fin N → ℕ → ℂ} {r : Fin N → ℕ → ℝ} {Z : Fin N → Finset ℂ}
    {k j : Fin N} {b : ℕ → ℂ} {d : ℕ → ℝ} {p : ℂ}
    (hr : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0) (hd : ∀ n, 0 < d n)
    (hParent : NativeAffineParent c r Z k j)
    (hPoint : Tendsto (fun n ↦ (c k n-b n)/(d n:ℂ)) atTop (𝓝 p))
    (hSmall : Tendsto (fun n ↦ r k n/d n) atTop (𝓝 0)) :
    ¬ Tendsto (fun n ↦ dist (b n) (c j n)/max |d n| |r j n|) atTop atTop := by
  let c' : Fin (N+1) → ℕ → ℂ := Fin.lastCases b c
  let r' : Fin (N+1) → ℕ → ℝ := Fin.lastCases d r
  let Z' : Fin (N+1) → Finset ℂ := Fin.lastCases {p} Z
  have hNZ : ∀ i, ∀ᶠ n in atTop, r' i n ≠ 0 := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [r',Fin.lastCases_last] using
        (Eventually.of_forall fun n ↦ (hd n).ne')
    | cast i => simpa only [r',Fin.lastCases_castSucc] using hr i
  have hLens : NativeAffineParent c' r' Z' k.castSucc (Fin.last N) := by
    refine ⟨p,?_,?_,?_⟩
    · simp only [Z',Fin.lastCases_last,Finset.mem_singleton]
    · simpa only [c',r',Fin.lastCases_castSucc,Fin.lastCases_last] using hPoint
    · simpa only [NativeScaleBelow,r',Fin.lastCases_castSucc,Fin.lastCases_last] using hSmall
  have hOld : NativeAffineParent c' r' Z' k.castSucc j.castSucc := by
    obtain ⟨q,hq,hqPoint,hqSmall⟩ := hParent
    refine ⟨q,?_,?_,?_⟩
    · simpa only [Z',Fin.lastCases_castSucc] using hq
    · simpa only [c',r',Fin.lastCases_castSucc] using hqPoint
    · simpa only [NativeScaleBelow,r',Fin.lastCases_castSucc] using hqSmall
  intro hFar
  apply nativeAffineParents_not_distant hNZ hLens hOld
  simpa only [c',r',Fin.lastCases_last,Fin.lastCases_castSucc] using hFar

private theorem nearest_centre_cannot_share_nonzero_lens_limit
    {b a x : ℕ → ℂ} {d : ℕ → ℝ} {p : ℂ}
    (hd : ∀ n, 0 < d n) (hp : p ≠ 0)
    (hProbe : Tendsto (fun n ↦ (x n-b n)/(d n:ℂ)) atTop (𝓝 p))
    (hCentre : Tendsto (fun n ↦ (a n-b n)/(d n:ℂ)) atTop (𝓝 p))
    (hNearest : ∀ᶠ n in atTop, dist (x n) (b n) ≤ dist (x n) (a n)) : False := by
  have hDiff : Tendsto (fun n ↦ (x n-a n)/(d n:ℂ)) atTop (𝓝 0) := by
    have h := hProbe.sub hCentre
    rw [sub_self] at h
    exact h.congr fun n ↦ by rw [← sub_div]; congr 1; abel
  have hLeft : Tendsto (fun n ↦ dist (x n) (b n)/d n) atTop (𝓝 ‖p‖) :=
    hProbe.norm.congr fun n ↦ by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd n),dist_eq_norm]
  have hRight : Tendsto (fun n ↦ dist (x n) (a n)/d n) atTop (𝓝 0) := by
    have h := hDiff.norm
    rw [norm_zero] at h
    exact h.congr fun n ↦ by
      rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd n),dist_eq_norm]
  have hLE : ‖p‖ ≤ 0 := le_of_tendsto_of_tendsto hLeft hRight
    (hNearest.mono fun n hn ↦ div_le_div_of_nonneg_right hn (hd n).le)
  exact (norm_pos_iff.2 hp).not_ge hLE

/-- Suppose a source probe chooses the nearest member of a represented
family. If every intrusive old chart lies at or below a member of that
family, and no family member is an ancestor of the chosen inner chart,
then the probe's nonzero finite lens limit cannot be an old intrusive
point. All limits and nearest-distance inequalities use the same clock. -/
theorem nearest_original_probe_excludes_intrusive_lens_point
    {N : ℕ} {c : Fin N → ℕ → ℂ} {r : Fin N → ℕ → ℝ} {Z : Fin N → Finset ℂ}
    (hr : ∀ i, ∀ᶠ n in atTop, r i n ≠ 0)
    (C : Set (Fin N)) (inner k : Fin N) {x : ℕ → ℂ} {d : ℕ → ℝ}
    (hd : ∀ n, 0 < d n)
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (points : Fin N → Option ℂ)
    (hRoles : ∀ j ∈ C, IntermediateLensOldChart (c inner) (c j) d (r j) (Z j) (points j))
    (hNoAncestor : ∀ j ∈ C, ¬ NativeAffineParent c r Z inner j)
    (hCovered : ∃ j ∈ C, k = j ∨ NativeAffineParent c r Z k j)
    {p : ℂ} (hp : p ≠ 0)
    (hProbe : Tendsto (fun n ↦ (x n-c inner n)/(d n:ℂ)) atTop (𝓝 p))
    (hOldPoint : Tendsto (fun n ↦ (c k n-c inner n)/(d n:ℂ)) atTop (𝓝 p))
    (hOldSmall : Tendsto (fun n ↦ r k n/d n) atTop (𝓝 0))
    (hNearest : ∀ j ∈ C, ∀ᶠ n in atTop, dist (x n) (c inner n) ≤ dist (x n) (c j n)) :
    False := by
  obtain ⟨j,hj,hEq | hParent⟩ := hCovered
  · subst k
    exact nearest_centre_cannot_share_nonzero_lens_limit hd hp hProbe hOldPoint (hNearest j hj)
  · have hRole := hRoles j hj
    generalize hIndex : points j = point at hRole
    rcases hRole with ⟨q,hPoint,hScale⟩ | hFar | ⟨q,hq,hPoint,hScale⟩
    · obtain ⟨z,_,hKP,_⟩ := hParent
      have hAt := original_relative_centre_via_smaller_chart (hr j)
        (Eventually.of_forall fun n ↦ (hd n).ne') hKP hScale hPoint
      have hqp : q = p := tendsto_nhds_unique hAt hOldPoint
      exact nearest_centre_cannot_share_nonzero_lens_limit hd hp hProbe
        (by simpa only [hqp] using hPoint) (hNearest j hj)
    · exact native_parent_and_intrusive_lens_not_distant hr hd hParent hOldPoint hOldSmall hFar
    · have hBelow : NativeScaleBelow r inner j := by
        have h := hInner.mul hScale
        rw [zero_mul] at h
        refine h.congr' ?_
        filter_upwards [hr j] with n hn
        change (r inner n/d n)*(d n/r j n) = r inner n/r j n
        field_simp [(hd n).ne',hn]
      exact hNoAncestor j hj ⟨q,hq,hPoint,hBelow⟩

section ActualRoot

variable {E H M ρ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  {P : PhysicalAffinePacking u δ N} {roots : ρ → NativeBubbleRootDatum form}

private theorem parent_path_native_relation
    (F : MatchedNativeBubbleForest P roots) {i j : Fin N}
    (hPath : Relation.ReflTransGen (Function.swap F.IsParent) i j) :
    i = j ∨ NativeAffineParent P.center P.scale P.attachment i j := by
  induction hPath with
  | refl => exact Or.inl rfl
  | @tail j k _ hStep ih =>
    obtain ⟨z,hParent⟩ := hStep
    have hSite := F.parent_site hParent
    rcases ih with rfl | ⟨q,_hq,hAt,hSmall⟩
    · exact Or.inr ⟨z,hSite.1,hSite.2.2.2.1,hSite.2.2.2.2⟩
    · exact Or.inr ⟨z,hSite.1,
        original_relative_centre_via_smaller_chart (P.scale_nonzero j)
          (P.scale_nonzero k) hAt hSite.2.2.2.2 hSite.2.2.2.1,
        nativeScaleBelow_trans P.scale_nonzero hSmall hSite.2.2.2.2⟩

/-- On the exact ordered-band clock, a probe nearest to an actual root
cannot have a nonzero occupied-lens limit at a retained exception.
The actual forest supplies the covering ancestors and their absence
above the chosen root; these are not additional analytic premises. -/
theorem OriginalMovingRootOrderedBands.nearest_root_probe_avoids_occupied_exceptions
    (F : MatchedNativeBubbleForest P roots) (hNearest : NativeForestNearestRows F)
    (inner : Fin N) (hRoot : F.parent inner = none)
    {ε outer : ℕ → ℝ} (B : OriginalMovingRootOrderedBands P inner ε outer)
    (hFirst : ∀ᶠ n in atTop, ε n = |P.scale inner n|)
    (points : InteriorNeckMiddleIndex B.m → Fin N → Option ℂ)
    (hSources : ∀ i j, IntermediateLensOldChart (P.center inner ∘ B.select)
      (P.center j ∘ B.select) (B.width i.1) (P.scale j ∘ B.select)
      (P.attachment j) (points i j))
    (hF : ∀ i z, z ∈ B.F i ↔ z = 0 ∨ ∃ j, points i j = some z)
    (i : InteriorNeckMiddleIndex B.m) {x : ℕ → ℂ} {z : ℂ} (hz : z ≠ 0)
    (hProbe : Tendsto
      (fun n ↦ (x n-P.center inner (B.select n))/(B.width i.1 n : ℂ))
      atTop (𝓝 z))
    (hClosest : ∀ j : Fin N, F.parent j = none → ∀ᶠ n in atTop,
      dist (x n) (P.center inner (B.select n)) ≤
        dist (x n) (P.center j (B.select n))) :
    z ∉ B.F i := by
  intro hMem
  rcases (hF i z).1 hMem with hZero | ⟨k,hk⟩
  · exact hz hZero
  have hNZ : ∀ j, ∀ᶠ n in atTop, P.scale j (B.select n) ≠ 0 :=
    fun j ↦ B.strict.tendsto_atTop.eventually (P.scale_nonzero j)
  have hInner : Tendsto
      (fun n ↦ P.scale inner (B.select n)/B.width i.1 n) atTop (𝓝 0) := by
    apply P.original_moving_root_signed_width_rate inner (τ := B.select)
      (floor := B.width 0) (B.width_pos i.1)
    · rw [B.first]
      exact B.strict.tendsto_atTop.eventually hFirst
    · exact B.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
  have hNoAncestor (j : Fin N) (_hj : F.parent j = none) :
      ¬ NativeAffineParent (fun j ↦ P.center j ∘ B.select)
        (fun j ↦ P.scale j ∘ B.select) P.attachment inner j := by
    intro h
    exact hNearest.no_ancestor inner hRoot
      ⟨j,nativeAffineParent_of_strict_refine P.scale_nonzero (P.pair inner j) B.strict h⟩
  obtain ⟨j,hj,_hLabel,hPath⟩ := F.reaches_original_root k
  have hCovered : ∃ j ∈ {j | F.parent j = none},
      k = j ∨ NativeAffineParent (fun j ↦ P.center j ∘ B.select)
        (fun j ↦ P.scale j ∘ B.select) P.attachment k j := by
    refine ⟨j,hj,?_⟩
    rcases parent_path_native_relation F hPath with hEq | ⟨q,hq,hAt,hSmall⟩
    · exact Or.inl hEq
    · exact Or.inr ⟨q,hq,hAt.comp B.strict.tendsto_atTop,
        hSmall.comp B.strict.tendsto_atTop⟩
  have hRole := hSources i k
  rw [hk] at hRole
  cases hRole with
  | intrusive q hPoint hSmall =>
    exact nearest_original_probe_excludes_intrusive_lens_point
      hNZ {j | F.parent j = none} inner k (B.width_pos i.1) hInner
      (points i) (fun j _ ↦ hSources i j) hNoAncestor hCovered hz
      hProbe hPoint hSmall hClosest

end ActualRoot

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nearest_original_probe_excludes_intrusive_lens_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nearest_original_probe_excludes_intrusive_lens_point

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.nearest_root_probe_avoids_occupied_exceptions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.nearest_root_probe_avoids_occupied_exceptions
