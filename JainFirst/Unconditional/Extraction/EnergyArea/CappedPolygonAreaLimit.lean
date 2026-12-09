module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonPatch
import JainFirst.NativeInterface.V2.PolygonCompactEndCore
import all JainFirst.Native.CompactnessEnergy
import all JainFirst.StripRelativeClassSmooth

/-! Splitting the original polygon integral into a compact core and its finitely many ends. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2
open NativeInterface.PolygonEndLocalization
  (signedEndLength continuous_signedEndLength mem_endHalfStrip_iff_signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Area" => NativeCompactness.areaDensity form
private def endTailImage (i : Fin (n + 1)) (A : ℝ) : Set ℂ :=
  (D.endChart i).toFun '' openEndTail i A

private theorem endTailImage_eq {A : ℝ} (hA : 0 ≤ A) (i : Fin (n + 1)) :
    endTailImage D i A = openDisc ∩ sourceDeepCollar D coord A i := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' := openEndTail_subset_interior i hA hq
    exact ⟨(D.endChart i).mapsTo_interior q hq',
      sourceDeepCollar_chart D coord i (interior_subset hq') hq.2⟩
  · rintro ⟨hz, hdeep⟩
    let q := (coord i).toFun z
    have hq := sourceDeepCollar_mem_chart D coord hA hdeep
    have he := (coord i).chart_toFun z hdeep.1 hq
    have hEdge (h : q.2 = 0 ∨ q.2 = 1) : False := by
      have hb := (D.endChart i).boundary q hq h
      rw [he] at hb
      exact (mem_ball.1 hz).ne (mem_sphere.1 hb)
    have hq₀ : 0 < q.2 := lt_of_le_of_ne hq.2.1 (fun h ↦ hEdge (Or.inl h.symm))
    have hq₁ : q.2 < 1 := lt_of_le_of_ne hq.2.2 (fun h ↦ hEdge (Or.inr h))
    exact ⟨q, ⟨⟨hq₀, hq₁⟩, hdeep.2⟩, he⟩

include coord in
private theorem isOpen_endTailImage {A : ℝ} (hA : 0 ≤ A) (i : Fin (n + 1)) :
    IsOpen (endTailImage D i A) := by
  rw [endTailImage_eq D coord hA]
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  have hc : ContinuousAt (fun w ↦ signedEndLength i ((coord i).toFun w)) z :=
    (continuous_signedEndLength i).continuousAt.comp
      ((coord i).smooth z hz.2.1).continuousAt
  have hr : ∀ᶠ w in 𝓝 z, A < signedEndLength i ((coord i).toFun w) :=
    hc.tendsto.eventually (lt_mem_nhds hz.2.2)
  filter_upwards [isOpen_ball.mem_nhds hz.1, hr] with w hw hd
  exact ⟨hw, DiscBoundaryExpansion.openDisc_subset_surface d hw, hd⟩

include coord in
private theorem endTailImage_disjoint {A : ℝ} (hA : 0 ≤ A) :
    Pairwise (Disjoint on (fun i ↦ endTailImage D i A)) := by
  intro i j hij
  change Disjoint (endTailImage D i A) (endTailImage D j A)
  rw [endTailImage_eq D coord hA i, endTailImage_eq D coord hA j]
  exact (sourceDeepCollar_disjoint D coord hA hij).mono inter_subset_right inter_subset_right

include coord in
/-- Every smooth physical map with integrable tails has integrable area on the whole open disc. -/
theorem integrableOn_areaDensity_of_endTails {A : ℝ} (hA : 0 ≤ A) {u : ℂ → M}
    (hu : ContMDiffOn Iℂ I ∞ u d.surface)
    (hLocal : ∀ i, IntegrableOn
      (planeAreaDensity form.val (u ∘ (D.endChart i).toFun)) (openEndTail i A)) :
    IntegrableOn (Area u) openDisc := by
  obtain ⟨K, hK, hKs, hCover⟩ := exists_compact_core_of_stripEnds d D.endChart A hA
  have hI (i : Fin (n + 1)) : IntegrableOn (Area u) (endTailImage D i A) :=
    (integrableOn_areaDensity_end_iff form (D.endChart i) hu (openEndTail_isOpen i A)
      (openEndTail_subset_interior i hA)).2 (hLocal i)
  have hU : IntegrableOn (Area u) (⋃ i, endTailImage D i A) := by
    simpa using (integrableOn_finset_iUnion.2 (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) ↦
      hI i))
  apply ((integrableOn_areaDensity_compactCore form hu hK hKs).union hU).mono_set
  intro z hz
  by_cases hk : z ∈ K
  · exact Or.inl ⟨hk, hz⟩
  · obtain ⟨i, q, hq, hlen, rfl⟩ :=
      hCover z (DiscBoundaryExpansion.openDisc_subset_surface d hz) hk
    have hdepth : A < signedEndLength i q := by
      by_cases hi : i = 0
      · simp [signedEndLength, hi] at hlen ⊢
        linarith
      · simpa [signedEndLength, hi] using hlen
    apply Or.inr
    apply mem_iUnion_of_mem i
    rw [endTailImage_eq D coord hA]
    exact ⟨hz, sourceDeepCollar_chart D coord i hq hdepth⟩

/-- Area density in Euclidean strip coordinates is local on an open set. -/
theorem planeAreaDensity_congr_on_open {u v : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (huv : EqOn u v U) :
    EqOn (planeAreaDensity form.val u) (planeAreaDensity form.val v) U := by
  intro q hq
  have he := huv.eventuallyEq_of_mem (hU.mem_nhds hq)
  let D (f : ℝ × ℝ → M) (v : ℝ × ℝ) : E := mfderiv 𝓘(ℝ, ℝ × ℝ) I f q v
  have hd (w : ℝ × ℝ) : D u w = D v w :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)) w
  have hp : (u q, D u (1, 0), D u (0, 1)) = (v q, D v (1, 0), D v (0, 1)) :=
    Prod.ext (huv hq) (Prod.ext (hd (1, 0)) (hd (0, 1)))
  exact congrArg (fun p : M × E × E ↦ form.val p.1 ![p.2.1, p.2.2]) hp

/-- Changes confined to the actual tails change the polygon's area by exactly the
finite sum of the signed differences of the two tail integrals. -/
theorem integral_areaDensity_sub_eq_endTails {A : ℝ} (hA : 0 ≤ A) {u v : ℂ → M}
    (hu : ContMDiffOn Iℂ I ∞ u d.surface) (hv : ContMDiffOn Iℂ I ∞ v d.surface)
    (hLocalU : ∀ i, IntegrableOn
      (planeAreaDensity form.val (u ∘ (D.endChart i).toFun)) (openEndTail i A))
    (hLocalV : ∀ i, IntegrableOn
      (planeAreaDensity form.val (v ∘ (D.endChart i).toFun)) (openEndTail i A))
    (hSame : ∀ z ∈ openDisc, (∀ i, signedEndLength i ((coord i).toFun z) ≤ A) →
      v =ᶠ[𝓝 z] u) :
    (∫ z in openDisc, Area v z) - (∫ z in openDisc, Area u z) =
      ∑ i, ((∫ q in openEndTail i A, planeAreaDensity form.val (v ∘ (D.endChart i).toFun) q) -
        (∫ q in openEndTail i A, planeAreaDensity form.val (u ∘ (D.endChart i).toFun) q)) := by
  have hIU := integrableOn_areaDensity_of_endTails D coord hA hu hLocalU
  have hIV := integrableOn_areaDensity_of_endTails D coord hA hv hLocalV
  let B : Set ℂ := ⋃ i, endTailImage D i A
  have hsub (i : Fin (n + 1)) : endTailImage D i A ⊆ openDisc := by
    rw [endTailImage_eq D coord hA]
    exact inter_subset_left
  have hB : B ⊆ openDisc := iUnion_subset hsub
  have hZero : ∀ z ∈ openDisc \ B, Area v z - Area u z = 0 := by
    intro z hz
    have he := hSame z hz.1 fun i ↦ le_of_not_gt fun hdepth ↦ hz.2
      (mem_iUnion_of_mem i (by
        rw [endTailImage_eq D coord hA]
        exact ⟨hz.1, DiscBoundaryExpansion.openDisc_subset_surface d hz.1, hdepth⟩))
    let D (f : ℂ → M) (w : ℂ) : E := mfderiv Iℂ I f z w
    have hd (w : ℂ) : D v w = D u w :=
      DFunLike.congr_fun (he.mfderiv_eq (I := Iℂ) (I' := I)) w
    have hp : (v z, D v 1, D v Complex.I) = (u z, D u 1, D u Complex.I) :=
      Prod.ext he.self_of_nhds (Prod.ext (hd 1) (hd Complex.I))
    exact sub_eq_zero.mpr
      (congrArg (fun p : M × E × E ↦ form.eval₂ p.1 p.2.1 p.2.2) hp)
  rw [← integral_sub hIV hIU,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet hB hZero]
  change (∫ z in ⋃ i, endTailImage D i A, (Area v - Area u) z) = _
  rw [integral_iUnion_fintype (fun i ↦ (isOpen_endTailImage D coord hA i).measurableSet)
      (endTailImage_disjoint D coord hA)
      (fun i ↦ (hIV.mono_set (hsub i)).sub (hIU.mono_set (hsub i)))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (∫ z in endTailImage D i A, Area v z - Area u z) = _
  rw [integral_sub (hIV.mono_set (hsub i)) (hIU.mono_set (hsub i)), endTailImage,
    integral_areaDensity_end form (D.endChart i) hu (openEndTail_isOpen i A)
      (openEndTail_subset_interior i hA),
    integral_areaDensity_end form (D.endChart i) hv (openEndTail_isOpen i A)
      (openEndTail_subset_interior i hA)]

end JainFirst.Unconditional.Extraction.EnergyArea
