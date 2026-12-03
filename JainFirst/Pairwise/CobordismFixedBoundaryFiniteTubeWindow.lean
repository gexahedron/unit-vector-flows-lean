module

public import JainFirst.Floer.Strip
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.StripDomain

/-!
# One physical support window on a small actual strip tube

An entire closed target-time support may be excluded uniformly on both tails
for every small displacement, not just for the centre strip. Compactness of
the two literal chord faces and openness of the allowed tube are enough.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => (ChordInterval × ChordInterval)
private theorem exists_fixedBoundary_finiteTubeWindow_end
    {E M : Type} [NormedAddCommGroup E] [TopologicalSpace M]
    (tube : Square × E → M) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hTube : ContinuousOn tube (univ ×ˢ ball (0 : E) r₀))
    (out : Bool) {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ t : ChordInterval, (t.val, tube (((if out then chordStart else chordFinish), t), (0 : E))) ∉ K) :
    ∃ r > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      (if out then s ≤ -R else R ≤ s) → ∀ v ∈ ball (0 : E) r,
        (t, tube ((stripParameter s, chordParameter t), v)) ∉ K := by
  let Thick := ChordInterval × (ChordInterval × E)
  let e : ChordInterval := if out then chordStart else chordFinish
  let c (p : Thick) : Square × E := ((p.1, p.2.1), p.2.2)
  let f (p : Thick) : ℝ × M := (p.2.1.val, tube (c p))
  let D : Set Thick := univ ×ˢ ((univ : Set ChordInterval) ×ˢ ball (0 : E) r₀)
  let U := D ∩ f ⁻¹' Kᶜ
  have hc : Continuous c := (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
  have hD : IsOpen D := isOpen_univ.prod (isOpen_univ.prod isOpen_ball)
  have hf : ContinuousOn f D :=
    (continuous_subtype_val.comp continuous_snd.fst).continuousOn.prodMk
      (hTube.comp hc.continuousOn (fun _ hp ↦ ⟨mem_univ _, hp.2.2⟩))
  have hU : IsOpen U := hf.isOpen_inter_preimage hD hK.isOpen_compl
  have hFace : ({e} : Set ChordInterval) ×ˢ ((univ : Set ChordInterval) ×ˢ ({0} : Set E)) ⊆ U := by
    rintro ⟨s,t,v⟩ ⟨hs,ht,hv⟩
    obtain rfl := mem_singleton_iff.mp hs
    obtain rfl := mem_singleton_iff.mp hv
    exact ⟨⟨mem_univ _, mem_univ _, mem_ball_self hr₀⟩, hEnd t⟩
  obtain ⟨V, W, hV, hW, he, hWface, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_univ.prod isCompact_singleton) hU hFace
  obtain ⟨T, B, _, hB, hT, hB₀, hTB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hWface
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (hB₀ (mem_singleton (0 : E))))
  have heV : V ∈ 𝓝 e := hV.mem_nhds (he (mem_singleton e))
  have hPhysical (s t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : stripParameter s ∈ V)
      (v : E) (hv : v ∈ ball (0 : E) r) :
      (t, tube ((stripParameter s, chordParameter t), v)) ∉ K := by
    have hu := hVW (show (stripParameter s, chordParameter t, v) ∈ V ×ˢ W from
      ⟨hs, hTB ⟨hT (mem_univ (chordParameter t)), hball hv⟩⟩)
    have hAvoid := hu.2
    change ((chordParameter t).val, tube ((stripParameter s, chordParameter t), v)) ∉ K at hAvoid
    rwa [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)] at hAvoid
  refine ⟨r, hr, ?_⟩
  cases out
  · obtain ⟨R, hR⟩ := eventually_atTop.1 (stripParameter_tendsto_atTop.eventually heV)
    exact ⟨max 0 R, le_max_left _ _, fun s t ht hs ↦
      hPhysical s t ht (hR s ((le_max_right 0 R).trans hs))⟩
  · obtain ⟨R, hR⟩ := eventually_atBot.1 (stripParameter_tendsto_atBot.eventually heV)
    refine ⟨max 0 (-R), le_max_left _ _, fun s t ht hs ↦ hPhysical s t ht (hR s (hs.trans ?_))⟩
    simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-R))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- A common physical support window, uniform over both complete end faces
and a whole small ball of displacements. The radius can be made smaller
than any specified positive tube margin. -/
theorem exists_cobordismFixedBoundary_finiteTubeWindow_of_endFaces
    (u : Strip A input output) (tube : Square × E → M) {r₀ margin : ℝ}
    (hr₀ : 0 < r₀) (hMargin : 0 < margin)
    (hTube : ContinuousOn tube (univ ×ˢ ball (0 : E) r₀))
    (hCentre : ∀ q, tube (q, (0 : E)) = u.map q)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K) :
    ∃ r > (0 : ℝ), r ≤ r₀ ∧ r ≤ margin ∧ ∃ R > (0 : ℝ),
      ∀ z ∈ closedStrip, R ≤ |z.1| → ∀ v ∈ ball (0 : E) r,
        (z.2, tube ((stripParameter z.1, chordParameter z.2), v)) ∉ K := by
  obtain ⟨rNeg, hrNeg, RNeg, hRNeg, hNeg⟩ :=
    exists_fixedBoundary_finiteTubeWindow_end tube hr₀ hTube true hK (fun t ↦ by
      simpa only [ite_true, hCentre, u.atOutput] using hEnd true t)
  obtain ⟨rPos, hrPos, RPos, hRPos, hPos⟩ :=
    exists_fixedBoundary_finiteTubeWindow_end tube hr₀ hTube false hK (fun t ↦ by
      simpa only [Bool.false_eq_true, ite_false, hCentre, u.atInput] using hEnd false t)
  let r := min (min r₀ margin) (min rNeg rPos)
  let R := max RNeg RPos + 1
  refine ⟨r, lt_min (lt_min hr₀ hMargin) (lt_min hrNeg hrPos),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    R, by dsimp [R]; linarith [le_max_left RNeg RPos], fun z hz hs v hv ↦ ?_⟩
  rcases le_total z.1 0 with hz₀ | hz₁
  · apply hNeg z.1 z.2 hz _ v (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hv)
    rw [abs_of_nonpos hz₀] at hs
    simp only [ite_true]
    dsimp [R] at hs
    linarith [le_max_left RNeg RPos]
  · apply hPos z.1 z.2 hz _ v (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hv)
    rw [abs_of_nonneg hz₁] at hs
    simp only [Bool.false_eq_true, ite_false]
    dsimp [R] at hs
    linarith [le_max_right RNeg RPos]

end JainFirst.Pairwise
