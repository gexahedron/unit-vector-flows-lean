module
public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Floer.StripCore
public import JainFirst.Floer.CompactStripShift
import JainFirst.StripLevelsMatching

/-! Compact finite physical observations for coarse placement of both
original profile centres before the local phase-equation uniqueness
step. In particular no topology on the varying weighted domain is
needed for a finite collection of such physical observations. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Floer
open JainFirst.Native.BlockG2 (lengthShift_start lengthShift_finish)

set_option autoImplicit false
set_option maxHeartbeats 3500000

local notation "Square" => ChordInterval × ChordInterval
local notation "Probe" => ℝ × ChordInterval

/-- On a compact range of forbidden shifts, a single positive distance
and finitely many observations at genuine finite strip coordinates
detect every forbidden shift. This strengthens full compactified
sup-distance separation in the way needed for a glued pair: one
cannot compare the entire compactified glued map to either full
component, but all the finitely many component observations are
eventually inside the corresponding physical plateau. -/
theorem exists_finite_strip_shift_observations {M : Type} [MetricSpace M]
    (u v : C(Square,M)) {K : Set ℝ} (hK : IsCompact K)
    (hDifferent : ∀ a ∈ K, compactStripShift a v ≠ u) :
    ∃ d > (0 : ℝ), ∃ F : Finset Probe, ∀ a ∈ K, ∃ q ∈ F,
      d < dist (v (stripParameter (q.1+a),q.2)) (u (stripParameter q.1,q.2)) := by
  classical
  by_cases h : K.Nonempty
  swap
  · exact ⟨1,one_pos,∅,fun a ha ↦ (h ⟨a,ha⟩).elim⟩
  have hw (a : K) : ∃ q : Probe, u (stripParameter q.1,q.2) ≠
      v (stripParameter (q.1+a.val),q.2) := by
    by_contra! hEq
    apply hDifferent a.val a.property
    apply compactStripMap_ext
    intro s t
    rw [compactStripShift_finite]
    exact (hEq (s,t)).symm
  choose q hq using hw
  let f (z : Probe) (a : ℝ) :=
    dist (v (stripParameter (z.1+a),z.2)) (u (stripParameter z.1,z.2))
  have hf (z : Probe) : Continuous (f z) :=
    (v.continuous.comp ((continuous_stripParameter.comp (continuous_const.add continuous_id)).prodMk
      continuous_const)).dist continuous_const
  let d (a : K) := f (q a) a.val/2
  have hD (a : K) : 0 < d a := half_pos (dist_pos.mpr (hq a).symm)
  let N (a : K) : Set ℝ := {b | d a < f (q a) b}
  have hN (a : K) : IsOpen (N a) := isOpen_lt continuous_const (hf (q a))
  have hCover : K ⊆ ⋃ a : K, N a := by
    intro a ha
    refine mem_iUnion.2 ⟨⟨a,ha⟩,?_⟩
    change d ⟨a,ha⟩ < f (q ⟨a,ha⟩) a
    have := hD ⟨a,ha⟩
    dsimp [d] at this ⊢
    linarith
  obtain ⟨S,hS⟩ := hK.elim_finite_subcover N hN hCover
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,hk,_⟩ := mem_iUnion₂.1 (hS ha)
  let hS₀ : S.Nonempty := ⟨k,hk⟩
  let D := S.inf' hS₀ d
  have hD' : 0 < D := (Finset.lt_inf'_iff hS₀).2 fun a _ ↦ hD a
  refine ⟨D,hD',S.image q,fun a ha ↦ ?_⟩
  obtain ⟨k,hk,hka⟩ := mem_iUnion₂.1 (hS ha)
  exact ⟨q k,Finset.mem_image_of_mem q hk,(Finset.inf'_le d hk).trans_lt hka⟩

/-- The measured nonstationary sample pair can only occur in one of
the two actual component cores. If both translated centres are far
away, the samples lie either near the same outer chord or near the
middle chord. In the middle case this uses the actual chart band and
both adjacent component tails, even if the two samples straddle a
seam. All closeness assumptions are exactly the pointwise producers
of ForwardExterior/ForwardMiddle and the original profile tail limits. -/
theorem cylindrical_forward_oscillation_near_one_centre
    {M : Type} [MetricSpace M] (γ u v : ℝ → M) (out mid inn : M)
    {ℓ R W ε : ℝ} (hℓ : 1 ≤ ℓ) (hR : 0 ≤ R) (_hW : 0 ≤ W)
    (hLeft : ∀ s ≤ -1, dist (γ s) (u (s+ℓ)) < ε)
    (hRight : ∀ s ≥ 1, dist (γ s) (v (s-ℓ)) < ε)
    (hMid : ∀ s, |s| ≤ 1 → dist (γ s) mid < ε)
    (huOut : ∀ s ≤ -R, dist (u s) out < ε)
    (huMid : ∀ s ≥ R, dist (u s) mid < ε)
    (hvMid : ∀ s ≤ -R, dist (v s) mid < ε)
    (hvIn : ∀ s ≥ R, dist (v s) inn < ε)
    {k s t : ℝ} (hs : |s| ≤ W) (ht : |t| ≤ W)
    (hOsc : 4*ε ≤ dist (γ (k+s)) (γ (k+t))) :
    |k+ℓ| ≤ R+W ∨ |k-ℓ| ≤ R+W := by
  by_contra! hFar
  have hε : 0 < ε := (dist_nonneg : 0 ≤ dist (γ 0) mid).trans_lt (hMid 0 (by simp))
  have hs' := abs_le.mp hs
  have ht' := abs_le.mp ht
  have hContr (c : M) (h : ∀ x, |x| ≤ W → dist (γ (k+x)) c < 2*ε) : False := by
    have h₀ := h s hs
    have h₁ := h t ht
    have h2 := dist_triangle (γ (k+s)) c (γ (k+t))
    rw [dist_comm c (γ (k+t))] at h2
    linarith only [hOsc,h₀,h₁,h2]
  by_cases hL : k+ℓ < -(R+W)
  · apply hContr out
    intro x hx
    have hX := (abs_le.mp hx).2
    have hShift : k+x+ℓ ≤ -R := by linarith
    have hPos : k+x ≤ -1 := by linarith
    linarith only [dist_triangle (γ (k+x)) (u (k+x+ℓ)) out,hLeft (k+x) hPos,huOut (k+x+ℓ) hShift]
  by_cases hH : R+W < k-ℓ
  · apply hContr inn
    intro x hx
    have hX := (abs_le.mp hx).1
    have hShift : R ≤ k+x-ℓ := by linarith
    have hPos : 1 ≤ k+x := by linarith
    linarith only [dist_triangle (γ (k+x)) (v (k+x-ℓ)) inn,hRight (k+x) hPos,hvIn (k+x-ℓ) hShift]
  have hLower : R+W < k+ℓ := by
    by_contra! h
    exact (not_le_of_gt hFar.1) (abs_le.mpr ⟨le_of_not_gt hL,h⟩)
  have hUpper : k-ℓ < -(R+W) := by
    by_contra! h
    exact (not_le_of_gt hFar.2) (abs_le.mpr ⟨h,le_of_not_gt hH⟩)
  apply hContr mid
  intro x hx
  have hX := abs_le.mp hx
  by_cases hL' : k+x ≤ -1
  · have hShift : R ≤ k+x+ℓ := by linarith [hX.1]
    linarith only [dist_triangle (γ (k+x)) (u (k+x+ℓ)) mid,hLeft (k+x) hL',huMid (k+x+ℓ) hShift]
  by_cases hR' : 1 ≤ k+x
  · have hShift : k+x-ℓ ≤ -R := by linarith [hX.2]
    linarith only [dist_triangle (γ (k+x)) (v (k+x-ℓ)) mid,hRight (k+x) hR',hvMid (k+x-ℓ) hShift]
  · have hSmall := hMid (k+x) (abs_le.mpr ⟨le_of_not_ge hL',le_of_not_ge hR'⟩)
    linarith only [hSmall,hε]

section Actual

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- If the overall input and output are distinct complete chords, the
two original levels cannot be each other's translate. Preserve the
parametrized chord identities, not merely a chosen endpoint evaluation. -/
theorem cylindrical_forward_levels_crossShift_ne
    (u : Strip A middle output) (v : Strip A input middle) (hDistinct : input ≠ output)
    (a : ℝ) : compactStripShift a v.map ≠ u.map := by
  intro hEq
  have hOut : middle = output := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    have h := congrArg (fun f : C(Square,M) ↦ f (chordStart,t)) hEq
    rw [compactStripShift_apply,lengthShift_start,v.atOutput,u.atOutput] at h
    exact h
  have hIn : input = middle := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    have h := congrArg (fun f : C(Square,M) ↦ f (chordFinish,t)) hEq
    rw [compactStripShift_apply,lengthShift_finish,v.atInput,u.atInput] at h
    exact h
  exact hDistinct (hIn.trans hOut)

/-- The original profile's actual free action supplies uniform
finite-window detection of any bounded shift outside its small local
phase uniqueness interval. -/
theorem cylindrical_forward_sameProfile_forbiddenShift_probes
    {i o : HamiltonianChord A L₀ L₁} (u : Strip A i o) (hu : u.Nonstationary)
    {R η : ℝ} (hη : 0 < η) :
    ∃ d > (0 : ℝ), ∃ F : Finset Probe,
      ∀ a ∈ Icc (-R) R, η ≤ |a| → ∃ q ∈ F, d <
        dist (u.map (stripParameter (q.1+a),q.2)) (u.map (stripParameter q.1,q.2)) := by
  let K := Icc (-R) R ∩ {a : ℝ | η ≤ |a|}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  obtain ⟨d,hd,F,hF⟩ := exists_finite_strip_shift_observations u.map u.map hK (fun a ha h ↦ by
    have hA := (u.compactStripShift_eq_self_iff hu a).1 h
    have hh : η ≤ |a| := ha.2
    rw [hA,abs_zero] at hh
    exact hη.not_ge hh)
  exact ⟨d,hd,F,fun a ha h ↦ hF a ⟨ha,h⟩⟩

/-- The actual full exterior chord limits supply a single common
physical cutoff for the four original profile tails. -/
private theorem cylindrical_forward_profile_four_tails
    (u : Strip A middle output) (v : Strip A input middle) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ≥ (0 : ℝ),
      (∀ s ≤ -R, ∀ t : ChordInterval, dist (u.map (stripParameter s,t)) (output.val t) < ε) ∧
      (∀ s ≥ R, ∀ t : ChordInterval, dist (u.map (stripParameter s,t)) (middle.val t) < ε) ∧
      (∀ s ≤ -R, ∀ t : ChordInterval, dist (v.map (stripParameter s,t)) (middle.val t) < ε) ∧
      (∀ s ≥ R, ∀ t : ChordInterval, dist (v.map (stripParameter s,t)) (input.val t) < ε) := by
  obtain ⟨a₀,h₀⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atOutput ε hε)
  obtain ⟨a₁,h₁⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput ε hε)
  obtain ⟨a₂,h₂⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput ε hε)
  obtain ⟨a₃,h₃⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atInput ε hε)
  let R := max 0 (max (max (-a₀) a₁) (max (-a₂) a₃))
  have hR : 0 ≤ R := le_max_left _ _
  have hAll : -a₀ ≤ R ∧ a₁ ≤ R ∧ -a₂ ≤ R ∧ a₃ ≤ R := by
    dsimp [R]
    grind
  refine ⟨R,hR,?_,?_,?_,?_⟩
  · intro s hs t
    exact (ContinuousMap.dist_apply_le_dist (f := u.slice s) (g := output.val) t).trans_lt
      (h₀ s (by linarith [hAll.1]))
  · intro s hs t
    exact (ContinuousMap.dist_apply_le_dist (f := u.slice s) (g := middle.val) t).trans_lt
      (h₁ s (hAll.2.1.trans hs))
  · intro s hs t
    exact (ContinuousMap.dist_apply_le_dist (f := v.slice s) (g := middle.val) t).trans_lt
      (h₂ s (by linarith [hAll.2.2.1]))
  · intro s hs t
    exact (ContinuousMap.dist_apply_le_dist (f := v.slice s) (g := input.val) t).trans_lt
      (h₃ s (hAll.2.2.2.trans hs))

/-- Uniform coarse centre placement for two actual physical forward
families. It uses only the actual g-map comparisons, so no regularity or
even continuity in the neck-length parameter is presupposed. When two
long corrected maps agree after a translation, each original core of
the source must lie within a fixed physical distance of one of the
two target cores. The next finite-window step rules out swapping cores
and shrinks the two admissible displacements to the phase window. -/
theorem cylindrical_forward_translate_bounded_candidates
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary) (w : ℝ → Strip A input output)
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ),t)) < ε))
    (hMiddle : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop, ∀ s, |s| ≤ 1 → ∀ t : ChordInterval,
      dist ((w ℓ).map (stripParameter s,t)) (middle.val t) < ε) :
    ∃ M₀ ≥ (0 : ℝ), ∃ L : ℝ, ∀ ℓ ≥ L, ∀ R ≥ L, ∀ a : ℝ,
      (∀ s t, (w ℓ).map (stripParameter s,t) = (w R).map (stripParameter (s+a),t)) →
      (|a-ℓ+R| ≤ M₀ ∨ |a-ℓ-R| ≤ M₀) ∧ (|a+ℓ+R| ≤ M₀ ∨ |a+ℓ-R| ≤ M₀) := by
  obtain ⟨s₁,s₂,t,uNe⟩ := hu
  obtain ⟨s₃,s₄,t',vNe⟩ := hv
  let dL := dist (u.map (stripParameter s₁,t)) (u.map (stripParameter s₂,t))
  let dR := dist (v.map (stripParameter s₃,t')) (v.map (stripParameter s₄,t'))
  let ε := min dL dR/8
  have hdL : 0 < dL := dist_pos.mpr uNe
  have hdR : 0 < dR := dist_pos.mpr vNe
  have hε : 0 < ε := div_pos (lt_min hdL hdR) (by norm_num)
  have heL : 8*ε ≤ dL := by dsimp [ε]; linarith [min_le_left dL dR]
  have heR : 8*ε ≤ dR := by dsimp [ε]; linarith [min_le_right dL dR]
  let W := max (max |s₁| |s₂|) (max |s₃| |s₄|)
  have hW : 0 ≤ W := (abs_nonneg s₁).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hS : |s₁| ≤ W ∧ |s₂| ≤ W ∧ |s₃| ≤ W ∧ |s₄| ≤ W := by
    dsimp [W]
    grind
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((hOuter ε hε).and (hMiddle ε hε))
  obtain ⟨D,hD,hU₀,hU₁,hV₀,hV₁⟩ := cylindrical_forward_profile_four_tails u v hε
  refine ⟨D+W,add_nonneg hD hW,max K (W+1),?_⟩
  intro ℓ hℓ R hR a hEq
  obtain ⟨hO,_⟩ := hK ℓ ((le_max_left _ _).trans hℓ)
  obtain ⟨hO',hM'⟩ := hK R ((le_max_left _ _).trans hR)
  have hNear (s : ℝ) (hs : |s| ≤ W) : s-ℓ ≤ -1 ∧ 1 ≤ s+ℓ := by
    have H := (le_max_right K (W+1)).trans hℓ
    have H' := abs_le.mp hs
    constructor <;> linarith
  have hR' : 1 ≤ R := by linarith [(le_max_right K (W+1)).trans hR]
  have hLread (s : ℝ) (hs : |s| ≤ W) :
      dist ((w R).map (stripParameter ((a-ℓ)+s),t)) (u.map (stripParameter s,t)) < ε := by
    have h := hO.1 (s-ℓ) (hNear s hs).1 t
    rw [sub_add_cancel] at h
    rw [hEq] at h
    rw [show s-ℓ+a = (a-ℓ)+s by ring] at h
    exact h
  have hRread (s : ℝ) (hs : |s| ≤ W) :
      dist ((w R).map (stripParameter ((a+ℓ)+s),t')) (v.map (stripParameter s,t')) < ε := by
    have h := hO.2 (s+ℓ) (hNear s hs).2 t'
    rw [add_sub_cancel_right] at h
    rw [hEq] at h
    rw [show s+ℓ+a = (a+ℓ)+s by ring] at h
    exact h
  have hOsc (g : ℝ → M) (P : ℝ → M) (k x y : ℝ)
      (hx : dist (g (k+x)) (P x) < ε) (hy : dist (g (k+y)) (P y) < ε)
      (hSep : 8*ε ≤ dist (P x) (P y)) :
      4*ε ≤ dist (g (k+x)) (g (k+y)) := by
    have h₀ := dist_triangle (P x) (g (k+x)) (P y)
    rw [dist_comm (P x) (g (k+x))] at h₀
    have h₁ := dist_triangle (g (k+x)) (g (k+y)) (P y)
    linarith only [hSep,h₀,h₁,hx,hy,hε]
  let g (t : ChordInterval) (s : ℝ) := (w R).map (stripParameter s,t)
  let p (t : ChordInterval) (s : ℝ) := u.map (stripParameter s,t)
  let q (t : ChordInterval) (s : ℝ) := v.map (stripParameter s,t)
  have hOscL := hOsc (g t) (p t) (a-ℓ) s₁ s₂ (hLread _ hS.1) (hLread _ hS.2.1) heL
  have hOscR := hOsc (g t') (q t') (a+ℓ) s₃ s₄ (hRread _ hS.2.2.1) (hRread _ hS.2.2.2) heR
  constructor
  · exact cylindrical_forward_oscillation_near_one_centre (g t) (p t) (q t) (output.val t)
      (middle.val t) (input.val t) hR' hD hW (fun s hs ↦ hO'.1 s hs t) (fun s hs ↦ hO'.2 s hs t)
      (fun s hs ↦ hM' s hs t) (fun s hs ↦ hU₀ s hs t) (fun s hs ↦ hU₁ s hs t)
      (fun s hs ↦ hV₀ s hs t) (fun s hs ↦ hV₁ s hs t) hS.1 hS.2.1 hOscL
  · exact cylindrical_forward_oscillation_near_one_centre (g t') (p t') (q t') (output.val t')
      (middle.val t') (input.val t') hR' hD hW (fun s hs ↦ hO'.1 s hs t') (fun s hs ↦ hO'.2 s hs t')
      (fun s hs ↦ hM' s hs t') (fun s hs ↦ hU₀ s hs t') (fun s hs ↦ hU₁ s hs t')
      (fun s hs ↦ hV₀ s hs t') (fun s hs ↦ hV₁ s hs t') hS.2.2.1 hS.2.2.2 hOscR

private theorem exists_forward_finite_probe_bound (F : Finset Probe) :
    ∃ B ≥ (0 : ℝ), ∀ q ∈ F, |q.1| ≤ B := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert q F hq ih =>
    obtain ⟨B,hB,hF⟩ := ih
    refine ⟨max |q.1| B,hB.trans (le_max_right _ _),?_⟩
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact le_max_left _ _
    · exact (hF w hw).trans (le_max_right _ _)

/-- The only possible translations between sufficiently long actual
corrected strips place the ORIGINAL left centre and ORIGINAL right
centre inside arbitrarily small phase windows of their corresponding
centres. The crossed alternatives are ruled out by the full endpoint
chords; then free translation of each original profile rejects all
bounded same-profile shifts outside the small intervals. -/
theorem cylindrical_forward_translate_corresponding_centres_small
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary) (hDistinct : input ≠ output)
    (w : ℝ → Strip A input output)
    (hOuter : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ),t)) < ε))
    (hMiddle : ∀ ε > (0 : ℝ), ∀ᶠ ℓ in atTop, ∀ s, |s| ≤ 1 → ∀ t : ChordInterval,
      dist ((w ℓ).map (stripParameter s,t)) (middle.val t) < ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, ∀ ℓ ≥ L, ∀ R ≥ L, ∀ a : ℝ,
      (∀ s t, (w ℓ).map (stripParameter s,t) = (w R).map (stripParameter (s+a),t)) →
      |a-ℓ+R| < η ∧ |a+ℓ-R| < η := by
  classical
  obtain ⟨M₀,hM₀,L₀',hCandidates⟩ := cylindrical_forward_translate_bounded_candidates u v hu hv w hOuter hMiddle
  let K := Icc (-M₀) M₀
  have hK : IsCompact K := isCompact_Icc
  have hCross' (a : ℝ) : compactStripShift a u.map ≠ v.map := by
    intro h
    have hh := congrArg (compactStripShift (-a)) h
    rw [← compactStripShift_add,neg_add_cancel,compactStripShift_zero] at hh
    exact cylindrical_forward_levels_crossShift_ne u v hDistinct (-a) hh.symm
  obtain ⟨dL,hdL,FL,hFL⟩ := cylindrical_forward_sameProfile_forbiddenShift_probes (R := M₀) u hu hη
  obtain ⟨dR,hdR,FR,hFR⟩ := cylindrical_forward_sameProfile_forbiddenShift_probes (R := M₀) v hv hη
  obtain ⟨dLR,hdLR,FLR,hFLR⟩ := exists_finite_strip_shift_observations u.map v.map hK
    (fun a _ ↦ cylindrical_forward_levels_crossShift_ne u v hDistinct a)
  obtain ⟨dRL,hdRL,FRL,hFRL⟩ := exists_finite_strip_shift_observations v.map u.map hK (fun a _ ↦ hCross' a)
  let ε := min (min dL dR) (min dLR dRL)/4
  have hε : 0 < ε := div_pos (lt_min (lt_min hdL hdR) (lt_min hdLR hdRL)) (by norm_num)
  have he : 4*ε ≤ dL ∧ 4*ε ≤ dR ∧ 4*ε ≤ dLR ∧ 4*ε ≤ dRL := by
    have hL : min (min dL dR) (min dLR dRL) ≤ min dL dR := min_le_left _ _
    have hR : min (min dL dR) (min dLR dRL) ≤ min dLR dRL := min_le_right _ _
    dsimp [ε]
    constructor
    · linarith [hL.trans (min_le_left dL dR)]
    constructor
    · linarith [hL.trans (min_le_right dL dR)]
    constructor
    · linarith [hR.trans (min_le_left dLR dRL)]
    · linarith [hR.trans (min_le_right dLR dRL)]
  let F := (FL ∪ FR) ∪ (FLR ∪ FRL)
  obtain ⟨C,hC,hCF⟩ := exists_forward_finite_probe_bound F
  have hFL' : ∀ q ∈ FL, |q.1| ≤ C := fun q hq ↦ hCF q (by simp [F,hq])
  have hFR' : ∀ q ∈ FR, |q.1| ≤ C := fun q hq ↦ hCF q (by simp [F,hq])
  have hFLR' : ∀ q ∈ FLR, |q.1| ≤ C := fun q hq ↦ hCF q (by simp [F,hq])
  have hFRL' : ∀ q ∈ FRL, |q.1| ≤ C := fun q hq ↦ hCF q (by simp [F,hq])
  obtain ⟨L',hL'⟩ := eventually_atTop.1 (hOuter ε hε)
  let L := max (max L' L₀') (C+M₀+1)
  have hL₁ : L' ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  have hL₂ : L₀' ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  have hL₃ : C+M₀+1 ≤ L := le_max_right _ _
  refine ⟨L,?_⟩
  intro ℓ hℓ R hR a hEq
  obtain ⟨hcandL,hcandR⟩ := hCandidates ℓ (hL₂.trans hℓ) R (hL₂.trans hR) a hEq
  let ctr (left : Bool) (k : ℝ) := if left then -k else k
  let profile (left : Bool) : C(Square,M) := if left then u.map else v.map
  have hAt (k : ℝ) (hk : L ≤ k) (left : Bool) (s : ℝ) (hs : |s| ≤ C+M₀)
      (t : ChordInterval) :
      dist ((w k).map (stripParameter (s+ctr left k),t)) ((profile left) (stripParameter s,t)) < ε := by
    have hK := hL₃.trans hk
    have hS := abs_le.mp hs
    rcases left with _ | _
    · simp only [ctr,profile,Bool.false_eq_true,ite_false]
      have h := (hL' k (hL₁.trans hk)).2 (s+k) (by linarith [hS.1]) t
      simpa only [add_sub_cancel_right] using h
    · simp only [ctr,profile,ite_true]
      have h := (hL' k (hL₁.trans hk)).1 (s+-k) (by linarith [hS.2]) t
      simpa only [neg_add_cancel_right] using h
  have hObs (i j : Bool) (q : Probe) (hq : |q.1| ≤ C)
      (hd : |a+ctr i ℓ-ctr j R| ≤ M₀) :
      dist ((profile j) (stripParameter (q.1+(a+ctr i ℓ-ctr j R)),q.2))
        ((profile i) (stripParameter q.1,q.2)) < 2*ε := by
    let d := a+ctr i ℓ-ctr j R
    have hq' := (abs_add_le q.1 d).trans (add_le_add hq hd)
    have hSrc := hAt ℓ hℓ i q.1 (hq.trans (le_add_of_nonneg_right hM₀)) q.2
    have hTgt := hAt R hR j (q.1+d) hq' q.2
    rw [hEq] at hSrc
    have hArg : q.1+d+ctr j R = q.1+ctr i ℓ+a := by dsimp [d]; ring
    rw [hArg] at hTgt
    let f := (w R).map (stripParameter (q.1+ctr i ℓ+a),q.2)
    have htri := dist_triangle ((profile j) (stripParameter (q.1+d),q.2)) f
      ((profile i) (stripParameter q.1,q.2))
    rw [dist_comm _ f] at htri
    linarith only [htri,hSrc,hTgt]
  have hBoundL : |a-ℓ+R| ≤ M₀ := by
    rcases hcandL with h | h
    · exact h
    · obtain ⟨q,hq,hw⟩ := hFLR (a-ℓ-R) (abs_le.mp h)
      have hd : |a+ctr true ℓ-ctr false R| ≤ M₀ := by simpa [ctr,sub_eq_add_neg] using h
      have hh := hObs true false q (hFLR' q hq) hd
      simp only [ctr,profile,ite_true,Bool.false_eq_true,ite_false,← sub_eq_add_neg] at hh
      linarith only [hw,hh,he.2.2.1,hε]
  have hBoundR : |a+ℓ-R| ≤ M₀ := by
    rcases hcandR with h | h
    · obtain ⟨q,hq,hw⟩ := hFRL (a+ℓ+R) (abs_le.mp h)
      have hd : |a+ctr false ℓ-ctr true R| ≤ M₀ := by simpa [ctr] using h
      have hh := hObs false true q (hFRL' q hq) hd
      simp only [ctr,profile,ite_true,Bool.false_eq_true,ite_false,sub_neg_eq_add] at hh
      linarith only [hw,hh,he.2.2.2,hε]
    · exact h
  constructor
  · by_contra! h
    obtain ⟨q,hq,hw⟩ := hFL (a-ℓ+R) (abs_le.mp hBoundL) h
    have hd : |a+ctr true ℓ-ctr true R| ≤ M₀ := by simpa [ctr,sub_eq_add_neg] using hBoundL
    have hh := hObs true true q (hFL' q hq) hd
    simp only [ctr,profile,ite_true,sub_neg_eq_add,← sub_eq_add_neg] at hh
    linarith only [hw,hh,he.1,hε]
  · by_contra! h
    obtain ⟨q,hq,hw⟩ := hFR (a+ℓ-R) (abs_le.mp hBoundR) h
    have hh := hObs false false q (hFR' q hq) (by simpa [ctr] using hBoundR)
    simp only [ctr,profile,Bool.false_eq_true,ite_false] at hh
    linarith only [hw,hh,he.2.1,hε]

end Actual

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_translate_corresponding_centres_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_translate_corresponding_centres_small
