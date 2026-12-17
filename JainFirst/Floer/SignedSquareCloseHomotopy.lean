module

public import JainFirst.Floer.StripDomain
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fixed-chord homotopies of uniformly close squares

Embed the target in a normed vector space with neighbourhood retractions to
it and to the two boundary labels. Interpolate there and correct the two
horizontal sides by their own retractions. The corrections vanish on the
vertical sides if the full chords agree, so the resulting ambient projection
is the required labelled homotopy, relative to both complete chords.
-/

@[expose] public noncomputable section

open Function Metric Set Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Square" => ChordInterval × ChordInterval
local notation "Prism" => ChordInterval × Square

/-- The labelled horizontal sides of a square. -/
abbrev squareRetractLabel {M : Type} (L₀ L₁ : Set M) (b : Bool) : Set M :=
  Bool.rec L₀ L₁ b

/-- Actual retractions to a target and its two labelled subspaces, all in the
same linear ambient space. The labels need not be disjoint or transverse. -/
structure SquareNeighborhoodRetracts (M F : Type) [TopologicalSpace M] [TopologicalSpace F]
    (L₀ L₁ : Set M) where
  embedding : C(M, F)
  ambientDomain : Set F
  ambientOpen : IsOpen ambientDomain
  ambient : C(ambientDomain, M)
  ambient_mem : ∀ x, embedding x ∈ ambientDomain
  ambient_fix : ∀ x, ambient ⟨embedding x, ambient_mem x⟩ = x
  sideDomain : Bool → Set F
  sideOpen : ∀ b, IsOpen (sideDomain b)
  side : ∀ b, C(sideDomain b, squareRetractLabel L₀ L₁ b)
  side_mem : ∀ b (x : squareRetractLabel L₀ L₁ b), embedding x.val ∈ sideDomain b
  side_fix : ∀ b (x : squareRetractLabel L₀ L₁ b), side b ⟨embedding x.val, side_mem b x⟩ = x

namespace SquareNeighborhoodRetracts

variable {M F : Type} [MetricSpace M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L₀ L₁ : Set M}

private def blend (τ : ChordInterval) (x y : F) : F :=
  x + (τ : ℝ) • (y - x)

private theorem blend_dist_le (τ : ChordInterval) (x y : F) :
    dist (blend τ x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have he : blend τ x y - x = (τ : ℝ) • (y - x) := by
    unfold blend
    abel
  rw [he, norm_smul, Real.norm_of_nonneg τ.property.1]
  exact mul_le_of_le_one_left (norm_nonneg _) τ.property.2

private theorem continuous_blend : Continuous (fun p : ChordInterval × F × F ↦
    blend p.1 p.2.1 p.2.2) := by
  unfold blend
  fun_prop

private theorem blend_zero (x y : F) : blend 0 x y = x := by simp [blend]
private theorem blend_one (x y : F) : blend 1 x y = y := by
  simp only [blend, Icc.coe_one, one_smul]
  abel
private theorem blend_same (τ : ChordInterval) (x : F) : blend τ x x = x := by simp [blend]

private def sideTime (b : Bool) : ChordInterval := Bool.rec 0 1 b

omit [NormedSpace ℝ F] in
private theorem side_correction_small (R : SquareNeighborhoodRetracts M F L₀ L₁) (b : Bool) (hc : IsCompact (squareRetractLabel L₀ L₁ b))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ (x : squareRetractLabel L₀ L₁ b) (z : F), dist z (R.embedding x.val) < η →
      ∃ hz : z ∈ R.sideDomain b, ‖R.embedding (R.side b ⟨z, hz⟩).val - z‖ < δ := by
  let d (q : R.sideDomain b) : ℝ := ‖R.embedding (R.side b q).val - q.val‖
  have hd : Continuous d :=
    ((R.embedding.continuous.comp (continuous_subtype_val.comp (R.side b).continuous)).sub
      continuous_subtype_val).norm
  let V := (Subtype.val : R.sideDomain b → F) '' {q | d q < δ}
  have hV : IsOpen V := (R.sideOpen b).isOpenMap_subtype_val _ (isOpen_lt hd continuous_const)
  have heV : R.embedding '' squareRetractLabel L₀ L₁ b ⊆ V := by
    rintro _ ⟨x, hx, rfl⟩
    let y : squareRetractLabel L₀ L₁ b := ⟨x, hx⟩
    refine ⟨⟨R.embedding x, R.side_mem b y⟩, ?_, rfl⟩
    change ‖R.embedding (R.side b ⟨R.embedding x, R.side_mem b y⟩).val - R.embedding x‖ < δ
    rw [R.side_fix b y, show y.val = x from rfl, sub_self, norm_zero]
    exact hδ
  obtain ⟨η, hη, hthick⟩ :=
    (hc.image R.embedding.continuous).exists_thickening_subset_open hV heV
  refine ⟨η, hη, fun x z hdist ↦ ?_⟩
  obtain ⟨w, hw, hwz⟩ := hthick (mem_thickening_iff.2 ⟨R.embedding x.val,
    mem_image_of_mem R.embedding x.property, hdist⟩)
  subst z
  exact ⟨w.property, hw⟩

/-- The uniform closeness threshold is independent of the two squares and their
chords. The resulting homotopy preserves each horizontal label and fixes any
vertical chord on which the maps agree. -/
theorem exists_pos_fixed_end_homotopy [CompactSpace M]
    (R : SquareNeighborhoodRetracts M F L₀ L₁) (hCompact₀ : IsCompact L₀) (hCompact₁ : IsCompact L₁) :
    ∃ ε > 0, ∀ (u v : C(Square, M))
      (_hu₀ : ∀ s, u (s, 0) ∈ L₀) (_hu₁ : ∀ s, u (s, 1) ∈ L₁)
      (_hv₀ : ∀ s, v (s, 0) ∈ L₀) (_hv₁ : ∀ s, v (s, 1) ∈ L₁),
      (∀ z, dist (u z) (v z) < ε) →
      ∃ H : u.Homotopy v,
        (∀ τ s, H (τ, (s, 0)) ∈ L₀) ∧ (∀ τ s, H (τ, (s, 1)) ∈ L₁) ∧
          ∀ s, (∀ t, u (s, t) = v (s, t)) → ∀ τ t, H (τ, (s, t)) = u (s, t) := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range R.embedding.continuous).exists_thickening_subset_open
    R.ambientOpen (range_subset_iff.mpr R.ambient_mem)
  let η₀ := δ / 4
  have hη₀ : 0 < η₀ := by dsimp [η₀]; positivity
  have hCompact (b : Bool) : IsCompact (squareRetractLabel L₀ L₁ b) := by
    cases b
    · exact hCompact₀
    · exact hCompact₁
  choose η hη hside using fun b ↦ R.side_correction_small b (hCompact b) hη₀
  let η₁ := min η₀ (min (η false) (η true))
  have hη₁ : 0 < η₁ := lt_min hη₀ (lt_min (hη false) (hη true))
  have hsη (b : Bool) : η₁ ≤ η b := by
    cases b
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ε, hε, hε'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous R.embedding.continuous) η₁ hη₁
  refine ⟨ε, hε, fun u v hu₀ hu₁ hv₀ hv₁ huv ↦ ?_⟩
  let A (q : Prism) := blend q.1 (R.embedding (u q.2)) (R.embedding (v q.2))
  have hAc : Continuous A := continuous_blend.comp (continuous_fst.prodMk
    ((R.embedding.continuous.comp (u.continuous.comp continuous_snd)).prodMk
      (R.embedding.continuous.comp (v.continuous.comp continuous_snd))))
  have hA (q : Prism) : dist (A q) (R.embedding (u q.2)) < η₁ :=
    (blend_dist_le q.1 _ _).trans_lt (by rw [dist_comm]; exact hε' (huv q.2))
  let Q (b : Bool) (q : Prism) := (q.1, (q.2.1, sideTime b))
  have hQc (b : Bool) : Continuous (Q b) :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_const)
  have hside_u (b : Bool) (s : ChordInterval) : u (s, sideTime b) ∈ squareRetractLabel L₀ L₁ b := by
    cases b
    · exact hu₀ s
    · exact hu₁ s
  have hside_v (b : Bool) (s : ChordInterval) : v (s, sideTime b) ∈ squareRetractLabel L₀ L₁ b := by
    cases b
    · exact hv₀ s
    · exact hv₁ s
  have hsd (b : Bool) (q : Prism) : ∃ hz : A (Q b q) ∈ R.sideDomain b,
      ‖R.embedding (R.side b ⟨A (Q b q), hz⟩).val - A (Q b q)‖ < η₀ :=
    hside b ⟨u (q.2.1, sideTime b), hside_u b q.2.1⟩ (A (Q b q)) ((hA _).trans_le (hsη b))
  let C (b : Bool) (q : Prism) : squareRetractLabel L₀ L₁ b :=
    R.side b ⟨A (Q b q), (hsd b q).choose⟩
  have hCc (b : Bool) : Continuous (C b) :=
    (R.side b).continuous.comp ((hAc.comp (hQc b)).subtype_mk _)
  let d (b : Bool) (q : Prism) := R.embedding (C b q).val - A (Q b q)
  have hdc (b : Bool) : Continuous (d b) :=
    (R.embedding.continuous.comp (continuous_subtype_val.comp (hCc b))).sub (hAc.comp (hQc b))
  have hd (b : Bool) (q : Prism) : ‖d b q‖ < η₀ := (hsd b q).choose_spec
  have hd_zero {b : Bool} {q : Prism} (x : squareRetractLabel L₀ L₁ b)
      (hx : A (Q b q) = R.embedding x.val) : d b q = 0 := by
    have hc : C b q = x := by
      change R.side b ⟨A (Q b q), _⟩ = x
      rw [show (⟨A (Q b q), (hsd b q).choose⟩ : R.sideDomain b) =
        ⟨R.embedding x.val, R.side_mem b x⟩ from Subtype.ext hx, R.side_fix]
    change R.embedding (C b q).val - A (Q b q) = 0
    rw [hc, hx, sub_self]
  let S (q : Prism) := A q + (1 - (q.2.2 : ℝ)) • d false q + (q.2.2 : ℝ) • d true q
  have htc : Continuous (fun q : Prism ↦ (q.2.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd.snd
  have hSc : Continuous S := (hAc.add ((continuous_const.sub htc).smul (hdc false))).add
    (htc.smul (hdc true))
  have hS (q : Prism) : S q ∈ R.ambientDomain := by
    have hτ₀ := q.2.2.property.1
    have hτ₁ := q.2.2.property.2
    have hbound₀ : ‖(1 - (q.2.2 : ℝ)) • d false q‖ ≤ ‖d false q‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hτ₁)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hbound₁ : ‖(q.2.2 : ℝ) • d true q‖ ≤ ‖d true q‖ := by
      rw [norm_smul, Real.norm_of_nonneg hτ₀]
      exact mul_le_of_le_one_left (norm_nonneg _) hτ₁
    have he : S q - R.embedding (u q.2) =
        (A q - R.embedding (u q.2) + (1 - (q.2.2 : ℝ)) • d false q) +
          (q.2.2 : ℝ) • d true q := by dsimp only [S]; abel
    have hb : ‖A q - R.embedding (u q.2)‖ < η₀ := by
      rw [← dist_eq_norm]
      exact (hA q).trans_le (min_le_left _ _)
    apply hδU
    refine mem_thickening_iff.2 ⟨R.embedding (u q.2), mem_range_self _, ?_⟩
    rw [dist_eq_norm, he]
    let x := A q - R.embedding (u q.2)
    let y := (1 - (q.2.2 : ℝ)) • d false q
    let z := (q.2.2 : ℝ) • d true q
    have hsum : ‖x + y + z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := (norm_add_le (x + y) z).trans
      (add_le_add_left (norm_add_le x y) _)
    change ‖x + y + z‖ < δ
    change ‖x‖ < η₀ at hb
    dsimp only [η₀] at hb
    have h₀ := (hbound₀.trans_lt (hd false q))
    have h₁ := (hbound₁.trans_lt (hd true q))
    change ‖y‖ < η₀ at h₀
    change ‖z‖ < η₀ at h₁
    dsimp only [η₀] at h₀ h₁
    linarith
  let F : C(Prism, M) := R.ambient.comp ⟨fun q ↦ ⟨S q, hS q⟩, hSc.subtype_mk _⟩
  have hF (q : Prism) (x : M) (hx : S q = R.embedding x) : F q = x := by
    change R.ambient ⟨S q, hS q⟩ = x
    rw [show (⟨S q, hS q⟩ : R.ambientDomain) = ⟨R.embedding x, R.ambient_mem x⟩ from
      Subtype.ext hx, R.ambient_fix]
  have hS_of {τ s t : ChordInterval} (w : C(Square, M))
      (hw : ∀ r, A (τ, (s, r)) = R.embedding (w (s, r)))
      (hs : ∀ b, w (s, sideTime b) ∈ squareRetractLabel L₀ L₁ b) :
      S (τ, (s, t)) = R.embedding (w (s, t)) := by
    have hd' (b : Bool) : d b (τ, (s, t)) = 0 :=
      hd_zero ⟨w (s, sideTime b), hs b⟩ (hw (sideTime b))
    change A (τ, (s, t)) + (1 - (t : ℝ)) • d false (τ, (s, t)) +
      (t : ℝ) • d true (τ, (s, t)) = _
    rw [hd' false, hd' true, smul_zero, smul_zero, add_zero, add_zero, hw]
  let H : u.Homotopy v :=
    { toContinuousMap := F
      map_zero_left := by
        rintro ⟨s, t⟩
        exact hF _ _ (hS_of u (fun r ↦ blend_zero _ _) (fun b ↦ hside_u b s))
      map_one_left := by
        rintro ⟨s, t⟩
        exact hF _ _ (hS_of v (fun r ↦ blend_one _ _) (fun b ↦ hside_v b s)) }
  refine ⟨H, ?_, ?_, ?_⟩
  · intro τ s
    have he : S (τ, (s, 0)) = R.embedding (C false (τ, (s, 0))).val := by
      change A (τ, (s, 0)) + (1 - (0 : ℝ)) • d false (τ, (s, 0)) +
        (0 : ℝ) • d true (τ, (s, 0)) = _
      simp only [sub_zero, one_smul, zero_smul, add_zero]
      change A (τ, (s, 0)) + (R.embedding (C false (τ, (s, 0))).val - A (τ, (s, 0))) = _
      abel
    change F (τ, (s, 0)) ∈ L₀
    rw [hF _ _ he]
    exact (C false (τ, (s, 0))).property
  · intro τ s
    have he : S (τ, (s, 1)) = R.embedding (C true (τ, (s, 1))).val := by
      change A (τ, (s, 1)) + (1 - (1 : ℝ)) • d false (τ, (s, 1)) +
        (1 : ℝ) • d true (τ, (s, 1)) = _
      simp only [sub_self, zero_smul, one_smul, add_zero]
      change A (τ, (s, 1)) + (R.embedding (C true (τ, (s, 1))).val - A (τ, (s, 1))) = _
      abel
    change F (τ, (s, 1)) ∈ L₁
    rw [hF _ _ he]
    exact (C true (τ, (s, 1))).property
  · intro s hs τ t
    apply hF
    apply hS_of u _ (fun b ↦ hside_u b s)
    intro r
    change blend τ (R.embedding (u (s, r))) (R.embedding (v (s, r))) = _
    rw [← hs r, blend_same]

end SquareNeighborhoodRetracts

end JainFirst.Floer
