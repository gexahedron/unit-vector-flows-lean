module

public import JainFirst.Native.StripAnalysis.StripRelativeSmoothing
public import JainFirst.DiscUnitaryExtension
import all JainFirst.DiscUnitaryExtension
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Order.ProjIcc

/-! Smooth invertible strip fillings for determinant-one unitary boundary loops. -/

public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Set TauCeti
open scoped ContDiff Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

private def unitClamp (t : ℝ) : I := projIcc 0 1 zero_le_one t

private theorem continuous_unitClamp : Continuous unitClamp := by
  unfold unitClamp
  exact continuous_projIcc

private theorem unitClamp_zero {t : ℝ} (ht : t ≤ 0) : unitClamp t = 0 :=
  projIcc_of_le_left zero_le_one ht

private theorem unitClamp_one {t : ℝ} (ht : 1 ≤ t) : unitClamp t = 1 :=
  projIcc_of_right_le zero_le_one ht

local notation "Point" => (ℝ × ℝ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "U" n => Matrix.unitaryGroup (Fin n) ℂ

/-- A smooth determinant-one unitary longitudinal loop, equal to the identity
on both ends, has a smooth invertible strip filling. The lower edge and both
tails are fixed. The upper edge is the original loop at every parameter. -/
theorem exists_smooth_stripGauge_of_det_one
    {n : ℕ} (a : ℝ → Mat n) (ha : ContDiff ℝ ∞ a)
    (hUnit : ∀ s, a s ∈ U n) (hDet : ∀ s, (a s).det = 1)
    {R : ℝ} (hR : 0 < R) (hTail : ∀ s, R ≤ |s| → a s = 1) :
    ∃ b : Point → Mat n, ContDiff ℝ ∞ b ∧ (∀ z, (b z).det ≠ 0) ∧
      (∀ s, b (s, 0) = 1 ∧ b (s, 1) = a s) ∧
      ∀ z, R + 1 ≤ |z.1| → b z = 1 := by
  let u (s : ℝ) : U n := ⟨a s, hUnit s⟩
  have hUc : Continuous u := ha.continuous.subtype_mk _
  have hUtail (s : ℝ) (hs : R ≤ |s|) : u s = 1 := Subtype.ext (hTail s hs)
  let lin (τ : I) : ℝ := 2 * R * (τ : ℝ) - R
  have hLin : Continuous lin := (continuous_const.mul continuous_subtype_val).sub continuous_const
  let γ : Path (1 : U n) 1 :=
    { toFun := u ∘ lin
      continuous_toFun := hUc.comp hLin
      source' := by
        change u (2 * R * (0 : ℝ) - R) = 1
        rw [mul_zero, zero_sub]
        exact hUtail (-R) (by simp [abs_of_pos hR])
      target' := by
        change u (2 * R * (1 : ℝ) - R) = 1
        rw [show 2 * R * (1 : ℝ) - R = R by ring]
        exact hUtail R (le_abs_self R) }
  have hγDet (τ : I) : detCircle (γ τ) = 1 := by
    apply Circle.ext
    rw [coe_detCircle]
    change (a (lin τ)).det = 1
    exact hDet (lin τ)
  obtain ⟨H₀⟩ := JainFirst.DiscSobolev.path_homotopic_refl_of_det_const γ hγDet
  let H : (Path.refl (1 : U n)).Homotopy γ := H₀.symm
  let α (s : ℝ) : I := unitClamp ((s + R) / (2 * R))
  let β (t : ℝ) : I := unitClamp (2 * t - 1 / 2)
  have hαc : Continuous α := continuous_unitClamp.comp
    ((continuous_id.add continuous_const).div_const _)
  have hβc : Continuous β := continuous_unitClamp.comp
    ((continuous_const.mul continuous_id).sub continuous_const)
  have h2R : 0 < 2 * R := by positivity
  have hα₀ (s : ℝ) (hs : s ≤ -R) : α s = 0 := unitClamp_zero
    (div_nonpos_of_nonpos_of_nonneg (by linarith) h2R.le)
  have hα₁ (s : ℝ) (hs : R ≤ s) : α s = 1 := unitClamp_one
    ((one_le_div h2R).2 (by linarith))
  have hαa (s : ℝ) : (γ (α s) : Mat n) = a s := by
    by_cases hs : s ≤ -R
    · rw [hα₀ s hs, γ.source]
      exact (hTail s (by rw [abs_of_nonpos (by linarith)]; linarith)).symm
    by_cases hs' : R ≤ s
    · rw [hα₁ s hs', γ.target]
      exact (hTail s (hs'.trans (le_abs_self s))).symm
    have hsI : (s + R) / (2 * R) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h2R.le, (div_le_one h2R).2 (by linarith)⟩
    change a (lin (unitClamp ((s + R) / (2 * R)))) = a s
    rw [unitClamp, projIcc_of_mem _ hsI]
    change a (2 * R * ((s + R) / (2 * R)) - R) = a s
    congr 1
    field_simp
    ring
  let Hm (q : I × I) : Mat n := (H q : U n)
  let f (z : Point) : Mat n := Hm (β z.2, α z.1)
  have hHmc : Continuous Hm := continuous_subtype_val.comp H.continuous
  have hf : Continuous f := hHmc.comp ((hβc.comp continuous_snd).prodMk (hαc.comp continuous_fst))
  have hbot (z : Point) (hz : z.2 ≤ 1 / 4) : f z = 1 := by
    have hb : β z.2 = 0 := unitClamp_zero (by linarith)
    change (H (β z.2, α z.1) : Mat n) = _
    rw [hb]
    change ((H.eval 0 (α z.1) : U n) : Mat n) = _
    rw [H.eval_zero]
    rfl
  have htop (z : Point) (hz : 3 / 4 ≤ z.2) : f z = a z.1 := by
    have hb : β z.2 = 1 := unitClamp_one (by linarith)
    change (H (β z.2, α z.1) : Mat n) = _
    rw [hb]
    change ((H.eval 1 (α z.1) : U n) : Mat n) = _
    rw [H.eval_one]
    exact hαa z.1
  have hend (z : Point) (hz : R ≤ |z.1|) : f z = 1 := by
    have he : z.1 ≤ -R ∨ R ≤ z.1 := by
      by_cases h : 0 ≤ z.1
      · right
        simpa only [abs_of_nonneg h] using hz
      · left
        rw [abs_of_nonpos (le_of_not_ge h)] at hz
        linarith
    change (H (β z.2, α z.1) : Mat n) = _
    rcases he with he | he
    · rw [hα₀ z.1 he, H.source]
      rfl
    · rw [hα₁ z.1 he, H.target]
      rfl
  let S := {z : Point | z.2 = 0} ∪ {z : Point | z.2 = 1} ∪ {z : Point | R + 1 ≤ |z.1|}
  let U₀ := {z : Point | z.2 < 1 / 4}
  let U₁ := {z : Point | 3 / 4 < z.2}
  let U₂ := {z : Point | R < |z.1|}
  have hS : IsClosed S := ((isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).union
    (isClosed_le continuous_const (continuous_abs.comp continuous_fst))
  have hO₀ : IsOpen U₀ := isOpen_lt continuous_snd continuous_const
  have hO₁ : IsOpen U₁ := isOpen_lt continuous_const continuous_snd
  have hO₂ : IsOpen U₂ := isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
  have hNeigh : U₀ ∪ U₁ ∪ U₂ ∈ 𝓝ˢ S := ((hO₀.union hO₁).union hO₂).mem_nhdsSet.2 (by
    intro z hz
    rcases hz with (hz | hz) | hz
    · exact Or.inl (Or.inl (by change z.2 < 1 / 4; rw [hz]; norm_num))
    · exact Or.inl (Or.inr (by change 3 / 4 < z.2; rw [hz]; norm_num))
    · exact Or.inr ((lt_add_one R).trans_le hz))
  have hS₀ : ContDiffOn ℝ ∞ f U₀ :=
    contDiffOn_const.congr fun z hz ↦ hbot z hz.le
  have hS₁ : ContDiffOn ℝ ∞ f U₁ :=
    (ha.comp contDiff_fst).contDiffOn.congr fun z hz ↦ htop z hz.le
  have hS₂ : ContDiffOn ℝ ∞ f U₂ :=
    contDiffOn_const.congr fun z hz ↦ hend z hz.le
  let Ω : Set (Mat n) := {M | M.det ≠ 0}
  have hDetc : Continuous (fun M : Mat n ↦ M.det) := continuous_id.matrix_det
  have hΩ : IsOpen Ω := isOpen_ne_fun hDetc continuous_const
  have hKΩ : range Hm ⊆ Ω := by
    rintro _ ⟨q, rfl⟩
    change ((H q : U n) : Mat n).det ≠ 0
    exact isUnit_iff_ne_zero.1 (Unitary.toUnits
      ⟨_, Matrix.det_of_mem_unitary (H q).property⟩).isUnit
  obtain ⟨b, hb, hbΩ, hbf⟩ := exists_contDiff_mapsTo_open_eqOn_of_compactRange f hf
    (isCompact_range hHmc) hΩ (by rintro _ ⟨z, rfl⟩; exact mem_range_self (β z.2, α z.1)) hKΩ
    hS hNeigh ((hS₀.union_of_isOpen hS₁ hO₀ hO₁).union_of_isOpen hS₂ (hO₀.union hO₁) hO₂)
  refine ⟨b, hb, hbΩ, fun s ↦ ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · exact (hbf (Or.inl (Or.inl rfl))).trans (hbot (s, 0) (by norm_num))
  · exact (hbf (Or.inl (Or.inr rfl))).trans (htop (s, 1) (by norm_num))
  · exact (hbf (Or.inr hz)).trans (hend z ((le_add_of_nonneg_right zero_le_one).trans hz))

end JainFirst.Native.StripAnalysis

