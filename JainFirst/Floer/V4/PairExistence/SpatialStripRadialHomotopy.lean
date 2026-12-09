module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.StationaryStripCompactification

/-! Radial deformation inside the actual native strip tube. -/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "State" => StripW1p δ P 4

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube I (M := M) δ P)

/-- The corrected map is homotopic to its exact preglue through
physical tube maps with the same chord paths and nonlinear traces. -/
theorem exists_spatialTube_radialHomotopy {b : State} (hb : b ∈ S.region) :
    ∃ H : (S.map 0).Homotopy (S.map b),
      (∀ τ : unitInterval, (τ : ℝ) • b ∈ S.region) ∧
      ∀ (τ : unitInterval) (q : Square), H (τ,q) = S.map ((τ : ℝ) • b) q := by
  have hReg (τ : unitInterval) : (τ : ℝ) • b ∈ S.region := by
    rw [S.region_eq_fullBoundedValue_preimage,mem_preimage,mem_ball_zero_iff,map_smul,norm_smul,
      Real.norm_of_nonneg τ.property.1]
    have h := hb
    rw [S.region_eq_fullBoundedValue_preimage,mem_preimage,mem_ball_zero_iff] at h
    exact (mul_le_of_le_one_left (norm_nonneg _) τ.property.2).trans_lt h
  let F (p : unitInterval × Square) := S.compactTube (p.2,(p.1 : ℝ) • S.compactValues b p.2)
  have hF : Continuous F := by
    have h₀ : Continuous (fun p : unitInterval × Square ↦ (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have h₁ : Continuous (fun p : unitInterval × Square ↦ S.compactValues b p.2) :=
      (S.compactValues b).continuous.comp continuous_snd
    apply S.compactTube_continuous.comp_continuous (continuous_snd.prodMk (h₀.smul h₁))
    intro p
    refine ⟨mem_univ _,?_⟩
    rw [mem_ball_zero_iff]
    change ‖(p.1 : ℝ) • S.compactValues b p.2‖ < S.radius
    rw [norm_smul,Real.norm_of_nonneg p.1.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans_lt
      (mem_ball_zero_iff.mp (S.compactValues_ball b p.2))
  have hLinear (τ : unitInterval) (q : Square) :
      S.compactValues ((τ : ℝ) • b) q = (τ : ℝ) • S.compactValues b q := by
    have hC := stripEndHomeomorph.apply_symm_apply q.1
    generalize he : stripEndHomeomorph.symm q.1 = c at hC
    cases c using EReal.rec with
    | bot =>
      rw [stripEndHomeomorph_bot] at hC
      change S.compactValues ((τ : ℝ) • b) (q.1,q.2) =
        (τ : ℝ) • S.compactValues b (q.1,q.2)
      rw [← hC]
      change S.valueTube.map ((τ : ℝ) • b) (chordStart,q.2) = (τ : ℝ) • S.valueTube.map b (chordStart,q.2)
      rw [S.valueTube.map_at_start,S.valueTube.map_at_start]
      change (0 : E) = (τ : ℝ) • (0 : E)
      rw [smul_zero]
    | top =>
      rw [stripEndHomeomorph_top] at hC
      change S.compactValues ((τ : ℝ) • b) (q.1,q.2) =
        (τ : ℝ) • S.compactValues b (q.1,q.2)
      rw [← hC]
      change S.valueTube.map ((τ : ℝ) • b) (chordFinish,q.2) = (τ : ℝ) • S.valueTube.map b (chordFinish,q.2)
      rw [S.valueTube.map_at_finish,S.valueTube.map_at_finish]
      change (0 : E) = (τ : ℝ) • (0 : E)
      rw [smul_zero]
    | coe s =>
      rw [stripEndHomeomorph_coe] at hC
      let z : Point := (s,q.2)
      have ht : chordParameter z.2 = q.2 := projIcc_of_mem zero_le_one q.2.property
      have hq : (stripParameter z.1,chordParameter z.2) = q := Prod.ext hC ht
      rw [← hq,S.compactValues_pullback _ (hReg τ),S.compactValues_pullback _ hb,map_smul]
      rfl
  let H : (S.map 0).Homotopy (S.map b) :=
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun q ↦ by
        change S.compactTube (q,(0 : ℝ) • S.compactValues b q) = S.map 0 q
        rw [zero_smul,S.map_zero]
      map_one_left := fun q ↦ by
        change S.compactTube (q,(1 : ℝ) • S.compactValues b q) = S.map b q
        rw [one_smul]
        rfl }
  exact ⟨H,hReg,fun τ q ↦ congrArg (fun a : E ↦ S.compactTube (q,a)) (hLinear τ q).symm⟩

end JainFirst.NativeInterface.V2.SpatialStripTube
