module

public import JainFirst.PaperFaithful.Pearl2.TrineVariableOrdinaryFirstCount
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCommonFirst
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinarySelectedFirstIncidence

/-! The same near-identity ordinary three-model tuple retains the
first-incidence identities along a smooth tame structure path. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff ENNReal LinearAlgebra.Projectivization Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open Incidence MorseCarriers OrdinaryFirst OrdinaryMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "V" => TrineComplexCoordinates
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The first-incidence identity written directly on the actual moving
ordinary field with its own moving physical minimum. -/
theorem ordinaryUnary_eventually_variable_firstIncidence_of_shearedPath [CompleteSpace T]
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → T, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure)
    (hCJ : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : T × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (d : T → ProjectiveDiffeomorph)
    (hd : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ (fun a : T × P ↦ d a.1 a.2))
    (hds : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ (fun a : T × P ↦ (d a.1).symm a.2))
    (hd₀ : ∀ p, d 0 p = p) :
    ∀ᶠ t in 𝓝 (0 : T), ∀ B,
      (Nat.card (FirstClassFibre (J t) (d t) B) : ZMod 2) =
        (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
          (triangleClasswiseSecondEvaluationCycle (cupInputPoint (d t) 0) B) := by
  let e := fun t ↦ unshearModel (d t)
  have he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ (fun a : T × P ↦ e a.1 a.2) :=
    shearDiffeomorph.symm.contMDiff.comp
      (hd.comp (contMDiff_fst.prodMk (shearDiffeomorph.contMDiff.comp contMDiff_snd)))
  have he₀ (p : P) : e 0 p = p := by
    change shearDiffeomorph.symm (d 0 (shearDiffeomorph p)) = p
    rw [hd₀, Diffeomorph.symm_apply_apply]
  have hmin : ContMDiff 𝓘(ℝ, T) Iₚ ∞ (fun t ↦ cupInputPoint (d t) 0) :=
    trineShearCoordinates.symm.contMDiff.comp
      (hds.comp (contMDiff_id.prodMk (contMDiff_const (c := coordinateLine 0))))
  have hmine : ContMDiff 𝓘(ℝ, T) Iₚ ∞ (fun t ↦ shearedMinimum (e t)) := by
    simpa only [shearedMinimum, e, shear_unshear] using hmin
  let : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have hq : (2 : ℝ≥0) < 4 := by norm_num
  simpa only [shearedMinimum, e, shear_unshear] using
    ordinaryUnary_eventually_variable_firstIncidence hq J hJ₀ hJ hconv hCJ e he he₀ hmine

/-- Choose the three actual frame models on one parameter value. All
ordinary first counts use the same structure as one another and their
own physical minima, and the same triple gives both classical Y counts. -/
theorem exists_common_models_with_variableFirstIncidence
    (J : ℝ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure)
    (hCJ : ∀ i : Fin 3, ContDiff ℝ 1 (fun x : ℝ × V ↦
      (J x.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph x.2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, ∃ h : IndependentFrames t,
      CommonMinimumBasins (frameModels t h) ∧
      Function.Injective (fun a ↦ cupInputPoint (frameModels t h a) 0) ∧
      ∀ a : Fin 3,
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 1 2) = 1 ∧
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 2 3) = 1 ∧
        ∀ B, (Nat.card (FirstClassFibre (J t) (frameModels t h a) B) : ZMod 2) =
          (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
            (triangleClasswiseSecondEvaluationCycle (cupInputPoint (frameModels t h a) 0) B) := by
  obtain ⟨η, hη, D, hD, hDs, hD₀, hDnear⟩ := exists_smooth_frameModel_paths
  have he := eventually_all.2 (fun a : Fin 3 ↦
    ordinaryUnary_eventually_variable_firstIncidence_of_shearedPath J hJ₀ hJ hconv hCJ
      (fun t ↦ D t a) (hD a) (hDs a) (hD₀ a))
  obtain ⟨δ, hδ, hδBall⟩ := Metric.mem_nhds_iff.1 he
  let r := min ε (min η δ)
  have hr : 0 < r := lt_min hε (lt_min hη hδ)
  obtain ⟨t, ht, h, hbasins, hdistinct, hY⟩ := exists_models_with_pure_square_cube r hr
  have htη : |t| < η := by
    rw [abs_of_pos ht.1]
    exact ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htδ : t ∈ ball 0 δ := by
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos ht.1]
    exact ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcount := hδBall htδ
  have hchoice := hDnear t htη h
  refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, h, hbasins, hdistinct, ?_⟩
  intro a
  exact ⟨(hY a).1, (hY a).2, by simpa only [hchoice] using hcount a⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
