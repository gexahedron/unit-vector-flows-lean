module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryHilbertStructures
public import JainFirst.PaperFaithful.Pearl2.TrineVariableOrdinaryCommonFirst
public import JainFirst.PaperFaithful.Pearl2.OrdinarySmoothStructurePath

/-! One open Hilbert parameter ball retains the full first-incidence
calculation on the same actual ordinary three-model Morse tuple. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Projectivization Set TauCeti Topology
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open Incidence MorseCarriers OrdinaryMorse

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 4800000

local notation "Λ" => HilbertParameters
local notation "V" => TrineComplexCoordinates
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)
local notation "JFamily" =>
  ContMDiffAlmostComplexStructureFamily triangleModel TrineProduct 𝓘(ℝ, Λ) Λ ⊤

/-- On one neighbourhood of the product parameter, the same literal
ordinary Morse models have both classical product counts and all classwise
first counts on every frozen target structure in that neighbourhood. -/
theorem exists_common_models_firstIncidence_ball (F : JFamily)
    (hF₀ : F.freezeSmooth 0 = triangleProductStructure)
    (hF : ∀ a, trineProductForm.Tames (F.freezeSmooth a))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, ∃ h : IndependentFrames t, ∃ δ > 0,
      CommonMinimumBasins (frameModels t h) ∧
      Function.Injective (fun a ↦ cupInputPoint (frameModels t h a) 0) ∧
      ∀ a : Fin 3,
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 1 2) = 1 ∧
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 2 3) = 1 ∧
        ∀ v ∈ ball (0 : Λ) δ, ∀ B,
          (Nat.card (FirstClassFibre (F.freezeSmooth v) (frameModels t h a) B) : ZMod 2) =
            (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
              (triangleClasswiseSecondEvaluationCycle (cupInputPoint (frameModels t h a) 0) B) := by
  let T := Λ × ℝ
  let J (q : T) := F.freezeSmooth q.1
  have hconv (s : ℕ → T) (hs : Tendsto s atTop (𝓝 0)) :
      StructuresConverge (J ∘ s) triangleProductStructure := by
    have hfst : Tendsto ((Prod.fst : T → Λ) ∘ s) atTop (𝓝 (0 : Λ)) :=
      ((continuous_fst.continuousAt (x := (0 : T))).tendsto.comp hs)
    have h : StructuresConverge (J ∘ s) (F.freezeSmooth (0 : Λ)) :=
      structuresConverge_of_smooth_frozen_path F hfst
    rwa [hF₀] at h
  have hCJ (i : Fin 3) : ContDiff ℝ 1 (fun q : T × V ↦
      (J q.1).chartPushforward (axialAffineChart i).toOpenPartialHomeomorph q.2) := by
    have h := contDiffOn_chartPushforward_frozen_path F (axialAffineChart i)
    rw [axialAffineChart_target, univ_prod_univ] at h
    exact ((contDiffOn_univ.1 h).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨η, hη, D, hD, hDs, hD₀, hDnear⟩ := exists_smooth_frameModel_paths
  let read (x : T × P) : ℝ × P := (x.1.2, x.2)
  have hread : ContMDiff (𝓘(ℝ, T).prod Iₚ) (𝓘(ℝ).prod Iₚ) ∞ read := by
    have hs : ContMDiff 𝓘(ℝ, T) 𝓘(ℝ) ∞ (Prod.snd : T → ℝ) :=
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : T → ℝ)).contMDiff
    exact (hs.comp contMDiff_fst).prodMk contMDiff_snd
  have hnear := eventually_all.2 (fun a : Fin 3 ↦
    ordinaryUnary_eventually_variable_firstIncidence_of_shearedPath J hF₀ (fun q ↦ hF q.1)
      hconv hCJ (fun q ↦ D q.2 a) ((hD a).comp hread) ((hDs a).comp hread) (hD₀ a))
  obtain ⟨δ, hδ, hδBall⟩ := Metric.mem_nhds_iff.1 hnear
  let r := min ε (min η δ)
  have hr : 0 < r := lt_min hε (lt_min hη hδ)
  obtain ⟨t, ht, h, hbasins, hdistinct, hY⟩ := exists_models_with_pure_square_cube r hr
  have htη : |t| < η := by
    rw [abs_of_pos ht.1]
    exact ht.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htδ : dist t 0 < δ := by
    rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
    exact ht.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hchoice := hDnear t htη h
  refine ⟨t, ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, h, δ, hδ, hbasins, hdistinct, ?_⟩
  intro a
  refine ⟨(hY a).1, (hY a).2, ?_⟩
  intro v hv B
  have hv' : (v, t) ∈ ball (0 : T) δ := by
    rw [mem_ball]
    change max (dist v 0) (dist t 0) < δ
    exact max_lt_iff.2 ⟨mem_ball.1 hv, htδ⟩
  have hcount := hδBall hv' a B
  simpa only [J, hchoice] using hcount

/-- An actual compatible smooth target family and one actual nearby
three-model tuple whose ordinary first-incidence coefficients agree with
the classwise sweep on an entire open parameter ball. -/
theorem exists_trineOrdinaryHilbert_firstIncidence (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : TopologicalSpace.Compacts (ℝ × (Fin 3 → Vec3))) (r : ℝ) (F : JFamily),
      ({0} : Set ℝ) ×ˢ range trineAmbientInclusion ⊆ interior (K : Set (ℝ × (Fin 3 → Vec3))) ∧
      0 < r ∧ F.freezeSmooth 0 = triangleProductStructure ∧
      (∀ v, trineProductForm.Compatible (F.freezeSmooth v)) ∧
      (∀ v x, let C := trineTargetCayleyDirection K ((OpenPartialHomeomorph.univBall (0 : Λ) r) v) x
        C.toLinearMap ∈ (isSymplectic_trineProductForm.isNondegenerate.symplecticFormAt x).compatibleCayleyBall
          (triangleProductStructure.almostComplexStructureAt x) ∧
        (F.freezeSmooth v).toEndomorphism x = triangleProductStructure.toEndomorphism x * (1 + C) *
          Ring.inverse (1 - C)) ∧
      ∃ t ∈ Ioo 0 ε, ∃ h : IndependentFrames t, ∃ δ > 0,
        CommonMinimumBasins (frameModels t h) ∧
        Function.Injective (fun a ↦ cupInputPoint (frameModels t h a) 0) ∧
        ∀ a : Fin 3,
          Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 1 2) = 1 ∧
          Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 2 3) = 1 ∧
          ∀ v ∈ ball (0 : Λ) δ, ∀ B,
            (Nat.card (FirstClassFibre (F.freezeSmooth v) (frameModels t h a) B) : ZMod 2) =
              (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
                (triangleClasswiseSecondEvaluationCycle (cupInputPoint (frameModels t h a) 0) B) := by
  obtain ⟨K, r, F, hK, hr, hF₀, hF, hread⟩ := exists_trineOrdinaryHilbertStructures
  exact ⟨K, r, F, hK, hr, hF₀, hF, hread,
    exists_common_models_firstIncidence_ball F hF₀ (fun v ↦ (hF v).tames) ε hε⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
