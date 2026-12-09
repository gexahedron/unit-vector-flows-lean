module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinarySelectedFirstIncidence
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryMorseFramePaths
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryPureY

/-! The same three actual near-identity ordinary Morse models support
the first incidence and both classical products in every cyclic order. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open MorseCarriers OrdinaryMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Choose one arbitrarily close actual three-model tuple. All three
first counts use their own minimum and the same tuple as the two
classical Y counts and the boundary minimum-basin conditions. -/
theorem exists_common_models_with_firstIncidence (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, ∃ h : IndependentFrames t,
      CommonMinimumBasins (frameModels t h) ∧
      Function.Injective (fun a ↦ cupInputPoint (frameModels t h a) 0) ∧
      ∀ a : Fin 3,
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 1 2) = 1 ∧
        Nat.card (PureY (frameModels t h) a (a + 1) (a + 2) 1 2 3) = 1 ∧
        ∀ B, (Nat.card (FirstClassFibre triangleProductStructure (frameModels t h a) B) : ZMod 2) =
          (TopCat.of TrineLevel).singularKronecker (ZMod 2) 1 Pearl.triangleDegreeOne
            (triangleClasswiseSecondEvaluationCycle (cupInputPoint (frameModels t h a) 0) B) := by
  obtain ⟨η, hη, D, hD, hDs, hD₀, hDnear⟩ := exists_smooth_frameModel_paths
  have he := eventually_all.2 (fun a : Fin 3 ↦
    ordinaryUnary_eventually_firstIncidence_of_shearedPath (fun t ↦ D t a) (hD a) (hDs a) (hD₀ a))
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
