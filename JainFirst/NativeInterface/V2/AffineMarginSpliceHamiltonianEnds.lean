module

public import JainFirst.NativeInterface.V2.AffineFibreExclusiveHamiltonian
public import JainFirst.NativeInterface.V2.AffineTreeMarginExclusiveGerms
public import JainFirst.Floer.AffineMarginHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin

/-! The additive Hamiltonian of an actual affine splice has all the prescribed inherited ends. -/

open Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {F H M O : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The literal additive root-child-neck form has exact end coefficients on
pairwise disjoint entire collars, each in its exclusive splice region. -/
theorem marginSewnHamiltonianForm_inheritedEnds (T : DomainTree O) (hT : T.Valid)
    (a : Fin T.edges) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (R : ∀ v, AffineEndRadii (T.domain v) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v)))
    (P : O × O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hRoot : outerRadius (T.domain (T.parent a)) (T.slot a) r +
      innerRadius (T.domain (T.parent a)) (T.slot a) r ≤ (R (T.parent a)).input (T.slot a))
    (hChild : ∀ j, 2 * (R a.succ).input j ≤ childInputMargin (T.domain (T.parent a)) (T.domain a.succ)
      (T.slot a) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ))) :
    let A := T.singleAffineContraction hT a r hr (hr'.trans (by norm_num))
    let C := T.singleAffineMarginCutFamily hT a r hr hr'
    let w := A.contraction.vertex (T.parent a)
    let K := marginSewnHamiltonianForm (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
      ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ)) r hr (R (T.parent a)) (R a.succ)
      (P ∘ T.punctureLabels (T.parent a)) (P ∘ T.punctureLabels a.succ) J hJ
    ∃ B : ∀ j, AffineFibreEnd C w j,
      (Pairwise fun i j ↦ Disjoint ((B i).chart.toFun '' endHalfStrip (decide (i = 0)))
        ((B j).chart.toFun '' endHalfStrip (decide (j = 0)))) ∧
      ∀ j,
        let U := endHalfStrip (decide (j = 0))
        (⟨(B j).vertex, (B j).index⟩ : Σ v : Fin (T.edges + 1), Fin (T.arity v + 1)) =
          A.originalPuncture w j ∧
        ((B j).chart.toFun '' U ⊆ C.exclusiveImage (B j).vertex) ∧
        ∀ q ∈ U, ∀ x v₀, K ((B j).chart.toFun q) x (fderivWithin ℝ (B j).chart.toFun U q v₀) =
          v₀.2 * (P (A.contraction.tree.punctureLabels w j)).hamiltonian (q.2, x) := by
  let A := singleAt T hT a r hr hr'
  let C := T.singleAffineMarginCutFamily hT a r hr hr'
  let w := A.contraction.vertex (T.parent a)
  let Q (v : Fin (T.edges + 1)) := P ∘ T.punctureLabels v
  let D (v : Fin (T.edges + 1)) := (R v).polygonData (Q v) J hJ
  let K := marginSewnHamiltonianForm (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
    (childArity_pos hT a) r hr (R (T.parent a)) (R a.succ) (Q (T.parent a)) (Q a.succ) J hJ
  have hPair : Q a.succ 0 = Q (T.parent a) (T.slot a).succ :=
    congrArg P (nodalInput_labels hT a).symm
  apply C.exists_prescribedCollars_of_pullback (singleAffineMarginCutFamily_exclusiveInputGerms T hT a r hr hr')
    (singleAffineMarginCutFamily_exclusiveOutputGerms T hT a r hr hr') w D (fun l ↦ (P l).hamiltonian) K
  · rintro ⟨v, hv⟩ z hz x v₀
    dsimp only at hz ⊢
    change contractVertex hT a v = contractVertex hT a (T.parent a) at hv
    rcases (contractVertex_eq_iff hT a _ _).mp hv with he | ⟨_, he⟩ | ⟨he, _⟩
    · subst v
      change K ((sewnGauge hT a r hr (T.parent a)).toFun z) x
        (fderivWithin ℝ (sewnGauge hT a r hr (T.parent a)).toFun closedDisc z v₀) = _
      rw [singleAffineMarginCutFamily_region_parent T hT a r hr hr'] at hz
      rw [sewnGauge, ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
      exact marginSewnHamiltonianForm_root _ _ _ _ _ _ hr' _ _ _ _ J hJ hPair hChild hz x v₀
    · exact ((hT.2.1 a).ne he).elim
    · subst v
      change K ((sewnGauge hT a r hr a.succ).toFun z) x
        (fderivWithin ℝ (sewnGauge hT a r hr a.succ).toFun closedDisc z v₀) = _
      rw [singleAffineMarginCutFamily_region_child T hT a r hr hr'] at hz
      rw [sewnGauge, ite_eq_left rfl]
      exact marginSewnHamiltonianForm_child _ _ _ _ _ _ _ _ _ _ J hJ hRoot hz x v₀
  · intro v i
    dsimp only
    intro q hq x v₀
    exact (R v).polygonData_matchesEnds (Q v) J hJ i hq x v₀

private theorem nonempty_affineEndRadii {n : ℕ} (d : Domain n) (hn : 1 ≤ n) :
    Nonempty (AffineEndRadii d hn) := by
  obtain ⟨R, _⟩ := AffineEndRadii.exists_between d hn (fun _ ↦ 0) (fun _ ↦ le_rfl)
    (fun i j hij ↦ by
      simp only [mul_zero, add_zero, norm_pos_iff, sub_ne_zero]
      exact Complex.ofReal_injective.ne ((coordinate_strictMono d).injective.ne hij)) 1 (by norm_num)
  exact ⟨R⟩

/-- A fixed choice of actual radii works for every sufficiently small positive splice scale. -/
theorem exists_affineMarginSpliceRadii (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges) :
    ∃ ε > (0 : ℝ), ∃ R : ∀ v, AffineEndRadii (T.domain v) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v)),
      ∀ r, 0 < r → r < ε →
        r < 1 / 4 ∧
        (outerRadius (T.domain (T.parent a)) (T.slot a) r + innerRadius (T.domain (T.parent a)) (T.slot a) r ≤
          (R (T.parent a)).input (T.slot a)) ∧
        ∀ j, 2 * (R a.succ).input j ≤ childInputMargin (T.domain (T.parent a)) (T.domain a.succ)
          (T.slot a) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ)) := by
  classical
  let d := T.domain (T.parent a)
  let e := T.domain a.succ
  let i := T.slot a
  let hv (v : Fin (T.edges + 1)) := (by decide : (1 : ℕ) ≤ 2).trans (hT.1 v)
  let g := inputGap d i
  let P := coordinatePadding (finiteCoordinate d) i
  have hg : 0 < g := inputGap_pos d i
  have hP : 0 < P := by
    rw [show P = padding d i from coordinatePadding_finite d i]
    exact padding_pos d i
  obtain ⟨R, S, hR, hS⟩ := exists_affineEndRadii_for_margin d e i (hv (T.parent a)) (hv a.succ)
  let B (v : Fin (T.edges + 1)) : AffineEndRadii (T.domain v) (hv v) :=
    if h : T.parent a = v then h ▸ R
    else if h : a.succ = v then h ▸ S
    else Classical.choice (nonempty_affineEndRadii (T.domain v) (hv v))
  have hBR : B (T.parent a) = R := by simp only [B, dite_eq_left rfl]
  have hBS : B a.succ = S := by simp [B, (hT.2.1 a).ne]
  let ε := min (1 / 4) (P / (6 * g))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hP (mul_pos (by norm_num) hg))
  refine ⟨ε, hε, B, fun r _ hr ↦ ⟨hr.trans_le (min_le_left _ _), ?_, ?_⟩⟩
  · have hs : r * (6 * g) < P :=
      (lt_div_iff₀ (mul_pos (by norm_num) hg)).mp (hr.trans_le (min_le_right _ _))
    change outerRadius d i r + innerRadius d i r ≤ (B (T.parent a)).input i
    rw [hBR, outerRadius, innerRadius, ← coordinatePadding_finite]
    change r * g + P + r * g ≤ R.input i
    exact (show r * g + P + r * g ≤ 4 * P / 3 by nlinarith).trans hR
  · rw [hBS]
    exact hS

end JainFirst.NativeInterface.V2.DomainTree

