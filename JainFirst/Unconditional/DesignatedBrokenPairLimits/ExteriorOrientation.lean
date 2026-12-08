module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryPresentation
public import JainFirst.Unconditional.NativeStripConvergence.Centres
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts

/-! The two literal free slots in an exact presented unary limit are
oriented by the physical boundary labels. This also handles distinct
outer chords: coverage alone does not forbid swapping their names. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

private theorem no_inverse_unary_input_to_output
    {dseq : ℕ → PolygonDomain 1} {d : PolygonDomain 1} {r : ℕ → SphereAutomorphism}
    (hSide : ∀ (j : Fin 2) (p : ℝ × ℝ), p ∈ Floer.closedStrip →
      unaryFullStripChart d p ∈ d.side j →
      ∀ᶠ n in atTop, ((r n (unaryFullStripChart d p : OnePoint ℂ)).elim 0 id) ∈ (dseq n).side j)
    (hDomain : ∀ᶠ n in atTop, r n (unaryFullStripChart d (0,1/2) : OnePoint ℂ) ∈
      (fun z : ℂ ↦ (z : OnePoint ℂ)) '' (dseq n).surface) :
    ¬ Tendsto (fun n ↦ (r n).symm ((dseq n).puncture 1 : OnePoint ℂ)) atTop
      (𝓝 (d.puncture 0 : OnePoint ℂ)) := by
  intro hSwap
  let h n := levelMatrix (dseq n) d (r n)
  have hRead (j : Fin 2) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip)
      (hs : unaryFullStripChart d p ∈ d.side j) : ∀ᶠ n in atTop, ∃ x : ℝ,
      h n • ((stripExp p.1 p.2 : ℂ) : OnePoint ℂ) = ((x:ℂ):OnePoint ℂ) ∧
        (j = 0 → 0 < x) ∧ (j = 1 → x < 0) := by
    filter_upwards [hSide j p hp hs] with n hn
    let ζ := (r n (unaryFullStripChart d p : OnePoint ℂ)).elim 0 id
    have hfin : r n (unaryFullStripChart d p : OnePoint ℂ) = (ζ : OnePoint ℂ) := by
      cases hr : r n (unaryFullStripChart d p : OnePoint ℂ) with
      | infty =>
        exfalso
        have h0 : ζ = 0 := by simp only [ζ,hr]; rfl
        exact side_ne_zero _ j hn h0
      | coe z => simp only [ζ,hr]; rfl
    obtain ⟨x,hx,hx0,hx1⟩ := side_upper (dseq n) j hn
    refine ⟨x,?_ ,hx0,hx1⟩
    dsimp only [h]
    rw [levelMatrix_smul,upperGL_smul_stripExp _ hp,hfin,hx]
  have hHalf : ((0:ℝ),(1/2:ℝ)) ∈ Floer.closedStrip := by
    change (1/2:ℝ) ∈ Icc (0:ℝ) 1
    constructor <;> norm_num
  have hInterior : ∀ᶠ n in atTop, ∃ ζ : ℂ,
      h n • ((Complex.I:ℂ):OnePoint ℂ) = (ζ:OnePoint ℂ) ∧ 0 ≤ ζ.im := by
    filter_upwards [hDomain] with n hn
    obtain ⟨z,hz,hze⟩ := hn
    have hVal : h n • ((Complex.I:ℂ):OnePoint ℂ) =
        (upperGL (dseq n))⁻¹ • (z:OnePoint ℂ) := by
      dsimp only [h]
      rw [levelMatrix_smul,← stripExp_zero_half,upperGL_smul_stripExp _ hHalf,← hze]
    have hFin : ∃ ζ : ℂ, (upperGL (dseq n))⁻¹ • (z:OnePoint ℂ) = (ζ:OnePoint ℂ) := by
      cases hc : (upperGL (dseq n))⁻¹ • (z:OnePoint ℂ) with
      | infty =>
        exfalso
        rw [inv_smul_eq_iff,upperGL_smul_infty] at hc
        exact hz.2 ⟨0,(OnePoint.coe_injective hc).symm⟩
      | coe ζ => exact ⟨ζ,rfl⟩
    obtain ⟨ζ,hζ⟩ := hFin
    refine ⟨ζ,hVal.trans hζ,upperGL_im_nonneg (dseq n) ?_⟩
    rw [← hζ,smul_inv_smul]
    exact ⟨z,hz,rfl⟩
  have hFar := eventually_norm_gt_of_tendsto_infty (tendsto_levelMatrix_inv_zero_infty hSwap) 1
  have hp₁ : ((0:ℝ),(1:ℝ)) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have hp₂ : ((0:ℝ),(0:ℝ)) ∈ Floer.closedStrip := ⟨le_rfl,zero_le_one⟩
  have hp₃ : ((1:ℝ),(1:ℝ)) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have h₁ := hRead 0 (0,1) hp₁ (unaryFullStripChart_sides d 0).2
  have h₂ := hRead 1 (0,0) hp₂ (unaryFullStripChart_sides d 0).1
  have h₃ := hRead 0 (1,1) hp₃ (unaryFullStripChart_sides d 1).2
  obtain ⟨n,hn₁,hn₂,hn₃,hnI,hnFar⟩ := (h₁.and (h₂.and (h₃.and (hInterior.and hFar)))).exists
  obtain ⟨y₁,hy₁,hP,_⟩ := hn₁
  obtain ⟨y₂,hy₂,_,hN⟩ := hn₂
  obtain ⟨y₃,hy₃,_,_⟩ := hn₃
  obtain ⟨ζ,hζ,hζI⟩ := hnI
  have hExp : Real.exp (-Real.pi*1) < 1 := by
    have hh := Real.exp_lt_exp.2 (show -Real.pi*1 < 0 by linarith [Real.pi_pos])
    simpa only [Real.exp_zero] using hh
  refine not_far_zero (h := h n) (y₃ := y₃) (hP rfl) (hN rfl)
    hExp.ne (by linarith [Real.exp_pos (-Real.pi*1)]) ?_ ?_ ?_ hζ hζI hnFar
  · rw [← hy₁,stripExp_zero_one,Complex.ofReal_one]
  · rw [← hy₂,stripExp_zero_zero,Complex.ofReal_neg,Complex.ofReal_one]
  · rw [← hy₃,stripExp_one]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- For unequal physical labels, even when the source's full chords
are distinct, the actual two free slots cannot be interchanged. -/
theorem native_unary_exterior_of_distinct_labels
    (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (C : ∀ i,UnaryComponentPresentation a b (B.val.component i)) :
    output = (C 0).output ∧ (C (Fin.last B.val.edges)).input = input := by
  obtain ⟨hLink,hParent,_⟩ := native_unary_configurations_match h C
  obtain ⟨r,_,_,_,_,hDomain,_,⟨external,_,hExternal,hUnpaired,hPuncture,_⟩,hSide,_,_,_⟩ := h
  let d := (C 0).configuration.val.1
  have hSmooth (w : ℂ) (hw : w ∈ d.surface) : w ∈ smoothBuildingLocus D J B 0 := by
    refine ⟨?_,fun e p q he ↦ ?_⟩
    · rw [(C 0).exact_component]
      exact ⟨w,hw,rfl⟩
    · rw [hLink e] at he
      cases he
  have hTargetSide (j : Fin 2) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip)
      (hs : unaryFullStripChart d p ∈ d.side j) :
      ∀ᶠ n in atTop, (r 0 n (unaryFullStripChart d p : OnePoint ℂ)).elim 0 id ∈
        (u n).val.1.side j := by
    let w := unaryFullStripChart d p
    have hL : ({w} : Set ℂ) ⊆ smoothBuildingLocus D J B 0 :=
      singleton_subset_iff.2 (hSmooth w ((unaryFullStripChart_bijOn d).mapsTo hp))
    have hMem (z : ℂ) (hz : z ∈ ({w} : Set ℂ)) :
        (z:OnePoint ℂ) ∈ (B.val.component 0).side D J (FloerGeometry.sideLabels ![a,b] j) := by
      rw [mem_singleton_iff.mp hz,(C 0).exact_component]
      exact ⟨w,⟨j,rfl,hs⟩,rfl⟩
    filter_upwards [hSide 0 (FloerGeometry.sideLabels ![a,b] j) {w} isCompact_singleton hL hMem] with n hn
    obtain ⟨j',hj',hm⟩ := hn w (mem_singleton _)
    obtain rfl := sideLabels_injective_of_ne hab hj'
    exact hm
  have hTargetDomain : ∀ᶠ n in atTop, r 0 n (unaryFullStripChart d (0,1/2):OnePoint ℂ) ∈
      (fun z : ℂ ↦ (z:OnePoint ℂ)) '' (u n).val.1.surface := by
    let w := unaryFullStripChart d (0,1/2)
    have hHalf : ((0:ℝ),(1/2:ℝ)) ∈ Floer.closedStrip := by
      change (1/2:ℝ) ∈ Icc (0:ℝ) 1
      constructor <;> norm_num
    have hL : ({w} : Set ℂ) ⊆ smoothBuildingLocus D J B 0 :=
      singleton_subset_iff.2 (hSmooth _ ((unaryFullStripChart_bijOn d).mapsTo hHalf))
    exact (hDomain 0 {w} isCompact_singleton hL).mono fun n hn ↦ hn w (mem_singleton _)
  have hRoot : ((B.val.component 0).ends D J)[0]? = some (C 0).output.val := by
    rw [(C 0).ends]
    rfl
  have hLast : ((B.val.component (Fin.last B.val.edges)).ends D J)[1]? =
      some (C (Fin.last B.val.edges)).input.val := by
    rw [(C (Fin.last B.val.edges)).ends]
    rfl
  obtain ⟨i,hi⟩ := hUnpaired 0 0 _ hRoot (by
    intro e k l he
    have hh := he.symm.trans (hLink e)
    injection hh with hk hl
    exact ⟨fun hP ↦ Nat.one_ne_zero (hk.symm.trans hP.2),fun hP ↦ Fin.succ_ne_zero e hP.1⟩)
  obtain ⟨j,hj⟩ := hUnpaired (Fin.last B.val.edges) 1 _ hLast (by
    intro e k l he
    have hh := he.symm.trans (hLink e)
    injection hh with hk hl
    refine ⟨fun hP ↦ ?_,fun hP ↦ Nat.zero_ne_one (hl.symm.trans hP.2)⟩
    rw [hParent e] at hP
    exact (Fin.castSucc_lt_last e).ne hP.1)
  have hi₀ : i = 0 := by
    by_contra hNZ
    have hi₁ : i = 1 := by
      fin_cases i
      · exact (hNZ rfl).elim
      · rfl
    subst i
    have hPt : (B.val.component 0).endPoint D J 0 = some (d.puncture 0 : OnePoint ℂ) := by
      rw [(C 0).exact_component]
      rfl
    have hSwap := hPuncture 1 (d.puncture 0 : OnePoint ℂ) (by rw [hi]; exact hPt)
    have hImpossible := no_inverse_unary_input_to_output (r := r 0)
      hTargetSide hTargetDomain
    apply hImpossible
    simpa only [hi] using hSwap
  subst i
  have hj₁ : j = 1 := by
    fin_cases j
    · have hJ0 : external 0 = (Fin.last B.val.edges,1) := hj
      exact False.elim (Nat.zero_ne_one (congrArg Prod.snd (hi.symm.trans hJ0)))
    · rfl
  subst j
  have he := hExternal 0
  rw [hi,hRoot] at he
  have hF := hExternal 1
  rw [hj,hLast] at hF
  exact ⟨Subtype.ext (Option.some_inj.1 he).symm,Subtype.ext (Option.some_inj.1 hF)⟩

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_exterior_of_distinct_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_exterior_of_distinct_labels
