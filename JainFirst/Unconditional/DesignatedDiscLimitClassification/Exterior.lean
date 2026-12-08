module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RawPresentation
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.ProtectedEndOrientation
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.MainForest
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.NativeNullaryExclusion

/-! The exact exterior chord orientation for the actual principal strip
spine of a bubbled limit. We avoid literal node flags with one fixed
longitudinal translation when choosing the four original test points. -/

@[expose] public noncomputable section

open Complex Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4150000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- The source's original full exterior paths coincide with the
unconsumed outgoing and incoming slots of the actual unary spine. -/
theorem native_bubbled_exterior_full_chords
    (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (first last : Fin (B.val.edges+1))
    (C₀ : NativeRawUnaryMain a b (B.val.component first))
    (C₁ : NativeRawUnaryMain a b (B.val.component last))
    (hBreak : ∀ e ∈ breakingEdges B.val,B.val.link e = .breaking 1 0)
    (hFirst : ∀ e ∈ breakingEdges B.val,e.succ ≠ first)
    (hLast : ∀ e ∈ breakingEdges B.val,B.val.parent e ≠ last) :
    output = C₀.output ∧ C₁.input = input := by
  obtain ⟨r,_,_,_,_,hDomain,_,⟨external,_,hExternal,hUnpaired,hPuncture,_⟩,hSide,_,_,_⟩ := h
  let d := C₀.domain
  let nodes := building_node_flags B first
  let shadow : Set ℝ := (Prod.fst ∘ invFunOn (unaryFullStripChart d) Floer.closedStrip) '' nodes
  have hShadow : shadow.Finite := (building_node_flags_finite B first).image _
  obtain ⟨s,hsClean⟩ := (hShadow.union (hShadow.image (· - (1:ℝ)))).exists_notMem
  have hs₀ : s ∉ shadow := fun hs ↦ hsClean (Or.inl hs)
  have hs₁ : s + 1 ∉ shadow := fun hs ↦ hsClean (Or.inr ⟨s+1,hs,by ring⟩)
  have hSmooth (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip) (hClean : p.1 ∉ shadow) :
      unaryFullStripChart d p ∈ smoothBuildingLocus D J B first := by
    have hAvoid : unaryFullStripChart d p ∉ nodes := by
      intro hn
      apply hClean
      refine ⟨_,hn,?_⟩
      change (invFunOn (unaryFullStripChart d) Floer.closedStrip (unaryFullStripChart d p)).1 = p.1
      rw [(unaryFullStripChart_bijOn d).injOn.leftInvOn_invFunOn hp]
    refine ⟨?_,fun e p q he ↦ ⟨?_,?_⟩⟩
    · rw [C₀.actual]
      exact ⟨_,(unaryFullStripChart_bijOn d).mapsTo hp,rfl⟩
    · exact fun h₀ h₁ ↦ hAvoid ⟨e,p,q,he,Or.inl ⟨h₀,h₁⟩⟩
    · exact fun h₀ h₁ ↦ hAvoid ⟨e,p,q,he,Or.inr ⟨h₀,h₁⟩⟩
  let q (m : ℕ) : SphereAutomorphism := (levelGauge d d s).trans (r first m)
  have hShift (m : ℕ) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip) :
      q m (unaryFullStripChart d p : OnePoint ℂ) =
        r first m (unaryFullStripChart d (p.1+s,p.2) : OnePoint ℂ) := by
    change r first m (levelGauge d d s (unaryFullStripChart d p : OnePoint ℂ)) = _
    rw [levelGauge_chart d d s hp]
  have hS (j : Fin 2) (p : ℝ × ℝ) (hp : p ∈ Floer.closedStrip)
      (hs : unaryFullStripChart d (p.1+s,p.2) ∈ d.side j) (hclean : p.1+s ∉ shadow) :
      ∀ᶠ m in atTop, ((q m) (unaryFullStripChart d p : OnePoint ℂ)).elim 0 id ∈
        (u m).val.1.side j := by
    let w := unaryFullStripChart d (p.1+s,p.2)
    have hL : ({w} : Set ℂ) ⊆ smoothBuildingLocus D J B first :=
      singleton_subset_iff.2 (hSmooth _ (show (p.1+s,p.2) ∈ Floer.closedStrip from hp) hclean)
    have hMem (z : ℂ) (hz : z ∈ ({w} : Set ℂ)) :
        (z:OnePoint ℂ) ∈ (B.val.component first).side D J (FloerGeometry.sideLabels ![a,b] j) := by
      rw [mem_singleton_iff.mp hz,C₀.actual]
      exact ⟨w,⟨j,rfl,hs⟩,rfl⟩
    filter_upwards [hSide first (FloerGeometry.sideLabels ![a,b] j) {w}
      isCompact_singleton hL hMem] with m hm
    obtain ⟨k,hk,hr⟩ := hm w (mem_singleton _)
    obtain rfl := sideLabels_injective_of_ne hab hk
    rw [hShift m p hp]
    exact hr
  have hp₀ : ((0:ℝ),0) ∈ Floer.closedStrip := ⟨le_rfl,zero_le_one⟩
  have hp₁ : ((0:ℝ),1) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have hp₂ : ((1:ℝ),1) ∈ Floer.closedStrip := ⟨zero_le_one,le_rfl⟩
  have h₀ := hS 1 (0,0) hp₀ (by simpa only [zero_add] using (unaryFullStripChart_sides d s).1)
    (by simpa only [zero_add] using hs₀)
  have h₁ := hS 0 (0,1) hp₁ (by simpa only [zero_add] using (unaryFullStripChart_sides d s).2)
    (by simpa only [zero_add] using hs₀)
  have h₂ := hS 0 (1,1) hp₂ (by simpa only [add_comm] using (unaryFullStripChart_sides d (s+1)).2)
    (by simpa only [add_comm] using hs₁)
  have hHalf : ((0:ℝ),(1/2:ℝ)) ∈ Floer.closedStrip := by
    change (1/2:ℝ) ∈ Icc (0:ℝ) 1
    constructor <;> norm_num
  have hDom : ∀ᶠ m in atTop, q m (unaryFullStripChart d (0,1/2) : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface := by
    let w := unaryFullStripChart d (s,1/2)
    have hL : ({w} : Set ℂ) ⊆ smoothBuildingLocus D J B first :=
      singleton_subset_iff.2 (hSmooth (s,1/2) (show (s,(1/2:ℝ)) ∈ Floer.closedStrip from hHalf) hs₀)
    filter_upwards [hDomain first {w} isCompact_singleton hL] with m hm
    rw [hShift m (0,1/2) hHalf]
    simpa only [zero_add] using hm w (mem_singleton _)
  have hOut : ((B.val.component first).ends D J)[0]? = some C₀.output.val := by
    rw [C₀.ends]
    rfl
  have hIn : ((B.val.component last).ends D J)[1]? = some C₁.input.val := by
    rw [C₁.ends]
    rfl
  obtain ⟨i,hi⟩ := hUnpaired first 0 _ hOut (by
    intro e k l he
    have hr : e ∈ breakingEdges B.val := (mem_breakingEdges B.val e).2 ⟨_,_,he⟩
    have hk := BuildingLink.breaking.inj (he.symm.trans (hBreak e hr))
    exact ⟨fun hP ↦ Nat.one_ne_zero (hk.1.symm.trans hP.2),fun hC ↦ hFirst e hr hC.1⟩)
  obtain ⟨j,hj⟩ := hUnpaired last 1 _ hIn (by
    intro e k l he
    have hr : e ∈ breakingEdges B.val := (mem_breakingEdges B.val e).2 ⟨_,_,he⟩
    have hk := BuildingLink.breaking.inj (he.symm.trans (hBreak e hr))
    exact ⟨fun hP ↦ hLast e hr hP.1,fun hC ↦ Nat.zero_ne_one (hk.2.symm.trans hC.2)⟩)
  have hi' : i = 0 := by
    by_contra hNZ
    have hi₁ : i = 1 := by fin_cases i <;> simp_all
    subst i
    have hPt : (B.val.component first).endPoint D J 0 = some (d.puncture 0 : OnePoint ℂ) := by
      rw [C₀.actual]
      rfl
    have hSwap := hPuncture 1 (d.puncture 0 : OnePoint ℂ) (by rw [hi]; exact hPt)
    rw [hi] at hSwap
    have hContr := protected_samples_no_swapped_input (r := q) h₀ h₁ h₂ hDom
    apply hContr
    have hComposed := ((levelGauge d d s).symm.continuous.tendsto (d.puncture 0 : OnePoint ℂ)).comp hSwap
    change Tendsto (fun n ↦ (levelGauge d d s).symm
      ((r first n).symm ((u n).val.1.puncture 1 : OnePoint ℂ))) atTop
      (𝓝 (d.puncture 0 : OnePoint ℂ))
    simpa only [Function.comp_def,levelGauge_symm_puncture] using hComposed
  subst i
  have hj' : j = 1 := by
    fin_cases j
    · have hJ0 : external 0 = (last,1) := hj
      exact False.elim (Nat.zero_ne_one (congrArg Prod.snd (hi.symm.trans hJ0)))
    · rfl
  subst j
  have he := hExternal 0
  rw [hi,hOut] at he
  have hF := hExternal 1
  rw [hj,hIn] at hF
  exact ⟨Subtype.ext (Option.some_inj.1 he).symm,Subtype.ext (Option.some_inj.1 hF)⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_exterior_full_chords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_exterior_full_chords
