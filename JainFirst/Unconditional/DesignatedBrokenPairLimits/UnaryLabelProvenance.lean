module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryTimeArc
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryTimeUniformDifferential
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.UnaryPresentation
public import JainFirst.Floer.UnaryStripSides
public import JainFirst.Unconditional.Extraction.UnaryStability
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.Extraction.UnaryStability

/-! Actual side labels of the given two-ended main levels. The
geometric order is read from the native equation; labels are not inferred
from coincident submanifold sets or from the name of an end. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- Exact ordered two labels of a literal unary component in the
given original equation convergence with no ordinary nodal flags. -/
theorem native_unary_labels_of_equation
    (A : StripData form) (hU : UnaryMarkedStripData D)
    (hA : ∀ a' b',D.pairData a' b' = A)
    (x₀ : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x₀) = c)
    {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hLink : ∀ e,B.val.link e = .breaking 1 0)
    (i : Fin (B.val.edges+1))
    {Y : Fin 2 → O} {y : ∀ j : Fin 1,D.Generators (Y j.castSucc) (Y j.succ)}
    {z : D.Generators (Y 0) (Y (Fin.last 1))} {d : PolygonDomain 1}
    {f : FilledPolygon (D.expand 1 Y d) (L ∘ FloerGeometry.sideLabels Y) (D.endPaths Y y z)}
    (hi : B.val.component i = .main 1 Y y z d f) :
    Y = ![a,b] := by
  have hData (X : Fin 2 → O) (e : PolygonDomain 1) :
      D.polygonData 1 X e = polygonData A e := by
    have he : X = ![X 0,X 1] := by
      funext j
      fin_cases j <;> rfl
    conv_lhs => rw [he]
    rw [unaryStripData_of_marked hU (X 0) (X 1) e,hA]
  obtain ⟨r,_,_,_,_,hDom,_,_,hSide,hEq,_,_⟩ := h
  let arc (t : ℝ) := unaryFullStripChart d (0,t)
  let K : Set ℂ := arc '' Icc 0 1
  have hArc : ContinuousOn arc (Icc 0 1) :=
    (unaryFullStripChart_contDiffOn d).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ht)
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hArc
  have hLoc : K ⊆ smoothBuildingLocus D J B i := by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · rw [hi]
      exact ⟨arc t,(unaryFullStripChart_bijOn d).mapsTo (show (0,t) ∈ closedStrip from ht),rfl⟩
    · intro e p q he
      rw [hLink e] at he
      cases he
  have he := hEq i
  rw [hi] at he
  change EquationConverges
    (fun m ↦ NativeInterface.oneForm (D.polygonData 1 ![a,b] (u m).val.1))
    (fun m q x ↦ ((D.polygonData 1 ![a,b] (u m).val.1).complexStructure q).toEndomorphism x)
    (NativeInterface.oneForm (D.polygonData 1 Y d))
    (fun q x ↦ ((D.polygonData 1 Y d).complexStructure q).toEndomorphism x)
    (r i) (smoothBuildingLocus D J B i) at he
  simp only [hData] at he
  have hm := hDom i K hK hLoc
  have dOne := unary_pulledTime_differential_uniform A (fun m ↦ (u m).val.1) d
    he hK hLoc hm x₀ hc hH (show (1 : ℂ) ∈ ({1,Complex.I} : Set ℂ) by simp)
  have dI := unary_pulledTime_differential_uniform A (fun m ↦ (u m).val.1) d
    he hK hLoc hm x₀ hc hH (show Complex.I ∈ ({1,Complex.I} : Set ℂ) by simp)
  have hOrd := unary_pulledTime_lt_endpoints (fun m ↦ (u m).val.1) d (r i) 0
    (K := K) (fun _ ht ↦ mem_image_of_mem arc ht) hm dOne dI
  have hs (j : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) (hSide' : arc t ∈ d.side j) :
      ∀ᶠ m in atTop,∃ k : Fin 2,
        FloerGeometry.sideLabels (![a,b] : Fin 2 → O) k = FloerGeometry.sideLabels Y j ∧
        affineRead (r i m) (arc t) ∈ (u m).val.1.side k := by
    have hx := hSide i (FloerGeometry.sideLabels Y j) {arc t} isCompact_singleton
      (singleton_subset_iff.mpr (hLoc (mem_image_of_mem arc ht))) (by
        intro q hq
        rw [mem_singleton_iff.mp hq,hi]
        exact ⟨arc t,⟨j,rfl,hSide'⟩,rfl⟩)
    exact hx.mono fun m hm' ↦ hm' (arc t) (mem_singleton _)
  have hlo := hs 1 0 (by norm_num) (unaryFullStripChart_sides d 0).1
  have hhi := hs 0 1 (by norm_num) (unaryFullStripChart_sides d 0).2
  apply (eventually_const (f := (atTop : Filter ℕ))).mp
  filter_upwards [hOrd,hlo,hhi] with m hb' h₀ h₁
  obtain ⟨k₀,hl₀,h₀⟩ := h₀
  obtain ⟨k₁,hl₁,h₁⟩ := h₁
  change unaryTime (u m).val.1 (affineRead (r i m) (arc 0)) <
    unaryTime (u m).val.1 (affineRead (r i m) (arc 1)) at hb'
  fin_cases k₀ <;> fin_cases k₁
  · rw [unaryTime_onSide_zero _ h₀,unaryTime_onSide_zero _ h₁] at hb'
    exact (lt_irrefl _ hb').elim
  · rw [unaryTime_onSide_zero _ h₀,unaryTime_onSide_one _ h₁] at hb'
    norm_num at hb'
  · funext j
    fin_cases j
    · exact hl₀.symm
    · exact hl₁.symm
  · rw [unaryTime_onSide_one _ h₀,unaryTime_onSide_one _ h₁] at hb'
    exact (lt_irrefl _ hb').elim

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_labels_of_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_unary_labels_of_equation
