module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.OrbitGauge
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripConversion
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.OrbitGauge
import all JainFirst.Floer.UnaryStripPerturbations
import JainFirst.StripCompactnessHamiltonianEnergy

/-! A stationary strip is not a stable *unmarked* main component.
The underlying chord can be nonconstant in its time coordinate. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7100000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- Read the actual native strip before imposing positivity. -/
theorem original_raw_unary_strip (hD : UnaryMarkedStripData D)
    {input output : D.Generators a b} (d : PolygonDomain 1)
    (u : FilledPolygon (D.expand 1 ![a,b] d) (L ∘ FloerGeometry.sideLabels ![a,b])
      (D.endPaths ![a,b] (unaryInputs D a b input) output)) :
    ∃ v : Floer.Strip (D.pairData a b) input output, v.energy = u.solution.energy ∧
      EqOn (stripMap v.map) (u.solution.toFun ∘ unaryFullStripChart d) closedStrip := by
  let s : UnaryData (form := form) (O := O) d := (unaryMarkedData D ![a,b] d,
    (FloerGeometry.sideLabels ![a,b],D.endPaths ![a,b] (unaryInputs D a b input) output))
  let Q := polygonData (D.pairData a b) d
  let s' : UnaryData (form := form) (O := O) d :=
    (⟨Q,explicitPolygonExpansion Q⟩,(![b,a],unaryEndPaths input output))
  have hs : s = s' := Prod.ext (hD a b d)
    (Prod.ext (unary_sideLabels_eq a b) (unary_endPaths_eq D a b input output))
  let U : unaryFilledCarrier L s := u
  let V := cast (congrArg (unaryFilledCarrier L) hs) U
  obtain ⟨_,hf,he,_⟩ := unaryFilledCarrier_cast L hs U
  obtain ⟨v,_,hv,_,hRead⟩ := exists_normalizedActualUnaryStrip D a b d V
  change V.solution.toFun = u.solution.toFun at hf
  change V.solution.energy = u.solution.energy at he
  rw [hf] at hRead
  exact ⟨v,hv.trans he,hRead⟩

/-- The given marked equation and map carry an injective real family
of stabilizers when the actual raw unary strip is stationary. -/
theorem native_raw_unary_energy_pos_of_finite_stabilizer (hD : UnaryMarkedStripData D)
    {input output : D.Generators a b} (d : PolygonDomain 1)
    (u : FilledPolygon (D.expand 1 ![a,b] d) (L ∘ FloerGeometry.sideLabels ![a,b])
      (D.endPaths ![a,b] (unaryInputs D a b input) output))
    (hFin : let C : BuildingComponent D J :=
        .main 1 ![a,b] (unaryInputs D a b input) output d u
      Finite (ComponentAutomorphisms (C.source D J) (C.map D J) (C.side D J)
        (C.endPoint D J) [] (C.oneForm D J) (C.structure D J))) :
    0 < u.solution.energy := by
  obtain ⟨v,he,hRead⟩ := original_raw_unary_strip hD d u
  rw [← he]
  apply lt_of_le_of_ne v.energy_nonneg
  intro hE
  have hn := v.not_nonstationary_of_energy_eq_zero hE.symm
  let C : BuildingComponent D J := .main 1 ![a,b] (unaryInputs D a b input) output d u
  let Aut := ComponentAutomorphisms (C.source D J) (C.map D J) (C.side D J)
    (C.endPoint D J) [] (C.oneForm D J) (C.structure D J)
  have hSide (q : ℝ) (A : O) :
      MapsTo (levelGauge d d q) (C.side D J A) (C.side D J A) := by
    rintro _ ⟨z,⟨j,hj,hz⟩,rfl⟩
    exact ⟨_,⟨j,hj,affineRead_levelGauge_side d d q hz⟩,
      coe_affineRead_levelGauge d d q (d.side_subset_surface j hz)⟩
  have hGauge (q : ℝ) : levelGauge d d q ∈ Aut := by
    refine ⟨image_eq_of_two_gauge_maps d d q (levelGauge_mapsTo_surface d d q)
      (levelGauge_mapsTo_surface d d (-q)),?_,fun A ↦
        image_eq_of_two_gauge_maps d d q (hSide q A) (hSide (-q) A),?_,by simp,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
      change C.map D J (unaryFullStripChart d p : OnePoint ℂ) =
        C.map D J (levelGauge d d q (unaryFullStripChart d p : OnePoint ℂ))
      rw [levelGauge_chart d d q hp]
      change u.solution.toFun (unaryFullStripChart d p) =
        u.solution.toFun (unaryFullStripChart d (p.1+q,p.2))
      have heq : stripMap v.map p = stripMap v.map (p.1+q,p.2) := by
        by_contra hne
        exact hn ⟨p.1,p.1+q,chordParameter p.2,hne⟩
      exact (hRead hp).symm.trans (heq.trans (hRead (show (p.1+q,p.2) ∈ closedStrip from hp)))
    · intro k p hk
      change (if hk' : k < 2 then some (d.puncture ⟨k,hk'⟩ : OnePoint ℂ) else none) =
        some p at hk
      by_cases h : k < 2
      · rw [dite_eq_left h,Option.some.injEq] at hk
        subst p
        exact levelGauge_puncture _ _ _ _
      · rw [dite_eq_right h] at hk
        cases hk
    · intro z hz w x
      obtain ⟨z',hz',hzz'⟩ := hz
      have hz : z ∈ d.surface := (OnePoint.coe_injective hzz') ▸ hz'
      change NativeInterface.oneForm (D.polygonData 1 ![a,b] d) z w x =
        NativeInterface.oneForm (D.polygonData 1 ![a,b] d) (affineRead (levelGauge d d q) z)
          (fderiv ℝ (affineRead (levelGauge d d q)) z w) x ∧
        ((D.polygonData 1 ![a,b] d).complexStructure z).toEndomorphism x =
          ((D.polygonData 1 ![a,b] d).complexStructure (affineRead (levelGauge d d q) z)).toEndomorphism x
      rw [unaryStripData_of_marked hD a b d]
      constructor
      · unfold NativeInterface.oneForm
        rw [polygonData_oneForm,polygonData_oneForm,unaryTime_differential_affineRead_levelGauge _ _ _ hz,
          unaryTime_affineRead_levelGauge _ _ _ hz]
      · rw [polygonData_endomorphism,polygonData_endomorphism,unaryTime_affineRead_levelGauge _ _ _ hz]
  let g (q : ℝ) : Aut := ⟨levelGauge d d q,hGauge q⟩
  have hInj : Injective g := by
    intro q q' h
    have hp : (0, (1/2 : ℝ)) ∈ closedStrip := ⟨by norm_num,by norm_num⟩
    have hh := congrArg (fun r' : Aut ↦ r'.val (unaryFullStripChart d (0,1/2) : OnePoint ℂ)) h
    change levelGauge d d q _ = levelGauge d d q' _ at hh
    rw [levelGauge_chart d d q hp,levelGauge_chart d d q' hp] at hh
    have hv := (unaryFullStripChart_bijOn d).injOn
      (show (0+q, (1/2 : ℝ)) ∈ closedStrip from hp)
      (show (0+q', (1/2 : ℝ)) ∈ closedStrip from hp)
      (OnePoint.coe_injective hh)
    exact add_left_cancel (congrArg Prod.fst hv)
  let : Finite Aut := hFin
  let : Finite ℝ := Finite.of_injective g hInj
  exact (inferInstance : Infinite ℝ).false

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.original_raw_unary_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.original_raw_unary_strip

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_raw_unary_energy_pos_of_finite_stabilizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_raw_unary_energy_pos_of_finite_stabilizer
