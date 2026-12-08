module

public import JainFirst.Unconditional.Extraction.UnaryStability
import JainFirst.Floer.StripOrbitEnergy
import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Polygon
import all JainFirst.Unconditional.Extraction.PositiveFaceBuildings
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.Floer.UnaryStripPerturbations

/-! A marked unary orbit relation is an exact geometric relation of
its original building components, including their equation and sides. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- Componentwise geometric relation used by BuildingReparametrizes. -/
structure NativeUnaryOrbitGauge (p q : BuildingComponent D J) where
  gauge : SphereAutomorphism
  source : gauge '' p.source D J = q.source D J
  map : ∀ w ∈ p.source D J, p.map D J w = q.map D J (gauge w)
  side : ∀ a, gauge '' p.side D J a = q.side D J a
  ends : p.ends D J = q.ends D J
  endPoint : ∀ i w, p.endPoint D J i = some w →
    ∃ v, q.endPoint D J i = some v ∧ gauge w = v
  equation : ∀ (z : ℂ), (z : OnePoint ℂ) ∈ p.source D J → ∀ w x,
    let φ := affineRead gauge
    p.oneForm D J z w x = q.oneForm D J (φ z) (fderiv ℝ φ z w) x ∧
      p.structure D J (z : OnePoint ℂ) x = q.structure D J (gauge (z : OnePoint ℂ)) x
  energy : p.energy D J = q.energy D J
  class_eq : p.class D J = q.class D J

private theorem levelGauge_inverse (d e : PolygonDomain 1) (c : ℝ) (w : OnePoint ℂ) :
    (levelGauge e d c).symm w = levelGauge d e (-c) w := by
  simpa only [levelGauge_apply, levelGL_zero, zero_sub] using
    levelGauge_symm_apply e d e c 0 w

private theorem image_eq_of_two_gauge_maps (d e : PolygonDomain 1) (c : ℝ)
    {A B : Set (OnePoint ℂ)} (h : MapsTo (levelGauge e d c) A B)
    (hi : MapsTo (levelGauge d e (-c)) B A) : levelGauge e d c '' A = B := by
  refine le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact h hx) (fun p hp ↦ ?_)
  refine ⟨(levelGauge e d c).symm p, ?_, (levelGauge e d c).apply_symm_apply p⟩
  rw [levelGauge_inverse]
  exact hi hp

/-- Exact original domain transformation for two representatives of the
same native unary orbit. -/
theorem nativeUnaryOrbitGauge_of_relation (hD : UnaryMarkedStripData D)
    {i o : D.Generators a b}
    (u v : D.Configurations ![a,b] (unaryInputs D a b i) o)
    (h : (D.configurationSetoid ![a,b] (unaryInputs D a b i) o).r u v) :
    Nonempty (NativeUnaryOrbitGauge (configComponent D J u) (configComponent D J v)) := by
  have hP := unaryStripData_of_marked hD a b
  obtain ⟨f,hf,hm⟩ := h.1
  obtain ⟨c,hc⟩ := unaryFullStripChart_equivariant u.val.1 v.val.1 f hf
  have hSide (d e : PolygonDomain 1) (s : ℝ) (A : O) :
      MapsTo (levelGauge e d s)
        ((fun z : ℂ ↦ (z : OnePoint ℂ)) ''
          {z | ∃ j, FloerGeometry.sideLabels (![a,b] : Fin 2 → O) j = A ∧ z ∈ d.side j})
        ((fun z : ℂ ↦ (z : OnePoint ℂ)) ''
          {z | ∃ j, FloerGeometry.sideLabels (![a,b] : Fin 2 → O) j = A ∧ z ∈ e.side j}) := by
    rintro _ ⟨z,⟨j,hj,hz⟩,rfl⟩
    exact ⟨_,⟨j,hj,affineRead_levelGauge_side e d s hz⟩,
      coe_affineRead_levelGauge e d s (d.side_subset_surface j hz)⟩
  refine ⟨⟨levelGauge v.val.1 u.val.1 c,
    image_eq_of_two_gauge_maps _ _ _ (levelGauge_mapsTo_surface _ _ _)
      (levelGauge_mapsTo_surface _ _ _), ?_, ?_, rfl, ?_, ?_, ?_, h.2⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn u.val.1).surjOn hz
    rw [levelGauge_chart _ _ _ hp]
    change u.val.2.solution.toFun (unaryFullStripChart u.val.1 p) =
      v.val.2.solution.toFun (unaryFullStripChart v.val.1 (p.1+c,p.2))
    exact (hm ((unaryFullStripChart_bijOn u.val.1).mapsTo hp)).trans
      (congrArg v.val.2.solution.toFun (hc p hp))
  · intro A
    exact image_eq_of_two_gauge_maps _ _ _ (hSide _ _ _ A) (hSide _ _ _ A)
  · intro j w hw
    change (if hj : j < 2 then some (u.val.1.puncture ⟨j,hj⟩ : OnePoint ℂ) else none) = some w at hw
    by_cases hj : j < 2
    · rw [dite_eq_left hj,Option.some.injEq] at hw
      subst w
      refine ⟨(v.val.1.puncture ⟨j,hj⟩ : OnePoint ℂ), ?_, levelGauge_puncture _ _ _ _⟩
      change (if hj' : j < 2 then some (v.val.1.puncture ⟨j,hj'⟩ : OnePoint ℂ) else none) = _
      rw [dite_eq_left hj]
    · rw [dite_eq_right hj] at hw
      cases hw
  · intro z hz w x
    have hz' : z ∈ u.val.1.surface := by
      obtain ⟨z',hz',he⟩ := hz
      exact (OnePoint.coe_injective he) ▸ hz'
    change NativeInterface.oneForm (D.polygonData 1 ![a,b] u.val.1) z w x =
      NativeInterface.oneForm (D.polygonData 1 ![a,b] v.val.1)
        (affineRead (levelGauge v.val.1 u.val.1 c) z)
        (fderiv ℝ (affineRead (levelGauge v.val.1 u.val.1 c)) z w) x ∧
      ((D.polygonData 1 ![a,b] u.val.1).complexStructure z).toEndomorphism x =
        ((D.polygonData 1 ![a,b] v.val.1).complexStructure
          (affineRead (levelGauge v.val.1 u.val.1 c) z)).toEndomorphism x
    rw [hP,hP]
    constructor
    · unfold NativeInterface.oneForm
      rw [polygonData_oneForm,polygonData_oneForm,
        unaryTime_differential_affineRead_levelGauge _ _ _ hz',
        unaryTime_affineRead_levelGauge _ _ _ hz']
    · rw [polygonData_endomorphism,polygonData_endomorphism,
        unaryTime_affineRead_levelGauge _ _ _ hz']
  · change u.val.2.solution.energy = v.val.2.solution.energy
    rw [← (unaryConfigurationStrip_readback D a b i o (hD a b) u).2.1,
      ← (unaryConfigurationStrip_readback D a b i o (hD a b) v).2.1]
    obtain ⟨s,hs⟩ := (unaryConfigurationStrip_relation_iff D a b i o (hD a b) u v).1 h
    exact (unaryConfigurationStrip D a b i o (hD a b) u).val.energy_eq_of_translation _ s hs

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.nativeUnaryOrbitGauge_of_relation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.nativeUnaryOrbitGauge_of_relation
