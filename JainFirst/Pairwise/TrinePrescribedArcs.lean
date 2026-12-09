module

public import JainFirst.Pairwise.TrineSmallChords
public import JainFirst.Pairwise.TrineGlobalModuli
public import JainFirst.Floer.StripOrbitEnergy

/-! The four actual chords and the explicit arcs for any datum with the
prescribed Hamiltonian and complex structure along the clean circles. -/

@[expose] public noncomputable section

open Set TauCeti MeasureTheory
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 Simplification15.BalancedNative

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

/-- The first coordinate of the circle map is its cosine coordinate. -/
theorem circleMap_axisPoint_firstCoordinate (other : Bool) (q : ℝ) :
    (((circleMap other (axisPoint q)).1 : Vec3) 0)=Real.cos q := by
  cases other <;>
    simp [circleMap,otherAmbientMap,swapLast,ambientMap,
      SphereCylinder.nativeAnglePoint_coe,SphereCylinder.angleVector,
      firstAngle,coordinates_apply,axisPoint,SphereCylinder.radius]

/-- An axis point lies on its specified clean component. -/
theorem circleMap_axisPoint_mem_cleanComponent (other : Bool) (q : ℝ) :
    circleMap other (axisPoint q) ∈ if other then otherCleanCircle else cleanCircle := by
  have h : ambientMap (axisPoint q) ∈ cleanCircle := by
    rw [cleanCircle_eq_axis_range]
    exact mem_range_self q
  cases other
  · exact h
  · exact ⟨ambientMap (axisPoint q),h,rfl⟩

/-- Equality of axis images determines the clean component. -/
theorem circleMap_axisPoint_component_eq {other other' : Bool} {q r : ℝ}
    (h : circleMap other (axisPoint q)=circleMap other' (axisPoint r)) :
    other=other' := by
  have hq := circleMap_axisPoint_mem_cleanComponent other q
  have hr := circleMap_axisPoint_mem_cleanComponent other' r
  cases other <;> cases other'
  · rfl
  · exact False.elim (Set.disjoint_left.mp cleanCircles_disjoint hq (h.symm ▸ hr))
  · exact False.elim (Set.disjoint_left.mp cleanCircles_disjoint hr (h ▸ hq))
  · rfl

/-- The four displayed endpoint points are distinct. -/
theorem globalArcEndPoint_injective :
    Function.Injective (fun b : Bool × Bool ↦ globalArcEndPoint b.1 b.2) := by
  intro b c h
  have ho : b.1=c.1 := circleMap_axisPoint_component_eq h
  have hc := congrArg (fun p : TrineProduct ↦ (p.1 : Vec3) 0) h
  change (((circleMap b.1 (axisPoint (endAngle false b.2))).1 : Vec3) 0)=
    (((circleMap c.1 (axisPoint (endAngle false c.2))).1 : Vec3) 0) at hc
  rw [circleMap_axisPoint_firstCoordinate,circleMap_axisPoint_firstCoordinate] at hc
  have hi : b.2=c.2 := by
    cases hb : b.2 <;> cases hc' : c.2 <;> simp_all [endAngle,arcEnd] <;> norm_num at hc
  exact Prod.ext ho hi

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)

/-- Prescribing the Hamiltonian identifies the actual perturbed time derivative. -/
theorem prescribed_stripTimeDerivative
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (m : C(Square,TrineProduct)) (z : ℝ × ℝ) :
    stripTimeDerivative D m z=stripTimeDerivative (globalData ε) m z := by
  simp only [stripTimeDerivative,hH,globalData_hamiltonian]

/-- The prescribed Hamiltonian fixes the geometric strip density. -/
theorem prescribed_stripDensity
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (m : C(Square,TrineProduct)) (z : ℝ × ℝ) :
    stripDensity D m z=stripDensity (globalData ε) m z := by
  simp only [stripDensity,prescribed_stripTimeDerivative D ε hH]

/-- Each critical endpoint is an actual chord for every prescribed datum. -/
def prescribedArcChord (other input : Bool) :
    HamiltonianChord D globalTrine globalEquators :=
  ⟨ContinuousMap.const _ (globalArcEndPoint other input),
    (globalArcEndPoint_boundaries other input).1,
    (globalArcEndPoint_boundaries other input).2,
    contMDiff_const.contMDiffOn,by
      intro t _
      change mfderiv 𝓘(ℝ) I₃ (fun _ : ℝ ↦ globalArcEndPoint other input) t (1:ℝ)=_
      rw [mfderiv_const]
      simp only [hH]
      exact (globalArcEndPoint_critical other input ε).symm⟩

@[simp] theorem prescribedArcChord_apply (other input : Bool) (t : ChordInterval) :
    (prescribedArcChord D ε hH other input).val t=globalArcEndPoint other input := rfl

/-- The four constructed chords are pairwise distinct for every prescribed datum. -/
theorem prescribedArcChord_injective :
    Function.Injective (fun b : Bool × Bool ↦ prescribedArcChord D ε hH b.1 b.2) := by
  intro b c h
  exact globalArcEndPoint_injective
    (congrArg (fun x : HamiltonianChord D globalTrine globalEquators ↦ x.val chordStart) h)

/-- At all sufficiently small scales, the four actual constant chords
exhaust the native Hamiltonian chord type. -/
theorem exists_scaledTrine_fourChord_bijective
    (D : StripData trineProductForm)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian 1 x) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Function.Bijective (fun b : Bool × Bool ↦
        prescribedArcChord (D.scaleHamiltonian ε) ε
          (scaleHamiltonian_trine_hamiltonian D hH ε) b.1 b.2) := by
  obtain ⟨ε₀,hε₀,hclass⟩ := exists_scaledTrine_fourChord_classification D hH
  refine ⟨ε₀,hε₀,fun ε hε ↦ ⟨prescribedArcChord_injective _ _ _,?_⟩⟩
  intro x
  obtain ⟨other,input,hx⟩ := hclass ε hε x
  refine ⟨(other,input),Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
  exact (hx t).symm

variable
  (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators,
    ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)

/-- The displayed compactified arcs solve the actual prescribed strip equation. -/
def prescribedArcStrip (other negative : Bool) (hε : 0<ε) :
    Strip D (prescribedArcChord D ε hH other true) (prescribedArcChord D ε hH other false) where
  map := globalArcMap other negative ε hε
  atOutput := globalArcMap_start other negative ε hε
  atInput := globalArcMap_finish other negative ε hε
  atLower s := (globalArcMap_boundaries other negative ε hε (s,chordStart)).1
  atUpper s := (globalArcMap_boundaries other negative ε hε (s,chordFinish)).2
  smooth := (globalArcMap_smooth other negative ε hε).contMDiffOn
  equation z hz := by
    have hp : stripMap (globalArcMap other negative ε hε) z ∈ globalTrine ∩ globalEquators :=
      globalArcMap_boundaries other negative ε hε (stripParameter z.1,chordParameter z.2)
    rw [prescribed_stripTimeDerivative D ε hH,
      hJ z.2 ⟨hz.1.le,hz.2.le⟩ (stripMap (globalArcMap other negative ε hε) z) hp]
    have h := globalArcMap_equation other negative ε hε z
    rwa [globalData_structure] at h
  finiteEnergy := by
    rw [funext (prescribed_stripDensity D ε hH (globalArcMap other negative ε hε))]
    exact (globalArcStrip other negative ε hε).finiteEnergy

@[simp] theorem prescribedArcStrip_map (other negative : Bool) (hε : 0<ε) :
    (prescribedArcStrip D ε hH hJ other negative hε).map=
      globalArcMap other negative ε hε := rfl

/-- The actual prescribed arcs retain their exact geometric energy. -/
theorem prescribedArcStrip_energy (other negative : Bool) (hε : 0<ε) :
    (prescribedArcStrip D ε hH hJ other negative hε).energy=2*ε := by
  change (∫ z in openStrip, stripDensity D (globalArcMap other negative ε hε) z)=_
  simp only [prescribed_stripDensity D ε hH]
  exact globalArcStrip_energy other negative ε hε

theorem prescribedArcStrip_nonstationary (other negative : Bool) (hε : 0<ε) :
    (prescribedArcStrip D ε hH hJ other negative hε).Nonstationary :=
  globalArcStrip_nonstationary other negative ε hε

/-- Each displayed arc defines an actual native translation class for the prescribed datum. -/
def prescribedArcClass (other negative : Bool) (hε : 0<ε) :
    StripModuli (prescribedArcChord D ε hH other true) (prescribedArcChord D ε hH other false) :=
  Quotient.mk _ ⟨prescribedArcStrip D ε hH hJ other negative hε,
    prescribedArcStrip_nonstationary D ε hH hJ other negative hε⟩

theorem prescribedArcClass_injective (other : Bool) (hε : 0<ε) :
    Function.Injective (fun negative ↦ prescribedArcClass D ε hH hJ other negative hε) := by
  intro n m h
  cases n <;> cases m
  · rfl
  · obtain ⟨a,ha⟩ := Quotient.exact h
    exact False.elim (globalArcMap_halves_disjoint other ε hε 0 (0+a)
      chordStart chordStart (ha 0 chordStart))
  · obtain ⟨a,ha⟩ := Quotient.exact h.symm
    exact False.elim (globalArcMap_halves_disjoint other ε hε 0 (0+a)
      chordStart chordStart (ha 0 chordStart))
  · rfl

@[simp] theorem prescribedArcClass_energy (other negative : Bool) (hε : 0<ε) :
    (prescribedArcClass D ε hH hJ other negative hε).energy=2*ε :=
  prescribedArcStrip_energy D ε hH hJ other negative hε

end JainFirst.Pairwise.TrineAmbient
