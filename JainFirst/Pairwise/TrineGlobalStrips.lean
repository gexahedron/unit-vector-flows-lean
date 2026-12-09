module

public import JainFirst.Pairwise.TrineGlobalTransport

/-! Four compactified finite-energy strips for the one global sphere-valued
Floer datum. Both semicircles on either clean component use the same two chords. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti MeasureTheory
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 Simplification15.BalancedNative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual trine level in the full sphere product. -/
def globalTrine : Set TrineProduct := {p | trineMomentCoordinates p=0}

/-- The actual product of the three equators. -/
def globalEquators : Set TrineProduct :=
  {p | (p.1 : Vec3) 2=0 ∧ (p.2.1 : Vec3) 2=0 ∧ (p.2.2 : Vec3) 2=0}

/-- Forget only the auxiliary short angular branch of the source map. -/
def globalArcSource (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    C(ChordInterval × ChordInterval,ambientDomain) :=
  ⟨fun z ↦ (nativeArcSource negative ε hε z).val,
    continuous_subtype_val.comp (nativeArcSource negative ε hε).continuous⟩

@[simp] theorem globalArcSource_axis (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    globalArcSource negative ε hε z=axisPoint (flatArc negative ε hε z).1 := rfl

theorem globalArcSource_smooth (negative : Bool) (ε : ℝ) (hε : 0<ε) :
    ContMDiff IP IS ∞ (stripMap (globalArcSource negative ε hε)) :=
  contMDiff_subtype_val.comp (nativeArcSource_smooth negative ε hε)

theorem globalArcSource_derivative (negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z v : ℝ × ℝ) :
    mfderiv IP IS (stripMap (globalArcSource negative ε hε)) z v =
      mfderiv IP IS (stripMap (nativeArcSource negative ε hε)) z v := by
  change mfderiv IP IS (Subtype.val ∘ stripMap (nativeArcSource negative ε hε)) z v = _
  rw [Manifold.mfderiv_subtype_val_comp_apply]

/-- Either closed semicircle on either component, valued in the full sphere product. -/
def globalArcMap (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    C(ChordInterval × ChordInterval,TrineProduct) :=
  ⟨circleMap other ∘ globalArcSource negative ε hε,
    (contMDiff_circleMap other).continuous.comp (globalArcSource negative ε hε).continuous⟩

theorem globalArcMap_smooth (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    ContMDiff IP I₃ ∞ (stripMap (globalArcMap other negative ε hε)) :=
  (contMDiff_circleMap other).comp (globalArcSource_smooth negative ε hε)

theorem globalArcMap_derivative (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z v : ℝ × ℝ) :
    mfderiv IP I₃ (stripMap (globalArcMap other negative ε hε)) z v =
      mfderiv IS I₃ (circleMap other) (stripMap (globalArcSource negative ε hε) z)
        (mfderiv IP IS (stripMap (globalArcSource negative ε hε)) z v) :=
  mfderiv_comp_apply z ((contMDiff_circleMap other).mdifferentiableAt (by simp))
    ((globalArcSource_smooth negative ε hε).mdifferentiableAt (by simp)) v

theorem globalArcMap_boundaries (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    globalArcMap other negative ε hε z ∈ globalTrine ∧
      globalArcMap other negative ε hε z ∈ globalEquators := by
  have h := circleMap_axisPoint_boundaries other (flatArc negative ε hε z).1
  exact ⟨(trineMomentCoordinates_eq_zero_iff _).2 h.1,h.2⟩

theorem globalArcMap_equation (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ℝ × ℝ) :
    mfderiv IP I₃ (stripMap (globalArcMap other negative ε hε)) z (1,0) +
      (globalData ε).complexStructure.tangentEndomorphism
        (z.2,stripMap (globalArcMap other negative ε hε) z)
        (stripTimeDerivative (globalData ε) (globalArcMap other negative ε hε) z)=0 := by
  simp only [stripTimeDerivative,globalArcMap_derivative]
  have hr := globalData_circleMap_residual other ε z.2
    (stripMap (globalArcSource negative ε hε) z)
    (axisPoint_mem_globalTube _) (axisPoint_firstHeight _)
    (mfderiv IP IS (stripMap (globalArcSource negative ε hε)) z (1,0))
    (mfderiv IP IS (stripMap (globalArcSource negative ε hε)) z (0,1))
  refine hr.trans ?_
  have he : (show Space from mfderiv IP IS
      (stripMap (globalArcSource negative ε hε)) z (1,0)) +
      fullLinearJ ((show Space from mfderiv IP IS
        (stripMap (globalArcSource negative ε hε)) z (0,1)) -
          balancedVector ε ((stripMap (globalArcSource negative ε hε) z : ambientDomain) : Space))=0 := by
    rw [globalArcSource_derivative,globalArcSource_derivative,
      (nativeArcSource_partials negative ε hε z).1,
      (nativeArcSource_partials negative ε hε z).2]
    have hz : ((stripMap (globalArcSource negative ε hε) z : ambientDomain) : Space)=
        ((arcAngle negative ε z.1,0),((0,0),(0,0))) :=
      nativeArcSource_finite negative ε hε z
    rw [hz]
    cases negative <;> ext <;>
      simp [arcSpeed,arcAngle,balancedVector,fullLinearJ_apply,
        negativeGradientAngle,sin_positiveGradientAngle] <;> ring
  rw [he,map_zero]

theorem globalArcMap_density (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ℝ × ℝ) :
    stripDensity (globalData ε) (globalArcMap other negative ε hε) z=
      gradientEnergyDensity ε z.1 := by
  simp only [stripDensity,stripTimeDerivative,globalArcMap_derivative]
  refine (globalData_circleMap_density other ε z.2
    (stripMap (globalArcSource negative ε hε) z) (axisPoint_firstHeight _)
    (mfderiv IP IS (stripMap (globalArcSource negative ε hε)) z (1,0))
    (mfderiv IP IS (stripMap (globalArcSource negative ε hε)) z (0,1))).trans ?_
  rw [globalArcSource_derivative,globalArcSource_derivative]
  refine (congrArg₂ area (nativeArcSource_partials negative ε hε z).1
    (congrArg (fun w : Space ↦ w-balancedVector ε
      ((stripMap (globalArcSource negative ε hε) z : ambientDomain) : Space))
        (nativeArcSource_partials negative ε hε z).2)).trans ?_
  have hz : ((stripMap (globalArcSource negative ε hε) z : ambientDomain) : Space)=
      ((arcAngle negative ε z.1,0),((0,0),(0,0))) :=
    nativeArcSource_finite negative ε hε z
  rw [hz]
  cases negative <;>
    simp [arcSpeed,arcAngle,balancedVector,area,gradientEnergyDensity,
      negativeGradientAngle,sin_positiveGradientAngle] <;> ring

/-- Each component has two common endpoints, independent of semicircle orientation. -/
def globalArcEndPoint (other input : Bool) : TrineProduct :=
  circleMap other (axisPoint (endAngle false input))

theorem globalArcEndPoint_boundaries (other input : Bool) :
    globalArcEndPoint other input ∈ globalTrine ∧
      globalArcEndPoint other input ∈ globalEquators := by
  have h := circleMap_axisPoint_boundaries other (endAngle false input)
  exact ⟨(trineMomentCoordinates_eq_zero_iff _).2 h.1,h.2⟩

theorem globalArcEndPoint_critical (other input : Bool) (ε : ℝ) :
    trineProductForm.hamiltonianVectorField (globalHamiltonian ε)
      (globalArcEndPoint other input)=0 := by
  rw [globalArcEndPoint,globalHamiltonian_circleMap_vectorField other ε _
    (axisPoint_firstHeight _)]
  have hz : balancedVector ε (axisPoint (endAngle false input))=0 := by
    simp [axisPoint,balancedVector,endAngle_sin]
  rw [hz,map_zero]

/-- The actual common constant Hamiltonian chords on one clean component. -/
def globalArcChord (other : Bool) (ε : ℝ) (input : Bool) :
    HamiltonianChord (globalData ε) globalTrine globalEquators :=
  ⟨ContinuousMap.const _ (globalArcEndPoint other input),
    (globalArcEndPoint_boundaries other input).1,
    (globalArcEndPoint_boundaries other input).2,
    contMDiff_const.contMDiffOn,by
      intro t _
      change mfderiv 𝓘(ℝ) I₃ (fun _ : ℝ ↦ globalArcEndPoint other input) t (1:ℝ)=_
      rw [mfderiv_const]
      simp only [globalData_hamiltonian]
      exact (globalArcEndPoint_critical other input ε).symm⟩

theorem globalArcMap_start (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (t : ChordInterval) :
    globalArcMap other negative ε hε (chordStart,t)=globalArcEndPoint other false := by
  change circleMap other (axisPoint (flatArc negative ε hε (chordStart,t)).1)=_
  rw [flatArc_start]
  rfl

theorem globalArcMap_finish (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (t : ChordInterval) :
    globalArcMap other negative ε hε (chordFinish,t)=globalArcEndPoint other true := by
  change circleMap other (axisPoint (flatArc negative ε hε (chordFinish,t)).1)=_
  rw [flatArc_finish]
  cases negative
  · rfl
  · cases other
    · exact ambientMap_axis_pi_eq_neg_pi.symm
    · exact congrArg swapLast ambientMap_axis_pi_eq_neg_pi.symm

/-- The four displayed arcs as finite-energy strips for one global Floer datum. -/
def globalArcStrip (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    Strip (globalData ε) (globalArcChord other ε true) (globalArcChord other ε false) where
  map := globalArcMap other negative ε hε
  atOutput := globalArcMap_start other negative ε hε
  atInput := globalArcMap_finish other negative ε hε
  atLower s := (globalArcMap_boundaries other negative ε hε (s,chordStart)).1
  atUpper s := (globalArcMap_boundaries other negative ε hε (s,chordFinish)).2
  smooth := (globalArcMap_smooth other negative ε hε).contMDiffOn
  equation z _ := globalArcMap_equation other negative ε hε z
  finiteEnergy := by
    rw [funext (globalArcMap_density other negative ε hε)]
    exact integrable_stripGradientEnergy hε.le

theorem globalArcStrip_energy (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (globalArcStrip other negative ε hε).energy=2*ε := by
  change (∫ z in openStrip,stripDensity (globalData ε) (globalArcMap other negative ε hε) z)=_
  simpa only [globalArcMap_density] using integral_stripGradientEnergy hε

theorem globalArcMap_native (other negative : Bool) (ε : ℝ) (hε : 0<ε)
    (z : ChordInterval × ChordInterval) :
    globalArcMap other negative ε hε z=
      if other then swapLast (nativeArcMap negative ε hε z).val
      else (nativeArcMap negative ε hε z).val := by
  rw [nativeArcMap_coe]
  cases other <;> rfl

theorem globalArcStrip_nonstationary (other negative : Bool) (ε : ℝ) (hε : 0<ε) :
    (globalArcStrip other negative ε hε).Nonstationary := by
  obtain ⟨s,s',t,h⟩ := nativeArcStrip_nonstationary negative ε hε
  refine ⟨s,s',t,fun he ↦ h ?_⟩
  change globalArcMap other negative ε hε (stripParameter s,t)=
    globalArcMap other negative ε hε (stripParameter s',t) at he
  rw [globalArcMap_native,globalArcMap_native] at he
  apply Subtype.ext
  cases other
  · exact he
  · exact swapLast.injective he

end JainFirst.Pairwise.TrineAmbient
