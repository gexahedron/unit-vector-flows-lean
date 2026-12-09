module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenPhysicalFrameShear
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
public import JainFirst.Unconditional.ContinuationChordEnds.Domination

/-! Compact facial conjugacy for the same selected physical finite-H frame.
The genuine feature clock is retained, and only the longitudinal
independence of the exact selected almost complex field is used. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 ContinuationRemovable JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  NativeInterface.V2 Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving JainFirst.Unconditional.ContinuationChordEnds

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "Width" => Icc (0 : ℝ) 1
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- The selected principal uses the original compact feature, not a freshly
chosen stationary coefficient. The supplier of hSame is the exact held
translatedData_sameComplexStructure theorem. -/
theorem finiteH_frozenCompactFace_normalized_eq_stationary
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool) (T : ℝ)
    (cClock : C(ChordInterval,ℝ))
    (τ : C(Square, ℝ)) (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    (hEnd : ∀ d (t : ChordInterval), u (face d,t) = u (face d,chordStart))
    (A : StripData ωE) (D₀ : ContinuationData ωE)
    (hSame : D₀.complexStructure = (ContinuationData.ofStripData A).complexStructure)
    (J : C(Square, AlmostComplexStructure Fibre)) :
    let E (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u a) :=
      ((F.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
        (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
    let x (d : Bool) := u (face d,chordStart)
    let κ (d : Bool) := compactClock forward T (face d)
    let gain (d : Bool) := κ d *
      selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    let Jspec (d : Bool) (t : ℝ) : AlmostComplexStructure Fibre :=
      ((ContinuationData.ofStripData A).targetStructure (0,t) (x d)).transport
        (E (face d,chordStart)).symm.toLinearEquiv
    (∀ a, J a = (D₀.targetStructure (cClock a.1,(a.2 : ℝ)) (u a)).transport
      (E a).symm.toLinearEquiv) →
    ∀ d t, t ∈ Width →
      (J (face d,chordParameter t)).transport
        (continuationIndexFibreShearEquiv ((chordParameter t : ℝ) * gain d)).symm.toLinearEquiv =
          Jspec d t := by
  intro E x κ gain Jspec hJ d t ht
  let t' := chordParameter t
  let a : Square := (face d,t')
  let e := E (face d,chordStart)
  let S := continuationIndexFibreShearEquiv (D := D) ((t' : ℝ) * gain d)
  let JA := D₀.targetStructure (cClock a.1,(a.2 : ℝ)) (u a)
  let JB := (ContinuationData.ofStripData A).targetStructure (0,t) (x d)
  have ht' : (t' : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hCentre : u a = x d := hEnd d t'
  have hPhysical (w : Fibre) : (E a (S w) : Fibre) = e w :=
    finiteH_frozenPhysicalFrame_comp_shear W forward T τ hτ u v hvRead F hRot hEnd d t' w
  have hACS (w : Fibre) : (JA w : Fibre) = JB w := by
    change (D₀.targetStructure (cClock (face d),(t' : ℝ)) (u a) w : Fibre) =
      (ContinuationData.ofStripData A).targetStructure (0,t) (x d) w
    rw [ContinuationData.targetStructure_apply, ContinuationData.targetStructure_apply,
      hSame, ht', hCentre]
    exact (ofStripData_tangentEndomorphism A ((cClock (face d),t),x d) w).trans
      (ofStripData_tangentEndomorphism A ((0,t),x d) w).symm
  have hJPhys (w : Fibre) : (E a (J a w) : Fibre) = JA (E a w) := by
    rw [hJ a, AlmostComplexStructure.transport_apply]
    change E a ((E a).symm (JA (E a w))) = _
    exact (E a).apply_symm_apply _
  have hJSpec (w : Fibre) : (e (Jspec d t w) : Fibre) = JB (e w) := by
    change e (e.symm (JB (e w))) = _
    exact e.apply_symm_apply _
  have hInter (w : Fibre) : J a (S w) = S (Jspec d t w) := by
    apply (E a).injective
    calc
      _ = JA (E a (S w)) := hJPhys (S w)
      _ = JB (E a (S w)) := hACS _
      _ = JB (e w) := congrArg JB (hPhysical w)
      _ = e (Jspec d t w) := (hJSpec w).symm
      _ = _ := (hPhysical (Jspec d t w)).symm
  apply AlmostComplexStructure.toLinearMap_injective
  apply LinearMap.ext
  intro w
  change S.symm (J a (S w)) = Jspec d t w
  rw [hInter,S.symm_apply_apply]

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenCompactFace_normalized_eq_stationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_frozenCompactFace_normalized_eq_stationary

end JainFirst.Unconditional.ContinuationActualIndex
