module

public import JainFirst.Pairwise.TrineEndpointFlow
public import JainFirst.Pairwise.TrineReindexedChords
public import JainFirst.Pairwise.TrinePrescribedArcs
public import JainFirst.Pairwise.TrineGlobalIntersection
public import JainFirst.Pairwise.TrineGlobalCoefficients
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
import JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations
import TauCeti.Analysis.ODE.Caratheodory
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The four chords of the first-sphere height

The actual Hamiltonian rotates the first sphere and fixes the other two.
The trine equation and the upper equator conditions force both ends of
the first rotation to be equatorial. If the rotation angle has nonzero
sine, its first point is one of the two points on the rotation axis.
This gives all four native chords without a confinement argument.
-/

@[expose] public noncomputable section

open Function Matrix Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold EuclideanSpace

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "R³" => (Fin 3 → ℝ)

private def heightDirection (ε : ℝ) : Vec3 := toLp 2 ![-ε, 0, 0]

private theorem firstSphereHeight_eq (ε : ℝ) :
    firstSphereHeightHamiltonian ε = sphereHeightComponent (heightDirection ε) ∘ Prod.fst := by
  funext p
  simp [firstSphereHeightHamiltonian, sphereCoordinate, sphereHeightComponent,
    heightDirection, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_three, mul_comm]

/-- The native height field acts only on the first sphere. -/
theorem firstSphereHeight_vectorField (ε : ℝ) (p : TrineProduct) :
    trineProductForm.hamiltonianVectorField (firstSphereHeightHamiltonian ε) p =
      (sphereRotationAction (soThreeEquiv ℝ ![-ε, 0, 0]) p.1, (0, 0)) := by
  let X (q : TrineProduct) : TangentSpace I₃ q :=
    (sphereAreaForm.hamiltonianVectorField (sphereHeightComponent (heightDirection ε)) q.1,
      (0, 0))
  have hX : trineProductForm.IsHamiltonianVectorField (firstSphereHeightHamiltonian ε) X := by
    apply SmoothTwoForm.isHamiltonianVectorField_iff.mpr
    intro q w
    rcases w with ⟨w₁, w₂, w₃⟩
    rw [trineProductForm, SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod]
    change sphereAreaForm.eval₂ q.1
      (sphereAreaForm.hamiltonianVectorField (sphereHeightComponent (heightDirection ε)) q.1)
      w₁ + (sphereAreaForm.eval₂ q.2.1 0 w₂ + sphereAreaForm.eval₂ q.2.2 0 w₃) = _
    rw [SmoothBundleForm.eval₂_zero_left, SmoothBundleForm.eval₂_zero_left,
      zero_add, add_zero]
    rw [isSymplectic_sphereAreaForm.isNondegenerate.eval₂_hamiltonianVectorField,
      firstSphereHeight_eq,
      mvfderiv_comp q
        ((contMDiff_sphereHeightComponent_fixed (heightDirection ε)).mdifferentiableAt
          (by simp)) mdifferentiableAt_fst, mfderiv_fst]
    rfl
  have he := (ambientForm_nondegenerate.isHamiltonianVectorField_iff_eq.mp hX).symm
  rw [congrFun he p]
  dsimp only [X]
  rw [hamiltonianVectorField_sphereHeightComponent]
  rfl

private def heightAxes (ε : ℝ) (i : Fin 3) : Vec3 :=
  heightDirection (if i = 0 then ε else 0)

private theorem firstSphereHeight_pi (ε : ℝ) (x : Fin 3 → UnitSphere) :
    firstSphereHeightHamiltonian ε (TrineReindex.toTuple x) =
      sphereProductHeight (heightAxes ε) x := by
  simp [firstSphereHeightHamiltonian, TrineReindex.toTuple, sphereCoordinate,
    sphereProductHeight, heightAxes, heightDirection, sphereHeightComponent,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
    mul_comm]

private def firstAxisRotation (ε t : ℝ) (x : R³) : R³ :=
  ![x 0, x 1 * Real.cos (ε * t) + x 2 * Real.sin (ε * t),
    x 2 * Real.cos (ε * t) - x 1 * Real.sin (ε * t)]

private theorem heightGenerator_apply (ε : ℝ) (x : R³) :
    (soThreeEquiv ℝ ![-ε, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x =
      ![0, ε * x 2, -ε * x 1] := by
  simp [coe_soThreeEquiv, crossProductMatrix_mulVec, cross_apply]

private theorem hasDerivAt_firstAxisRotation (ε : ℝ) (x : R³) (t : ℝ) :
    HasDerivAt (fun t ↦ firstAxisRotation ε t x)
      ((soThreeEquiv ℝ ![-ε, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        firstAxisRotation ε t x) t := by
  rw [heightGenerator_apply]
  apply hasDerivAt_pi.mpr
  intro i
  have hc := ((hasDerivAt_id t).const_mul ε).cos
  have hs := ((hasDerivAt_id t).const_mul ε).sin
  fin_cases i
  · exact hasDerivAt_const t (x 0)
  · change HasDerivAt (fun t ↦ x 1 * Real.cos (ε * t) + x 2 * Real.sin (ε * t))
      (ε * (x 2 * Real.cos (ε * t) - x 1 * Real.sin (ε * t))) t
    convert ((hc.const_mul (x 1)).add (hs.const_mul (x 2))) using 1
    · rfl
    · simp only [id_eq]; ring
  · change HasDerivAt (fun t ↦ x 2 * Real.cos (ε * t) - x 1 * Real.sin (ε * t))
      (-ε * (x 1 * Real.cos (ε * t) + x 2 * Real.sin (ε * t))) t
    convert ((hc.const_mul (x 2)).sub (hs.const_mul (x 1))) using 1
    · rfl
    · simp only [id_eq]; ring

variable (D : StripData trineProductForm) (ε : ℝ)
  (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)

include hH

private theorem piData_height_field :
    chordVectorField (TrineReindex.piData D) =
      fun _ ↦ (sphereProductForm (Fin 3)).hamiltonianVectorField (sphereProductHeight (heightAxes ε)) := by
  funext t x
  simp only [chordVectorField, TrineReindex.piData_hamiltonian, hH, firstSphereHeight_pi]

private theorem piHeightFlow_coordinates (x : Fin 3 → UnitSphere) (i : Fin 3) (t : ℝ) :
    ofLp ((chordFlow (TrineReindex.piData D) 0 t x i : UnitSphere) : Vec3) =
      firstAxisRotation (if i = 0 then ε else 0) t (ofLp ((x i : UnitSphere) : Vec3)) := by
  let κ := if i = 0 then ε else 0
  let A : Matrix (Fin 3) (Fin 3) ℝ := soThreeEquiv ℝ ![-κ, 0, 0]
  let L : R³ →L[ℝ] R³ := A.mulVecLin.toContinuousLinearMap
  let f (t : ℝ) : R³ := ofLp ((chordFlow (TrineReindex.piData D) 0 t x i : UnitSphere) : Vec3)
  let g (t : ℝ) : R³ := firstAxisRotation κ t (ofLp ((x i : UnitSphere) : Vec3))
  have hf (t : ℝ) : HasDerivAt f (L (f t)) t := by
    have h := hasDerivAt_heightFlow_coordinate i (TrineReindex.piData D) (heightAxes ε)
      (piData_height_field D ε hH) 0 t x
    change HasDerivAt f (A *ᵥ f t) t
    simpa only [f, A, κ, heightAxes, heightDirection, ofLp_toLp, zero_add] using h
  have hg (t : ℝ) : HasDerivAt g (L (g t)) t := by
    exact hasDerivAt_firstAxisRotation κ (ofLp ((x i : UnitSphere) : Vec3)) t
  have hzero : f 0 = g 0 := by
    ext j
    fin_cases j <;> simp [f, g, firstAxisRotation]
  exact congrFun ((continuous_const : Continuous (fun _ : ℝ ↦ L)).eq_of_hasDerivAt_clm_apply
    hf hg hzero) t

private theorem heightChord_coordinates
    (c : HamiltonianChord D globalTrine globalEquators) (t : ChordInterval) (i : Fin 3) :
    ofLp ((TrineReindex.toPi (c.val t) i : UnitSphere) : Vec3) =
      firstAxisRotation (if i = 0 then ε else 0) t.val
        (ofLp ((TrineReindex.toPi (c.val chordStart) i : UnitSphere) : Vec3)) := by
  let c' : HamiltonianChord D (NativeTorusWeights.nativeLabels false)
      (NativeTorusWeights.nativeLabels true) :=
    ⟨c.val, by rw [← globalTrine_eq_nativeLabels]; exact c.property.1,
      by rw [← globalEquators_eq_nativeLabels]; exact c.property.2.1, c.property.2.2⟩
  let g := TrineReindex.piChord D c'
  change ofLp ((g.val t i : UnitSphere) : Vec3) =
    firstAxisRotation (if i = 0 then ε else 0) t.val
      (ofLp ((g.val chordStart i : UnitSphere) : Vec3))
  rw [← chord_eq_flow (TrineReindex.piData D)
    (sphereProductForm_isSymplectic (Fin 3)).isNondegenerate g t]
  exact piHeightFlow_coordinates D ε hH (g.val chordStart) i t.val

private theorem heightChord_initial_equatorial
    (c : HamiltonianChord D globalTrine globalEquators) : c.val chordStart ∈ globalEquators := by
  have h₁ := congrFun (heightChord_coordinates D ε hH c chordFinish 1) 2
  have h₂ := congrFun (heightChord_coordinates D ε hH c chordFinish 2) 2
  simp [TrineReindex.toPi, firstAxisRotation, chordFinish] at h₁ h₂
  have he : (((c.val chordFinish).1 : Vec3) 2 = 0) ∧
      (((c.val chordFinish).2.1 : Vec3) 2 = 0) ∧
      (((c.val chordFinish).2.2 : Vec3) 2 = 0) := c.property.2.1
  have h₁' : ((c.val chordStart).2.1 : Vec3) 2 = 0 := h₁.symm.trans he.2.1
  have h₂' : ((c.val chordStart).2.2 : Vec3) 2 = 0 := h₂.symm.trans he.2.2
  have hsum := congrArg (fun x : Vec3 ↦ x 2)
    ((trineMoment_eq_zero_iff _).mp ((trineMomentCoordinates_eq_zero_iff _).mp c.property.1))
  have h₀ : ((c.val chordStart).1 : Vec3) 2 = 0 := by
    change ((c.val chordStart).1 : Vec3) 2 +
      (((c.val chordStart).2.1 : Vec3) 2 + ((c.val chordStart).2.2 : Vec3) 2) = 0 at hsum
    simpa only [h₁', h₂', zero_add, add_zero] using hsum
  exact ⟨h₀, h₁', h₂'⟩

private theorem heightChord_initial_y_zero (hε : 0 < ε) (hπ : ε < Real.pi)
    (c : HamiltonianChord D globalTrine globalEquators) :
    ((c.val chordStart).1 : Vec3) 1 = 0 := by
  have h := congrFun (heightChord_coordinates D ε hH c chordFinish 0) 2
  have hstart : ((c.val chordStart).1 : Vec3) 2 = 0 :=
    (heightChord_initial_equatorial D ε hH c).1
  have hfinish : ((c.val chordFinish).1 : Vec3) 2 = 0 := c.property.2.1.1
  have hsin := Real.sin_pos_of_pos_of_lt_pi hε hπ
  change ((c.val chordFinish).1 : Vec3) 2 =
    ((c.val chordStart).1 : Vec3) 2 * Real.cos (ε * 1) -
      ((c.val chordStart).1 : Vec3) 1 * Real.sin (ε * 1) at h
  have hmul : ((c.val chordStart).1 : Vec3) 1 * Real.sin ε = 0 := by
    simpa only [hstart, hfinish, mul_one, zero_mul, zero_sub, neg_eq_zero] using h.symm
  exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hsin)

omit D ε hH in
private theorem circle_eq_endAngle_of_im_zero (u : Circle) (hu : (u : ℂ).im = 0) :
    ∃ input : Bool, u = Circle.exp (endAngle false input) := by
  have hs : (u : ℂ).re ^ 2 = 1 := by
    have h := u.normSq_coe
    simpa [Complex.normSq_apply, hu, pow_two] using h
  rcases (sq_eq_one_iff).mp hs with hr | hr
  · refine ⟨false, Circle.coe_injective ?_⟩
    apply Complex.ext <;> simp [endAngle, hr, hu]
  · refine ⟨true, Circle.coe_injective ?_⟩
    apply Complex.ext <;> simp [endAngle, arcEnd, Circle.coe_exp, hr, hu]

omit D ε hH in
private theorem commonPoint_eq_endpoint_of_y_zero (p : TrineProduct)
    (hp : p ∈ globalTrine ∩ globalEquators) (hy : (p.1 : Vec3) 1 = 0) :
    ∃ other input : Bool, p = globalArcEndPoint other input := by
  rw [globalIntersection_eq_cleanCircles] at hp
  rcases hp with ⟨u, rfl⟩ | ⟨_, ⟨u, rfl⟩, rfl⟩
  · have hu : (u : ℂ).im = 0 := by
      simpa [cleanCircleMap, SphereCylinder.point, SphereCylinder.vector,
        SphereCylinder.radius] using hy
    obtain ⟨input, rfl⟩ := circle_eq_endAngle_of_im_zero u hu
    exact ⟨false, input, cleanCircleMap_exp _⟩
  · have hu : (u : ℂ).im = 0 := by
      simpa [swapLast, cleanCircleMap, SphereCylinder.point, SphereCylinder.vector,
        SphereCylinder.radius] using hy
    obtain ⟨input, rfl⟩ := circle_eq_endAngle_of_im_zero u hu
    refine ⟨true, input, ?_⟩
    rw [cleanCircleMap_exp]
    rfl

/-- The prescribed height has the same literal native flow as the first-height
end of the already differentiated interpolation. This is independent of the
chosen time-dependent compatible almost-complex structure. -/
theorem prescribedHeight_chordFlow (t : ℝ) :
    chordFlow D 0 t = trineInterpolatedFlow ε 1 t := by
  have hI : trineInterpolatedHamiltonian ε 1 = firstSphereHeightHamiltonian ε := by
    funext p
    simp only [trineInterpolatedHamiltonian, sub_self, zero_mul, one_mul, zero_add]
  have hf : chordVectorField D =
      fun _ ↦ trineProductForm.hamiltonianVectorField (firstSphereHeightHamiltonian ε) := by
    funext s p
    simp only [chordVectorField, hH]
  funext p
  simp only [chordFlow, trineInterpolatedFlow, hf, hI]

omit D hH in
/-- The four displayed endpoint points are genuine critical points of the
first-sphere height at every scale. -/
theorem firstSphereHeight_vectorField_endpoint (other input : Bool) :
    trineProductForm.hamiltonianVectorField (firstSphereHeightHamiltonian ε)
      (globalArcEndPoint other input) = 0 := by
  have hI : trineInterpolatedHamiltonian ε 1 = firstSphereHeightHamiltonian ε := by
    funext p
    simp only [trineInterpolatedHamiltonian, sub_self, zero_mul, one_mul, zero_add]
  rw [← hI]
  exact trineInterpolatedHamiltonian_vectorField_endpoint other input ε 1

/-- The four literal constant chords for any datum with the prescribed height. -/
def prescribedHeightChord (other input : Bool) :
    HamiltonianChord D globalTrine globalEquators :=
  ⟨ContinuousMap.const _ (globalArcEndPoint other input),
    (globalArcEndPoint_boundaries other input).1,
    (globalArcEndPoint_boundaries other input).2,
    contMDiff_const.contMDiffOn, by
      intro t _
      change mfderiv 𝓘(ℝ) I₃ (fun _ : ℝ ↦ globalArcEndPoint other input) t (1 : ℝ) = _
      rw [mfderiv_const]
      simp only [hH]
      exact (firstSphereHeight_vectorField_endpoint ε other input).symm⟩

@[simp] theorem prescribedHeightChord_apply (other input : Bool) (t : ChordInterval) :
    (prescribedHeightChord D ε hH other input).val t = globalArcEndPoint other input := rfl

/-- Every actual chord of the first-sphere height is one of the four constant
chords for every angle strictly between zero and pi. No confinement, smallness
threshold, or condition on the almost-complex structure is required. -/
theorem firstSphereHeight_fourChord_classification (hε : 0 < ε) (hπ : ε < Real.pi)
    (c : HamiltonianChord D globalTrine globalEquators) :
    ∃ other input : Bool, ∀ t : ChordInterval, c.val t = globalArcEndPoint other input := by
  obtain ⟨other, input, hp⟩ := commonPoint_eq_endpoint_of_y_zero (c.val chordStart)
    ⟨c.property.1, heightChord_initial_equatorial D ε hH c⟩
    (heightChord_initial_y_zero D ε hH hε hπ c)
  refine ⟨other, input, fun t ↦ ?_⟩
  rw [← chord_eq_flow D ambientForm_nondegenerate c t,
    prescribedHeight_chordFlow D ε hH, hp]
  exact trineInterpolatedFlow_endpoint other input ε 1 t.val

/-- The four constant chords are distinct and exhaust the full native chord
space, independently of the compatible structure. -/
theorem prescribedHeightChord_bijective (hε : 0 < ε) (hπ : ε < Real.pi) :
    Function.Bijective (fun b : Bool × Bool ↦ prescribedHeightChord D ε hH b.1 b.2) := by
  constructor
  · intro b c h
    exact globalArcEndPoint_injective
      (congrArg (fun x : HamiltonianChord D globalTrine globalEquators ↦ x.val chordStart) h)
  · intro c
    obtain ⟨other, input, hc⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ c
    refine ⟨(other, input), Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
    exact (hc t).symm

/-- An explicit equivalence onto the actual native chord carrier. -/
def prescribedHeightChordEquiv (hε : 0 < ε) (hπ : ε < Real.pi) :
    Bool × Bool ≃ HamiltonianChord D globalTrine globalEquators :=
  Equiv.ofBijective _ (prescribedHeightChord_bijective D ε hH hε hπ)

/-- The full native Hamiltonian-chord type has cardinality four. -/
theorem natCard_prescribedHeightChords (hε : 0 < ε) (hπ : ε < Real.pi) :
    Nat.card (HamiltonianChord D globalTrine globalEquators) = 4 := by
  rw [← Nat.card_congr (prescribedHeightChordEquiv D ε hH hε hπ)]
  simp

/-- The same cardinality holds with the literal retained native boundary labels. -/
theorem natCard_prescribedHeightNativeChords (hε : 0 < ε) (hπ : ε < Real.pi) :
    Nat.card (HamiltonianChord D (NativeTorusWeights.nativeLabels false)
      (NativeTorusWeights.nativeLabels true)) = 4 := by
  rw [← globalTrine_eq_nativeLabels, ← globalEquators_eq_nativeLabels]
  exact natCard_prescribedHeightChords D ε hH hε hπ

/-- Every actual height chord is nondegenerate: no nonzero tangent vector of
the lower brane is carried by the actual time-one flow into the upper tangent
plane. Both planes are the native embedded-brane tangent predicates. -/
theorem prescribedHeightChord_nondegenerate (hε : 0 < ε) (hπ : ε < Real.pi)
    (c : HamiltonianChord D globalTrine globalEquators)
    (v : TangentSpace I₃ (c.val chordStart))
    (hlower : (trineArcBrane false).TangentAt (c.val chordStart) v)
    (hupper : (trineArcBrane true).TangentAt (c.val chordFinish)
      (mfderiv I₃ I₃ (chordFlow D 0 1) (c.val chordStart) v)) : v = 0 := by
  obtain ⟨⟨other, input⟩, rfl⟩ :=
    (prescribedHeightChord_bijective D ε hH hε hπ).surjective c
  change (trineArcBrane true).TangentAt (globalArcEndPoint other input)
    (mfderiv I₃ I₃ (chordFlow D 0 1) (globalArcEndPoint other input) v) at hupper
  rw [prescribedHeight_chordFlow D ε hH] at hupper
  exact trineInterpolatedFlow_endpoint_nondegenerate other input hε hπ 1 v hlower hupper

end JainFirst.Pairwise.TrineAmbient
