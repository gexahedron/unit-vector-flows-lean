module

public import JainFirst.Floer.StripTopologyCore
public import JainFirst.Floer.CompactStripShift
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Reversal of actual native strips

A smooth involution preserving the two boundary conditions and Hamiltonian
vector field, and reversing the symplectic form and almost-complex structure,
acts on native strips by target composition and longitudinal reflection.
The construction retains the actual equation, compactified chord ends and
finite geometric energy. The geometric covariance identities are explicit
hypotheses; no bijection of solution spaces is postulated.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- Reflection of the compactified longitudinal coordinate. -/
def reflectStripLength (s : ChordInterval) : ChordInterval :=
  ⟨1 - s, by constructor <;> linarith [s.property.1, s.property.2]⟩

@[simp] theorem reflectStripLength_start : reflectStripLength chordStart = chordFinish := by
  apply Subtype.ext
  norm_num [reflectStripLength]

@[simp] theorem reflectStripLength_finish : reflectStripLength chordFinish = chordStart := by
  apply Subtype.ext
  norm_num [reflectStripLength]

@[simp] theorem reflectStripLength_involutive (s : ChordInterval) :
    reflectStripLength (reflectStripLength s) = s := by
  apply Subtype.ext
  simp [reflectStripLength]

theorem continuous_reflectStripLength : Continuous reflectStripLength :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

@[simp] theorem reflectStripLength_stripParameter (s : ℝ) :
    reflectStripLength (stripParameter s) = stripParameter (-s) := by
  apply Subtype.ext
  dsimp [reflectStripLength, stripParameter]
  rw [neg_sq]
  ring

/-- Longitudinal reflection as a continuous linear map. -/
def stripReflection : Point →L[ℝ] Point :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp] theorem stripReflection_apply (z : Point) : stripReflection z = (-z.1, z.2) := rfl

private theorem measurePreserving_stripReflection :
    MeasurePreserving stripReflection (volume.restrict openStrip) (volume.restrict openStrip) := by
  have hV : MeasurePreserving stripReflection volume volume := by
    have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at he
    exact he
  have hOpen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have h := hV.restrict_preimage hOpen
  have hp : stripReflection ⁻¹' openStrip = openStrip := rfl
  rwa [hp] at h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) (L₀ L₁ : Set M)

/-- Explicit geometric covariance data for longitudinal/target reversal. -/
structure StripAntiSymmetry where
  map : C^∞⟮I, M; I, M⟯
  involutive : Involutive map
  lower : MapsTo map L₀ L₀
  upper : MapsTo map L₁ L₁
  antiForm : ∀ (x : M) (v w : TangentSpace I x),
    form.eval₂ (map x) (mfderiv I I map x v) (mfderiv I I map x w) = -form.eval₂ x v w
  antiComplex : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
    D.complexStructure.tangentEndomorphism (t, map x) (mfderiv I I map x v) =
      -mfderiv I I map x (D.complexStructure.tangentEndomorphism (t, x) v)
  hamiltonian : ∀ (t : ℝ) (x : M),
    mfderiv I I map x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) =
      form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) (map x)

namespace StripAntiSymmetry

variable {D L₀ L₁} (A : StripAntiSymmetry D L₀ L₁)

/-- The actual target-transformed chord. -/
def chord (x : HamiltonianChord D L₀ L₁) : HamiltonianChord D L₀ L₁ := by
  refine ⟨(⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M)).comp x.val, A.lower x.property.1,
    A.upper x.property.2.1, ?_, ?_⟩
  · exact A.map.contMDiff.comp_contMDiffOn x.property.2.2.1
  · intro t ht
    have hx := (x.property.2.2.1.contMDiffAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)).mdifferentiableAt (by simp)
    change mfderiv 𝓘(ℝ) I (A.map ∘ (x.val ∘ chordParameter)) t (1 : ℝ) = _
    rw [mfderiv_comp_apply t (A.map.contMDiff.mdifferentiableAt (by simp)) hx,
      x.property.2.2.2 t ht]
    exact A.hamiltonian t (x.val (chordParameter t))

@[simp] theorem chord_apply (x : HamiltonianChord D L₀ L₁) (t : ChordInterval) :
    (A.chord x).val t = A.map (x.val t) := rfl

@[simp] theorem chord_twice (x : HamiltonianChord D L₀ L₁) : A.chord (A.chord x) = x := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact A.involutive _

/-- The actual compactified reversed map. -/
def compactMap (u : C(Square, M)) : C(Square, M) :=
  (⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M)).comp (u.comp
    ⟨fun z ↦ (reflectStripLength z.1, z.2),
      (continuous_reflectStripLength.comp continuous_fst).prodMk continuous_snd⟩)

@[simp] theorem compactMap_apply (u : C(Square, M)) (z : Square) :
    A.compactMap u z = A.map (u (reflectStripLength z.1, z.2)) := rfl

@[simp] theorem compactMap_finite (u : C(Square, M)) (s : ℝ) (t : ChordInterval) :
    A.compactMap u (stripParameter s, t) = A.map (u (stripParameter (-s), t)) := by
  simp only [compactMap_apply, reflectStripLength_stripParameter]

@[simp] theorem stripMap_compactMap (u : C(Square, M)) (z : Point) :
    stripMap (A.compactMap u) z = A.map (stripMap u (stripReflection z)) :=
  A.compactMap_finite u z.1 (chordParameter z.2)

@[simp] theorem compactMap_twice (u : C(Square, M)) : A.compactMap (A.compactMap u) = u := by
  ext z
  simp only [compactMap_apply, reflectStripLength_involutive]
  exact A.involutive (u z)

variable {input output : HamiltonianChord D L₀ L₁}

private theorem closed_mem_nhds {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

/-- The derivative of the transformed map is its literal chain-rule derivative. -/
theorem compactMap_mfderiv (u : Strip D input output) {z : Point} (hz : z ∈ openStrip) :
    (mfderiv 𝓘(ℝ, Point) I (stripMap (A.compactMap u.map)) z : Point →L[ℝ] E) =
      (mfderiv I I A.map (stripMap u.map (stripReflection z)) : E →L[ℝ] E) ∘L
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (stripReflection z) : Point →L[ℝ] E) ∘L
          stripReflection := by
  have hu := (u.smooth.contMDiffAt (closed_mem_nhds (z := stripReflection z) hz)).mdifferentiableAt (by simp)
  have he : stripMap (A.compactMap u.map) = A.map ∘ stripMap u.map ∘ stripReflection :=
    funext (A.stripMap_compactMap u.map)
  rw [he]
  exact ((A.map.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
    (hu.hasMFDerivAt.comp z stripReflection.hasFDerivAt.hasMFDerivAt)).mfderiv

/-- The perturbed time derivative is carried by the target differential. -/
theorem compactMap_timeDerivative (u : Strip D input output) {z : Point} (hz : z ∈ openStrip) :
    stripTimeDerivative D (A.compactMap u.map) z =
      mfderiv I I A.map (stripMap u.map (stripReflection z))
        (stripTimeDerivative D u.map (stripReflection z)) := by
  let du (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
  let X (t : ℝ) (p : M) : E :=
    form.hamiltonianVectorField (fun x ↦ D.hamiltonian (t, x)) p
  change du (A.compactMap u.map) z (0, 1) - X z.2 (stripMap (A.compactMap u.map) z) =
    dA (stripMap u.map (stripReflection z))
      (du u.map (stripReflection z) (0, 1) - X z.2 (stripMap u.map (stripReflection z)))
  rw [show du (A.compactMap u.map) z = dA (stripMap u.map (stripReflection z)) ∘L
    du u.map (stripReflection z) ∘L stripReflection from A.compactMap_mfderiv u hz]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hR : stripReflection (0, 1) = (0, 1) := by ext <;> simp
  rw [hR, map_sub]
  rw [show dA (stripMap u.map (stripReflection z)) (X z.2 (stripMap u.map (stripReflection z))) =
    X z.2 (A.map (stripMap u.map (stripReflection z))) from A.hamiltonian _ _]
  rw [A.stripMap_compactMap]

/-- The reversed compactified map satisfies the actual Hamiltonian strip equation. -/
theorem compactMap_equation (u : Strip D input output) {z : Point} (hz : z ∈ openStrip) :
    mfderiv 𝓘(ℝ, Point) I (stripMap (A.compactMap u.map)) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z.2, stripMap (A.compactMap u.map) z)
        (stripTimeDerivative D (A.compactMap u.map) z) = 0 := by
  let du (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
  let J (t : ℝ) (p : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (t, p)
  change du (A.compactMap u.map) z (1, 0) +
    J z.2 (stripMap (A.compactMap u.map) z) (stripTimeDerivative D (A.compactMap u.map) z) = 0
  rw [show du (A.compactMap u.map) z = dA (stripMap u.map (stripReflection z)) ∘L
    du u.map (stripReflection z) ∘L stripReflection from A.compactMap_mfderiv u hz]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hR : stripReflection (1, 0) = -(1, 0) := by ext <;> simp
  rw [hR, map_neg, map_neg]
  rw [show (stripTimeDerivative D (A.compactMap u.map) z : E) =
    dA (stripMap u.map (stripReflection z)) (stripTimeDerivative D u.map (stripReflection z))
    from A.compactMap_timeDerivative u hz, A.stripMap_compactMap]
  rw [show J z.2 (A.map (stripMap u.map (stripReflection z)))
      (dA (stripMap u.map (stripReflection z)) (stripTimeDerivative D u.map (stripReflection z))) =
    -dA (stripMap u.map (stripReflection z))
      (J z.2 (stripMap u.map (stripReflection z)) (stripTimeDerivative D u.map (stripReflection z)))
    from A.antiComplex _ _ _]
  have he : du u.map (stripReflection z) (1, 0) + J z.2 (stripMap u.map (stripReflection z))
      (stripTimeDerivative D u.map (stripReflection z)) = 0 := u.equation (stripReflection z) hz
  simpa only [map_add, map_zero, neg_add, neg_zero] using
    congrArg (fun v : E ↦ -dA (stripMap u.map (stripReflection z)) v) he

/-- The two sign changes preserve the actual energy density after reflection. -/
theorem compactMap_density (u : Strip D input output) {z : Point} (hz : z ∈ openStrip) :
    stripDensity D (A.compactMap u.map) z = stripDensity D u.map (stripReflection z) := by
  let du (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
  let evalArea (p : M) (v w : E) : ℝ := form.eval₂ p v w
  change evalArea (stripMap (A.compactMap u.map) z) (du (A.compactMap u.map) z (1, 0))
      (stripTimeDerivative D (A.compactMap u.map) z) =
    evalArea (stripMap u.map (stripReflection z)) (du u.map (stripReflection z) (1, 0))
      (stripTimeDerivative D u.map (stripReflection z))
  rw [show du (A.compactMap u.map) z = dA (stripMap u.map (stripReflection z)) ∘L
    du u.map (stripReflection z) ∘L stripReflection from A.compactMap_mfderiv u hz]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hR : stripReflection (1, 0) = -(1, 0) := by ext <;> simp
  rw [hR, map_neg, map_neg, A.compactMap_timeDerivative u hz, A.stripMap_compactMap]
  change form.eval₂ (A.map (stripMap u.map (stripReflection z)))
      (-dA (stripMap u.map (stripReflection z)) (du u.map (stripReflection z) (1, 0)))
      (dA (stripMap u.map (stripReflection z)) (stripTimeDerivative D u.map (stripReflection z))) = _
  rw [SmoothBundleForm.eval₂_neg_left]
  exact (congrArg Neg.neg (A.antiForm (stripMap u.map (stripReflection z))
    (du u.map (stripReflection z) (1, 0)) (stripTimeDerivative D u.map (stripReflection z)))).trans
      (neg_neg _)

/-- A genuine native strip with reversed ends, for the same Floer datum. -/
def strip (u : Strip D input output) : Strip D (A.chord output) (A.chord input) where
  map := A.compactMap u.map
  atOutput t := by simp only [compactMap_apply, reflectStripLength_start, u.atInput, chord_apply]
  atInput t := by simp only [compactMap_apply, reflectStripLength_finish, u.atOutput, chord_apply]
  atLower s := A.lower (u.atLower _)
  atUpper s := A.upper (u.atUpper _)
  smooth := by
    have he : stripMap (A.compactMap u.map) = A.map ∘ stripMap u.map ∘ stripReflection :=
      funext (A.stripMap_compactMap u.map)
    rw [he]
    exact A.map.contMDiff.comp_contMDiffOn
      (u.smooth.comp stripReflection.contDiff.contMDiff.contMDiffOn fun _ hz ↦ hz)
  equation _ hz := A.compactMap_equation u hz
  finiteEnergy := by
    apply (measurePreserving_stripReflection.integrable_comp_of_integrable u.finiteEnergy).congr
    filter_upwards [openStrip_ae] with z hz
    exact (A.compactMap_density u hz).symm

@[simp] theorem strip_map (u : Strip D input output) : (A.strip u).map = A.compactMap u.map := rfl

/-- Reversal preserves the actual geometric strip energy. -/
@[simp] theorem strip_energy (u : Strip D input output) : (A.strip u).energy = u.energy := by
  change (∫ z in openStrip, stripDensity D (A.compactMap u.map) z) = _
  have hi : (∫ z in openStrip, stripDensity D (A.compactMap u.map) z) =
      ∫ z in openStrip, stripDensity D u.map (stripReflection z) := by
    apply integral_congr_ae
    filter_upwards [openStrip_ae] with z hz
    exact A.compactMap_density u hz
  rw [hi]
  exact measurePreserving_stripReflection.integral_comp
    (show MeasurableEmbedding stripReflection from by
      exact ⟨(show Involutive stripReflection from fun z ↦ by ext <;> simp).injective,
        stripReflection.continuous.measurable,
        fun s hs ↦ by
          rw [(show Involutive stripReflection from fun z ↦ by ext <;> simp).image_eq_preimage_symm]
          exact hs.preimage stripReflection.continuous.measurable⟩) _

/-- Nonstationarity is preserved by the genuine reversal. -/
theorem strip_nonstationary_iff (u : Strip D input output) :
    (A.strip u).Nonstationary ↔ u.Nonstationary := by
  constructor
  · rintro ⟨s, s', t, h⟩
    refine ⟨-s, -s', t, ?_⟩
    intro he
    apply h
    simpa only [strip_map, compactMap_finite] using congrArg A.map he
  · rintro ⟨s, s', t, h⟩
    refine ⟨-s, -s', t, ?_⟩
    simpa only [strip_map, compactMap_finite, neg_neg, A.involutive.injective.ne_iff] using h

end StripAntiSymmetry

end JainFirst.Floer
