module

public import JainFirst.Native.StripReversalOddHamiltonian
public import Mathlib.Topology.Homeomorph.Quotient
import all JainFirst.Floer.StripTopologyCore

/-!
# Reversal between two native Floer data

An anti-symplectic involution reverses actual finite-energy strips from one
almost-complex datum to its transported datum. The structures need not be
anti-invariant separately. The equation, energy, inverse and translation
relation are proved for the literal maps, rather than supplied as solution-space
hypotheses.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

private theorem measurePreserving_stripReflection_betweenData :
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
  {form : SmoothTwoForm I M} (D D' : StripData form) (L₀ L₁ : Set M)

/-- Geometric covariance between two data; no invariant structure is required. -/
structure StripAntiEquivalence where
  map : C^∞⟮I, M; I, M⟯
  involutive : Involutive map
  lower : MapsTo map L₀ L₀
  upper : MapsTo map L₁ L₁
  antiForm : ∀ (x : M) (v w : TangentSpace I x),
    form.eval₂ (map x) (mfderiv I I map x v) (mfderiv I I map x w) = -form.eval₂ x v w
  antiComplex : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
    D'.complexStructure.tangentEndomorphism (t, map x) (mfderiv I I map x v) =
      -mfderiv I I map x (D.complexStructure.tangentEndomorphism (t, x) v)
  hamiltonian : ∀ (t : ℝ) (x : M),
    mfderiv I I map x (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x) =
      form.hamiltonianVectorField (fun y ↦ D'.hamiltonian (t, y)) (map x)

namespace StripAntiEquivalence

variable {D D' L₀ L₁} (A : StripAntiEquivalence D D' L₀ L₁)

/-- The actual derivative of the involution squares to the identity. -/
@[simp] theorem mfderiv_map_twice (x : M) (v : TangentSpace I x) :
    mfderiv I I A.map (A.map x) (mfderiv I I A.map x v) = v := by
  have he : A.map ∘ A.map = id := funext A.involutive
  have hm := mfderiv_comp_apply x
    (A.map.contMDiff.mdifferentiableAt (by simp))
    (A.map.contMDiff.mdifferentiableAt (by simp)) v
  rw [he, mfderiv_id] at hm
  exact hm.symm

/-- The covariance identities themselves imply the reverse covariance.
No second almost-complex or Hamiltonian relation is assumed. -/
def symm : StripAntiEquivalence D' D L₀ L₁ where
  map := A.map
  involutive := A.involutive
  lower := A.lower
  upper := A.upper
  antiForm := A.antiForm
  antiComplex t x v := by
    let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
    let J (p : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (t, p)
    let J' (p : M) : E →L[ℝ] E := D'.complexStructure.tangentEndomorphism (t, p)
    have hd (p : M) (w : E) : dA (A.map p) (dA p w) = w :=
      A.mfderiv_map_twice p w
    have hr (p : M) (w : E) : dA p (dA (A.map p) w) = w := by
      have h := hd (A.map p) w
      have hp : A.map (A.map p) = p := A.involutive p
      rw [hp] at h
      exact h
    have h := A.antiComplex t (A.map x) (mfderiv I I A.map x v)
    change J' (A.map (A.map x)) (dA (A.map x) (dA x v)) =
      -dA (A.map x) (J (A.map x) (dA x v)) at h
    rw [A.involutive, hd] at h
    have he := congrArg (fun w : E ↦ -dA x w) h
    change J (A.map x) (dA x v) = -dA x (J' x v)
    simpa only [map_neg, neg_neg, hr] using he.symm
  hamiltonian t x := by
    let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
    let X (p : M) : E := form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) p
    let X' (p : M) : E := form.hamiltonianVectorField (fun y ↦ D'.hamiltonian (t, y)) p
    have hd (p : M) (w : E) : dA (A.map p) (dA p w) = w :=
      A.mfderiv_map_twice p w
    have hr (p : M) (w : E) : dA p (dA (A.map p) w) = w := by
      have h := hd (A.map p) w
      have hp : A.map (A.map p) = p := A.involutive p
      rw [hp] at h
      exact h
    have h := A.hamiltonian t (A.map x)
    change dA (A.map x) (X (A.map x)) = X' (A.map (A.map x)) at h
    rw [A.involutive] at h
    have he := congrArg (dA x) h
    change dA x (X' x) = X (A.map x)
    simpa only [hr] using he.symm

@[simp] theorem symm_map : A.symm.map = A.map := rfl

/-- The actual target-transformed chord. -/
def chord (x : HamiltonianChord D L₀ L₁) : HamiltonianChord D' L₀ L₁ := by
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

/-- The chord transformations are inverse even when the two data differ. -/
@[simp] theorem symm_chord_chord (x : HamiltonianChord D L₀ L₁) :
    A.symm.chord (A.chord x) = x := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact A.involutive _

@[simp] theorem chord_symm_chord (x : HamiltonianChord D' L₀ L₁) :
    A.chord (A.symm.chord x) = x := by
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
    stripTimeDerivative D' (A.compactMap u.map) z =
      mfderiv I I A.map (stripMap u.map (stripReflection z))
        (stripTimeDerivative D u.map (stripReflection z)) := by
  let du (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
  let X (t : ℝ) (p : M) : E :=
    form.hamiltonianVectorField (fun x ↦ D.hamiltonian (t, x)) p
  let X' (t : ℝ) (p : M) : E :=
    form.hamiltonianVectorField (fun x ↦ D'.hamiltonian (t, x)) p
  change du (A.compactMap u.map) z (0, 1) - X' z.2 (stripMap (A.compactMap u.map) z) =
    dA (stripMap u.map (stripReflection z))
      (du u.map (stripReflection z) (0, 1) - X z.2 (stripMap u.map (stripReflection z)))
  rw [show du (A.compactMap u.map) z = dA (stripMap u.map (stripReflection z)) ∘L
    du u.map (stripReflection z) ∘L stripReflection from A.compactMap_mfderiv u hz]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hR : stripReflection (0, 1) = (0, 1) := by ext <;> simp
  rw [hR, map_sub]
  rw [show dA (stripMap u.map (stripReflection z)) (X z.2 (stripMap u.map (stripReflection z))) =
    X' z.2 (A.map (stripMap u.map (stripReflection z))) from A.hamiltonian _ _]
  rw [A.stripMap_compactMap]

/-- The reversed compactified map satisfies the actual Hamiltonian strip equation. -/
theorem compactMap_equation (u : Strip D input output) {z : Point} (hz : z ∈ openStrip) :
    mfderiv 𝓘(ℝ, Point) I (stripMap (A.compactMap u.map)) z (1, 0) +
      D'.complexStructure.tangentEndomorphism (z.2, stripMap (A.compactMap u.map) z)
        (stripTimeDerivative D' (A.compactMap u.map) z) = 0 := by
  let du (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
  let J (t : ℝ) (p : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (t, p)
  let J' (t : ℝ) (p : M) : E →L[ℝ] E := D'.complexStructure.tangentEndomorphism (t, p)
  change du (A.compactMap u.map) z (1, 0) +
    J' z.2 (stripMap (A.compactMap u.map) z) (stripTimeDerivative D' (A.compactMap u.map) z) = 0
  rw [show du (A.compactMap u.map) z = dA (stripMap u.map (stripReflection z)) ∘L
    du u.map (stripReflection z) ∘L stripReflection from A.compactMap_mfderiv u hz]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hR : stripReflection (1, 0) = -(1, 0) := by ext <;> simp
  rw [hR, map_neg, map_neg]
  rw [show (stripTimeDerivative D' (A.compactMap u.map) z : E) =
    dA (stripMap u.map (stripReflection z)) (stripTimeDerivative D u.map (stripReflection z))
    from A.compactMap_timeDerivative u hz, A.stripMap_compactMap]
  rw [show J' z.2 (A.map (stripMap u.map (stripReflection z)))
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
    stripDensity D' (A.compactMap u.map) z = stripDensity D u.map (stripReflection z) := by
  let du (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let dA (p : M) : E →L[ℝ] E := mfderiv I I A.map p
  let evalArea (p : M) (v w : E) : ℝ := form.eval₂ p v w
  change evalArea (stripMap (A.compactMap u.map) z) (du (A.compactMap u.map) z (1, 0))
      (stripTimeDerivative D' (A.compactMap u.map) z) =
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

/-- A genuine native strip for the target datum, with reversed transformed ends. -/
def strip (u : Strip D input output) : Strip D' (A.chord output) (A.chord input) where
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
    apply (measurePreserving_stripReflection_betweenData.integrable_comp_of_integrable u.finiteEnergy).congr
    filter_upwards [openStrip_ae] with z hz
    exact (A.compactMap_density u hz).symm

@[simp] theorem strip_map (u : Strip D input output) : (A.strip u).map = A.compactMap u.map := rfl

/-- Reversal preserves the actual geometric strip energy. -/
@[simp] theorem strip_energy (u : Strip D input output) : (A.strip u).energy = u.energy := by
  change (∫ z in openStrip, stripDensity D' (A.compactMap u.map) z) = _
  have hi : (∫ z in openStrip, stripDensity D' (A.compactMap u.map) z) =
      ∫ z in openStrip, stripDensity D u.map (stripReflection z) := by
    apply integral_congr_ae
    filter_upwards [openStrip_ae] with z hz
    exact A.compactMap_density u hz
  rw [hi]
  exact measurePreserving_stripReflection_betweenData.integral_comp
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

end StripAntiEquivalence

/-- Construct the two-data reversal from an odd common Hamiltonian.
The target complex structure need only be the anti-symplectic transport of the
source structure; neither datum is required to be invariant. -/
def StripAntiEquivalence.ofOddHamiltonian [FiniteDimensional ℝ E]
    (D D' : StripData form) (L₀ L₁ : Set M)
    (ρ : C^∞⟮I, M; I, M⟯) (hρ : Involutive ρ)
    (hlower : MapsTo ρ L₀ L₀) (hupper : MapsTo ρ L₁ L₁)
    (hform : ∀ (x : M) (v w : TangentSpace I x),
      form.eval₂ (ρ x) (mfderiv I I ρ x v) (mfderiv I I ρ x w) = -form.eval₂ x v w)
    (hJ : ∀ (t : ℝ) (x : M) (v : TangentSpace I x),
      D'.complexStructure.tangentEndomorphism (t, ρ x) (mfderiv I I ρ x v) =
        -mfderiv I I ρ x (D.complexStructure.tangentEndomorphism (t, x) v))
    (hHamiltonian : D'.hamiltonian = D.hamiltonian)
    (hodd : ∀ (t : ℝ) (x : M), D.hamiltonian (t, ρ x) = -D.hamiltonian (t, x)) :
    StripAntiEquivalence D D' L₀ L₁ where
  map := ρ
  involutive := hρ
  lower := hlower
  upper := hupper
  antiForm := hform
  antiComplex := hJ
  hamiltonian t x := by
    rw [hHamiltonian]
    exact mfderiv_hamiltonianVectorField_of_antiForm_of_odd D ρ hform hodd t x

end JainFirst.Floer

namespace JainFirst.Floer.StripAntiEquivalence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D D' : StripData form} {L₀ L₁ : Set M}
  (A : StripAntiEquivalence D D' L₀ L₁)

/-- The actual target transformation acts continuously on chord maps. -/
theorem continuous_chord : Continuous (A.chord : HamiltonianChord D L₀ L₁ → _) := by
  have h : Continuous (fun x : HamiltonianChord D L₀ L₁ ↦
      (⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M)).comp x.val) :=
    (ContinuousMap.continuous_postcomp
    (⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M))).comp continuous_subtype_val
  exact h.subtype_mk _

/-- The native Hamiltonian chord spaces are homeomorphic under the target involution. -/
def chordHomeomorph : HamiltonianChord D L₀ L₁ ≃ₜ HamiltonianChord D' L₀ L₁ where
  toFun := A.chord
  invFun := A.symm.chord
  left_inv := A.symm_chord_chord
  right_inv := A.chord_symm_chord
  continuous_toFun := A.continuous_chord
  continuous_invFun := A.symm.continuous_chord

/-- Reversal is continuous on the actual compactified maps. -/
theorem continuous_compactMap : Continuous (A.compactMap : C(Square, M) → C(Square, M)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : C(Square, M) × Square ↦ A.compactMap p.1 p.2)
  simp only [compactMap_apply]
  apply A.map.contMDiff.continuous.comp
  exact continuous_eval.comp (continuous_fst.prodMk
    ((continuous_reflectStripLength.comp continuous_snd.fst).prodMk continuous_snd.snd))

/-- A compactified longitudinal translate reverses to the opposite translate. -/
theorem compactMap_shift (a : ℝ) (u : C(Square, M)) :
    A.compactMap (compactStripShift a u) = compactStripShift (-a) (A.compactMap u) := by
  apply compactStripMap_ext
  intro s t
  simp only [compactMap_finite, compactStripShift_finite, neg_add, neg_neg]

variable {input output : HamiltonianChord D L₀ L₁}

/-- Reversal is continuous for the existing native strip topology. -/
theorem continuous_strip : Continuous (A.strip : Strip D input output → _) := by
  apply continuous_induced_rng.2
  exact A.continuous_compactMap.comp continuous_induced_dom

/-- Applying the same geometric reversal to the opposite-end strip, with
its double-transformed end labels identified with the original chords. -/
def returnStrip (u : Strip D' (A.chord output) (A.chord input)) : Strip D input output where
  map := (A.symm.strip u).map
  atOutput t := by simpa only [A.symm_chord_chord] using (A.symm.strip u).atOutput t
  atInput t := by simpa only [A.symm_chord_chord] using (A.symm.strip u).atInput t
  atLower := (A.symm.strip u).atLower
  atUpper := (A.symm.strip u).atUpper
  smooth := (A.symm.strip u).smooth
  equation := (A.symm.strip u).equation
  finiteEnergy := (A.symm.strip u).finiteEnergy

@[simp] theorem returnStrip_map (u : Strip D' (A.chord output) (A.chord input)) :
    (A.returnStrip u).map = A.compactMap u.map := rfl

private theorem strip_ext_map {u v : Strip D input output} (h : u.map = v.map) : u = v := by
  cases u
  cases v
  cases h
  rfl

@[simp] theorem returnStrip_strip (u : Strip D input output) : A.returnStrip (A.strip u) = u := by
  apply strip_ext_map
  exact A.compactMap_twice u.map

@[simp] theorem strip_returnStrip (u : Strip D' (A.chord output) (A.chord input)) :
    A.strip (A.returnStrip u) = u := by
  apply strip_ext_map
  exact A.compactMap_twice u.map

/-- The genuine native strip spaces, with reversed antipodal ends, are
homeomorphic through the explicit map. -/
def stripHomeomorph : Strip D input output ≃ₜ Strip D' (A.chord output) (A.chord input) where
  toFun := A.strip
  invFun := A.returnStrip
  left_inv := A.returnStrip_strip
  right_inv := A.strip_returnStrip
  continuous_toFun := A.continuous_strip
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact A.continuous_compactMap.comp continuous_induced_dom

/-- The same homeomorphism restricted to nonstationary native strips. -/
def nonstationaryStripHomeomorph : {u : Strip D input output // u.Nonstationary} ≃ₜ
    {u : Strip D' (A.chord output) (A.chord input) // u.Nonstationary} :=
  A.stripHomeomorph.subtype (fun u ↦ (A.strip_nonstationary_iff u).symm)

/-- Reversal preserves the native translation relation, changing the sign
of the translating parameter. -/
theorem stripTranslation_iff_reversed
    (u v : {u : Strip D input output // u.Nonstationary}) :
    (stripTranslation input output).r u v ↔
      (stripTranslation (A.chord output) (A.chord input)).r
        (A.nonstationaryStripHomeomorph u) (A.nonstationaryStripHomeomorph v) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨-a, fun s t ↦ ?_⟩
    change (A.strip u.val).map (stripParameter s, t) =
      (A.strip v.val).map (stripParameter (s + -a), t)
    simpa only [strip_map, compactMap_finite, neg_add, neg_neg] using congrArg A.map (ha (-s) t)
  · rintro ⟨a, ha⟩
    refine ⟨-a, fun s t ↦ ?_⟩
    have he := ha (-s) t
    change (A.strip u.val).map (stripParameter (-s), t) =
      (A.strip v.val).map (stripParameter (-s + a), t) at he
    apply A.involutive.injective
    simpa only [strip_map, compactMap_finite, neg_add, neg_neg] using he

/-- The literal reversal descends to a homeomorphism of the genuine native
translation quotients. -/
@[no_expose] def stripModuliHomeomorph : StripModuli input output ≃ₜ
    StripModuli (A.chord output) (A.chord input) := by
  unfold StripModuli
  exact Homeomorph.Quotient.congr A.nonstationaryStripHomeomorph A.stripTranslation_iff_reversed

/-- The quotient homeomorphism sends an actual representative to its literal
reversed strip. -/
@[simp] theorem stripModuliHomeomorph_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    A.stripModuliHomeomorph (Quotient.mk (stripTranslation input output) u) =
      Quotient.mk (stripTranslation (A.chord output) (A.chord input))
        (A.nonstationaryStripHomeomorph u) :=
  Quotient.congr_mk A.nonstationaryStripHomeomorph.toEquiv A.stripTranslation_iff_reversed u

end JainFirst.Floer.StripAntiEquivalence
