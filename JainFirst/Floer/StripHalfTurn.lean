module

public import JainFirst.PaperFaithful.Pearl.StripDataTimeReverse
public import Mathlib.Topology.UnitInterval
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The holomorphic half-turn of an actual Hamiltonian strip

The source map `(s,t) ↦ (-s,1-t)` swaps both chord ends and both boundary
labels. Its Hamiltonian is `-H(1-t)` and its complex structure is `J(1-t)`.
The construction below retains the literal chord paths, actual equation and
finite geometric energy. It makes no claim that an individual open polygon
class is unchanged: reversing its nonconstant chord paths requires the
endpoint corrections in `SignedSquareHalfTurn`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

@[simp] theorem halfTurn_symm_chordStart :
    unitInterval.symm chordStart = chordFinish := by
  apply Subtype.ext
  norm_num [unitInterval.symm, chordStart, chordFinish]

@[simp] theorem halfTurn_symm_chordFinish :
    unitInterval.symm chordFinish = chordStart := by
  apply Subtype.ext
  norm_num [unitInterval.symm, chordStart, chordFinish]

/-- Simultaneous reflection of the two compact strip coordinates. -/
def compactSquareHalfTurn : C(Square, Square) :=
  ⟨fun z ↦ (unitInterval.symm z.1, unitInterval.symm z.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk
      (unitInterval.continuous_symm.comp continuous_snd)⟩

@[simp] theorem compactSquareHalfTurn_apply (z : Square) :
    compactSquareHalfTurn z = (unitInterval.symm z.1, unitInterval.symm z.2) := rfl

@[simp] theorem compactSquareHalfTurn_twice (z : Square) :
    compactSquareHalfTurn (compactSquareHalfTurn z) = z := by
  simp only [compactSquareHalfTurn_apply, unitInterval.symm_symm]

/-- The native compact length parameter intertwines the half-turn with `s ↦ -s`. -/
@[simp] theorem symm_stripParameter (s : ℝ) :
    unitInterval.symm (stripParameter s) = stripParameter (-s) := by
  apply Subtype.ext
  dsimp [unitInterval.symm, stripParameter]
  rw [neg_sq]
  ring

/-- The affine holomorphic half-turn in the real strip coordinates. -/
def stripHalfTurn (z : Point) : Point := -z + (0, 1)

@[simp] theorem stripHalfTurn_apply (z : Point) :
    stripHalfTurn z = (-z.1, 1 - z.2) := by
  ext <;> simp [stripHalfTurn, sub_eq_add_neg, add_comm]

@[simp] theorem stripHalfTurn_twice (z : Point) :
    stripHalfTurn (stripHalfTurn z) = z := by
  ext <;> simp [stripHalfTurn_apply]

theorem continuous_stripHalfTurn : Continuous stripHalfTurn :=
  continuous_id.neg.add continuous_const

theorem contDiff_stripHalfTurn : ContDiff ℝ ∞ stripHalfTurn :=
  contDiff_id.neg.add contDiff_const

theorem stripHalfTurn_mem_openStrip {z : Point} (hz : z ∈ openStrip) :
    stripHalfTurn z ∈ openStrip := by
  change (stripHalfTurn z).2 ∈ Ioo (0 : ℝ) 1
  rw [stripHalfTurn_apply]
  constructor <;> linarith [hz.1, hz.2]

theorem stripHalfTurn_mem_closedStrip {z : Point} (hz : z ∈ closedStrip) :
    stripHalfTurn z ∈ closedStrip := by
  change (stripHalfTurn z).2 ∈ Icc (0 : ℝ) 1
  rw [stripHalfTurn_apply]
  constructor <;> linarith [hz.1, hz.2]

/-- The affine half-turn preserves the restricted strip measure. -/
theorem measurePreserving_stripHalfTurn :
    MeasurePreserving stripHalfTurn
      (volume.restrict openStrip) (volume.restrict openStrip) := by
  have hT : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
    convert (measurePreserving_add_right (volume : Measure ℝ) 1).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ)) using 1
    ext t
    simp only [Function.comp_apply]
    ring
  have hV : MeasurePreserving stripHalfTurn volume volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod hT
    rw [← Measure.volume_eq_prod] at h
    convert h using 1
    ext z <;> simp [stripHalfTurn_apply]
  have hOpen : MeasurableSet openStrip :=
    (isOpen_Ioo.preimage continuous_snd).measurableSet
  have h := hV.restrict_preimage hOpen
  have hPre : stripHalfTurn ⁻¹' openStrip = openStrip := by
    ext z
    constructor
    · intro hz
      simpa only [stripHalfTurn_twice] using stripHalfTurn_mem_openStrip hz
    · exact stripHalfTurn_mem_openStrip
  rwa [hPre] at h

variable {M : Type} [TopologicalSpace M]

/-- Pull back a literal compactified strip map by the source half-turn. -/
def compactHalfTurnMap (u : C(Square, M)) : C(Square, M) :=
  u.comp compactSquareHalfTurn

@[simp] theorem compactHalfTurnMap_apply (u : C(Square, M)) (z : Square) :
    compactHalfTurnMap u z = u (unitInterval.symm z.1, unitInterval.symm z.2) := rfl

@[simp] theorem compactHalfTurnMap_finite (u : C(Square, M))
    (s : ℝ) (t : ChordInterval) :
    compactHalfTurnMap u (stripParameter s, t) =
      u (stripParameter (-s), unitInterval.symm t) := by
  simp only [compactHalfTurnMap_apply, symm_stripParameter]

@[simp] theorem compactHalfTurnMap_twice (u : C(Square, M)) :
    compactHalfTurnMap (compactHalfTurnMap u) = u := by
  ext z
  simp only [compactHalfTurnMap_apply, unitInterval.symm_symm]

/-- The compact map has the exact affine pullback on the whole clamped strip. -/
@[simp] theorem stripMap_compactHalfTurnMap (u : C(Square, M)) (z : Point) :
    stripMap (compactHalfTurnMap u) z = stripMap u (stripHalfTurn z) := by
  simp only [stripMap, compactHalfTurnMap_apply, symm_stripParameter,
    chordParameter, unitInterval.symm_projIcc, stripHalfTurn_apply]

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- Reversing time negates exactly the Hamiltonian vector field at `1-t`. -/
@[simp] theorem StripData.reverseTime_vectorField (D : StripData form)
    (t : ℝ) (x : M) :
    form.hamiltonianVectorField (fun y ↦ D.reverseTime.hamiltonian (t, y)) x =
      -form.hamiltonianVectorField (fun y ↦ D.hamiltonian (1 - t, y)) x := by
  change form.hamiltonianVectorField (-(fun y ↦ D.hamiltonian (1 - t, y))) x = _
  exact form.hamiltonianVectorField_neg x

/-- The reversed lower frozen structure is the original upper frozen structure. -/
@[simp] theorem StripData.reverseTime_freezeSmooth (D : StripData form) (t : ℝ) :
    D.reverseTime.complexStructure.freezeSmooth t =
      D.complexStructure.freezeSmooth (1 - t) := by
  apply SmoothAlmostComplexStructure.toEndomorphism_injective
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
    StripData.reverseTime, ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply]
  rfl

/-- The actual reversed chord, from the original upper to the original lower brane. -/
def HamiltonianChord.halfTurn (x : HamiltonianChord D L₀ L₁) :
    HamiltonianChord D.reverseTime L₁ L₀ := by
  let γ : C(ChordInterval, M) :=
    x.val.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hγ : γ ∘ chordParameter =
      (x.val ∘ chordParameter) ∘ (fun t : ℝ ↦ 1 - t) := by
    funext t
    exact congrArg x.val (unitInterval.symm_projIcc t)
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · simpa only [γ, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      halfTurn_symm_chordStart] using x.property.2.1
  · simpa only [γ, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      halfTurn_symm_chordFinish] using x.property.1
  · rw [hγ]
    exact x.property.2.2.1.comp
      (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn
      (fun t ht ↦ by constructor <;> linarith [ht.1, ht.2])
  · intro t ht
    have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have hx := (x.property.2.2.1.contMDiffAt
      (mem_of_superset (isOpen_Ioo.mem_nhds ht') Ioo_subset_Icc_self)).mdifferentiableAt
        (by simp)
    have hR : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ 1 - t) t
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).const_sub 1).hasMFDerivAt
    let dx (r : ℝ) : ℝ →L[ℝ] E :=
      mfderiv 𝓘(ℝ) I (x.val ∘ chordParameter) r
    have hd : (mfderiv 𝓘(ℝ) I (γ ∘ chordParameter) t : ℝ →L[ℝ] E) =
        -dx (1 - t) := by
      calc
        _ = dx (1 - t) ∘L (-ContinuousLinearMap.id ℝ ℝ) := by
          rw [hγ]
          exact (hx.hasMFDerivAt.comp t hR).mfderiv
        _ = _ := by
          apply ContinuousLinearMap.ext
          intro v
          simp
    have hγt : γ (chordParameter t) = x.val (chordParameter (1 - t)) :=
      congrArg x.val (unitInterval.symm_projIcc t)
    let dy : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I (γ ∘ chordParameter) t
    have hdy : dy = -dx (1 - t) := hd
    change dy (1 : ℝ) =
      (form.hamiltonianVectorField (fun y ↦ D.reverseTime.hamiltonian (t, y))
        (γ (chordParameter t)) : E)
    rw [hdy]
    have hODE : dx (1 - t) 1 =
        (form.hamiltonianVectorField (fun y ↦ D.hamiltonian (1 - t, y))
          (x.val (chordParameter (1 - t))) : E) :=
      x.property.2.2.2 (1 - t) ht'
    change -(dx (1 - t) 1) =
      (form.hamiltonianVectorField (fun y ↦ D.reverseTime.hamiltonian (t, y))
        (γ (chordParameter t)) : E)
    rw [StripData.reverseTime_vectorField, hγt]
    exact congrArg (fun v : E ↦ -v) hODE

@[simp] theorem HamiltonianChord.halfTurn_apply
    (x : HamiltonianChord D L₀ L₁) (t : ChordInterval) :
    x.halfTurn.val t = x.val (unitInterval.symm t) := rfl

private theorem halfTurn_closed_mem_nhds {z : Point} (hz : z ∈ openStrip) :
    closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

variable {input output : HamiltonianChord D L₀ L₁}

/-- The derivative of the rotated map is the negative of the old derivative. -/
theorem Strip.halfTurnMap_mfderiv (u : Strip D input output)
    {z : Point} (hz : z ∈ openStrip) :
    (mfderiv 𝓘(ℝ, Point) I (stripMap (compactHalfTurnMap u.map)) z : Point →L[ℝ] E) =
      -mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (stripHalfTurn z) := by
  have hu := (u.smooth.contMDiffAt
    (halfTurn_closed_mem_nhds (stripHalfTurn_mem_openStrip hz))).mdifferentiableAt (by simp)
  have hR : HasMFDerivAt 𝓘(ℝ, Point) 𝓘(ℝ, Point) stripHalfTurn z
      (-ContinuousLinearMap.id ℝ Point) :=
    ((hasFDerivAt_id z).neg.add_const (0, 1)).hasMFDerivAt
  have hmap : stripMap (compactHalfTurnMap u.map) = stripMap u.map ∘ stripHalfTurn :=
    funext (stripMap_compactHalfTurnMap u.map)
  calc
    _ = (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (stripHalfTurn z)) ∘L
        (-ContinuousLinearMap.id ℝ Point) := by
      rw [hmap]
      exact (hu.hasMFDerivAt.comp z hR).mfderiv
    _ = _ := by
      apply ContinuousLinearMap.ext
      intro v
      simp

/-- Both the physical time derivative and the Hamiltonian vector field change sign. -/
theorem Strip.halfTurnMap_timeDerivative (u : Strip D input output)
    {z : Point} (hz : z ∈ openStrip) :
    stripTimeDerivative D.reverseTime (compactHalfTurnMap u.map) z =
      -stripTimeDerivative D u.map (stripHalfTurn z) := by
  let d (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let X (t : ℝ) (x : M) : E :=
    form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) x
  let X' (t : ℝ) (x : M) : E :=
    form.hamiltonianVectorField (fun y ↦ D.reverseTime.hamiltonian (t, y)) x
  have hsnd : (stripHalfTurn z).2 = 1 - z.2 := by rw [stripHalfTurn_apply]
  have hX : X' z.2 (stripMap (compactHalfTurnMap u.map) z) =
      -X (stripHalfTurn z).2 (stripMap u.map (stripHalfTurn z)) := by
    change (form.hamiltonianVectorField
      (fun y ↦ D.reverseTime.hamiltonian (z.2, y))
      (stripMap (compactHalfTurnMap u.map) z) : E) = _
    rw [stripMap_compactHalfTurnMap, StripData.reverseTime_vectorField, hsnd]
  change d (compactHalfTurnMap u.map) z (0, 1) -
      X' z.2 (stripMap (compactHalfTurnMap u.map) z) =
    -(d u.map (stripHalfTurn z) (0, 1) -
      X (stripHalfTurn z).2 (stripMap u.map (stripHalfTurn z)))
  rw [show d (compactHalfTurnMap u.map) z = -d u.map (stripHalfTurn z)
    from u.halfTurnMap_mfderiv hz, neg_apply, hX]
  abel

/-- The affine holomorphic half-turn preserves the actual perturbed equation. -/
theorem Strip.halfTurnMap_equation (u : Strip D input output)
    {z : Point} (hz : z ∈ openStrip) :
    mfderiv 𝓘(ℝ, Point) I (stripMap (compactHalfTurnMap u.map)) z (1, 0) +
      D.reverseTime.complexStructure.tangentEndomorphism
        (z.2, stripMap (compactHalfTurnMap u.map) z)
        (stripTimeDerivative D.reverseTime (compactHalfTurnMap u.map) z) = 0 := by
  let d (m : C(Square, M)) (w : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) w
  let J (t : ℝ) (x : M) : E →L[ℝ] E :=
    D.complexStructure.tangentEndomorphism (t, x)
  let J' (t : ℝ) (x : M) : E →L[ℝ] E :=
    D.reverseTime.complexStructure.tangentEndomorphism (t, x)
  have hJ (t : ℝ) (x : M) : J' t x = J (1 - t) x :=
    D.reverseTime_endomorphism t x
  have hD : d (compactHalfTurnMap u.map) z = -d u.map (stripHalfTurn z) :=
    u.halfTurnMap_mfderiv hz
  have hTime : (stripTimeDerivative D.reverseTime (compactHalfTurnMap u.map) z : E) =
      -(stripTimeDerivative D u.map (stripHalfTurn z) : E) :=
    u.halfTurnMap_timeDerivative hz
  change d (compactHalfTurnMap u.map) z (1, 0) +
    J' z.2 (stripMap (compactHalfTurnMap u.map) z)
      (stripTimeDerivative D.reverseTime (compactHalfTurnMap u.map) z : E) = (0 : E)
  rw [hD, neg_apply, stripMap_compactHalfTurnMap, hTime, hJ, map_neg]
  have h : d u.map (stripHalfTurn z) (1, 0) +
      J (stripHalfTurn z).2 (stripMap u.map (stripHalfTurn z))
        (stripTimeDerivative D u.map (stripHalfTurn z) : E) = 0 :=
    u.equation (stripHalfTurn z) (stripHalfTurn_mem_openStrip hz)
  have hsnd : (stripHalfTurn z).2 = 1 - z.2 := by rw [stripHalfTurn_apply]
  rw [hsnd] at h
  simpa only [neg_add, neg_zero] using congrArg (fun v : E ↦ -v) h

/-- The two derivative signs cancel in the geometric energy density. -/
theorem Strip.halfTurnMap_density (u : Strip D input output)
    {z : Point} (hz : z ∈ openStrip) :
    stripDensity D.reverseTime (compactHalfTurnMap u.map) z =
      stripDensity D u.map (stripHalfTurn z) := by
  unfold stripDensity
  rw [stripMap_compactHalfTurnMap, u.halfTurnMap_mfderiv hz,
    neg_apply, u.halfTurnMap_timeDerivative hz,
    SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_neg_right, neg_neg]
  rfl

/-- A genuine finite-energy strip after the source half-turn, with all four
boundary traces retained literally. -/
def Strip.halfTurn (u : Strip D input output) :
    Strip D.reverseTime output.halfTurn input.halfTurn where
  map := compactHalfTurnMap u.map
  atOutput t := by
    simpa only [compactHalfTurnMap_apply, halfTurn_symm_chordStart,
      HamiltonianChord.halfTurn_apply] using u.atInput (unitInterval.symm t)
  atInput t := by
    simpa only [compactHalfTurnMap_apply, halfTurn_symm_chordFinish,
      HamiltonianChord.halfTurn_apply] using u.atOutput (unitInterval.symm t)
  atLower s := by
    simpa only [compactHalfTurnMap_apply, halfTurn_symm_chordStart] using
      u.atUpper (unitInterval.symm s)
  atUpper s := by
    simpa only [compactHalfTurnMap_apply, halfTurn_symm_chordFinish] using
      u.atLower (unitInterval.symm s)
  smooth := by
    have hmap : stripMap (compactHalfTurnMap u.map) = stripMap u.map ∘ stripHalfTurn :=
      funext (stripMap_compactHalfTurnMap u.map)
    rw [hmap]
    exact u.smooth.comp contDiff_stripHalfTurn.contMDiff.contMDiffOn
      (fun _ hz ↦ stripHalfTurn_mem_closedStrip hz)
  equation _ hz := u.halfTurnMap_equation hz
  finiteEnergy := by
    apply (measurePreserving_stripHalfTurn.integrable_comp_of_integrable u.finiteEnergy).congr
    filter_upwards [openStrip_ae] with z hz
    exact (u.halfTurnMap_density hz).symm

@[simp] theorem Strip.halfTurn_map (u : Strip D input output) :
    u.halfTurn.map = compactHalfTurnMap u.map := rfl

/-- The actual geometric energy is unchanged by the source half-turn. -/
@[simp] theorem Strip.halfTurn_energy (u : Strip D input output) :
    u.halfTurn.energy = u.energy := by
  change (∫ z in openStrip, stripDensity D.reverseTime (compactHalfTurnMap u.map) z) = _
  calc
    _ = ∫ z in openStrip, stripDensity D u.map (stripHalfTurn z) := by
      apply integral_congr_ae
      filter_upwards [openStrip_ae] with z hz
      exact u.halfTurnMap_density hz
    _ = _ := measurePreserving_stripHalfTurn.integral_comp
      (show MeasurableEmbedding stripHalfTurn from by
        exact ⟨(show Involutive stripHalfTurn from stripHalfTurn_twice).injective,
          continuous_stripHalfTurn.measurable,
          fun s hs ↦ by
            rw [(show Involutive stripHalfTurn from stripHalfTurn_twice).image_eq_preimage_symm]
            exact hs.preimage continuous_stripHalfTurn.measurable⟩) _

end JainFirst.Floer
