module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedWindows
public import JainFirst.Unconditional.ContinuationChordEnds.Reading
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripSmallEnergy
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import all JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import all JainFirst.Floer.ContinuationCore

/-!
# Local native readback on the exact translated windows

The translated map is not asserted to solve a new continuation problem
globally.  On every point where the original coefficients agree, its
intrinsic equation and its actual energy density are read in the same
source coordinates.  The two boundary traces and the full compactified
map are unchanged except for the explicit longitudinal translation.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open JainFirst.Floer JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D D' : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The perturbed time derivative uses the same target Hamiltonian at
an agreeing source point; no derivative with respect to the neck enters. -/
theorem shifted_continuation_timeDerivative_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {z : R2} (hz : z ∈ openStrip)
    (h : AgreesAt D D' (z+(a,0)) z) :
    (continuationTimeDerivative D' (compactStripShift a u.map) z : E) =
      continuationTimeDerivative D u.map (z+(a,0)) := by
  let d (m : C(ChordInterval × ChordInterval, M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv S I (stripMap m) w
  have hd : d (compactStripShift a u.map) z = d u.map (z+(a,0)) :=
    u.compactStripShift_mfderiv a z hz
  have heq : (fun y ↦ D'.hamiltonian (z,y)) =
      (fun y ↦ D.hamiltonian (z+(a,0),y)) :=
    funext fun y ↦ (h.1 y).symm
  let X (g : M → ℝ) (x : M) : E := form.hamiltonianVectorField g x
  change d (compactStripShift a u.map) z (0,1) -
      X (fun y ↦ D'.hamiltonian (z,y)) (stripMap (compactStripShift a u.map) z) =
    d u.map (z+(a,0)) (0,1) -
      X (fun y ↦ D.hamiltonian (z+(a,0),y)) (stripMap u.map (z+(a,0)))
  rw [hd,heq,stripMap_compactStripShift_add]
  rfl

/-- Exact source-window coefficients transfer the actual native equation
locally, without constructing a fictitious global one-way strip. -/
theorem shifted_continuation_equation_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {z : R2} (hz : z ∈ openStrip)
    (h : AgreesAt D D' (z+(a,0)) z) :
    ContinuationEquationAt D' (stripMap (compactStripShift a u.map)) z := by
  let d (m : C(ChordInterval × ChordInterval, M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv S I (stripMap m) w
  have hd : d (compactStripShift a u.map) z = d u.map (z+(a,0)) :=
    u.compactStripShift_mfderiv a z hz
  have hdt := shifted_continuation_timeDerivative_of_agrees u a hz h
  have hzs : z+(a,0) ∈ openStrip := by
    change z.2+0 ∈ Ioo (0 : ℝ) 1
    rwa [add_zero]
  let J (w : R2) (x : M) : E →L[ℝ] E :=
    D'.complexStructure.tangentEndomorphism (w,x)
  let J₀ (w : R2) (x : M) : E →L[ℝ] E :=
    D.complexStructure.tangentEndomorphism (w,x)
  have hJ : J₀ (z+(a,0)) (stripMap u.map (z+(a,0))) =
      J z (stripMap u.map (z+(a,0))) := h.2 _
  rw [continuationEquationAt_iff]
  change d (compactStripShift a u.map) z (1,0) +
    J z (stripMap (compactStripShift a u.map) z)
      (continuationTimeDerivative D' (compactStripShift a u.map) z) = (0 : E)
  rw [hd,hdt,stripMap_compactStripShift_add]
  change d u.map (z+(a,0)) (1,0) +
    J z (stripMap u.map (z+(a,0)))
      (continuationTimeDerivative D u.map (z+(a,0))) = 0
  rw [← hJ]
  exact u.equation _ hzs

/-- The local one-way energy density is exactly the original homotopy
density at the translated point. -/
theorem shifted_continuation_density_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {z : R2} (hz : z ∈ openStrip)
    (h : AgreesAt D D' (z+(a,0)) z) :
    continuationDensity D' (compactStripShift a u.map) z =
      continuationDensity D u.map (z+(a,0)) := by
  let d (m : C(ChordInterval × ChordInterval, M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv S I (stripMap m) w
  have hd : d (compactStripShift a u.map) z = d u.map (z+(a,0)) :=
    u.compactStripShift_mfderiv a z hz
  have hdt := shifted_continuation_timeDerivative_of_agrees u a hz h
  let f (x : M) (v w : E) := form.eval₂ x v w
  change f (stripMap (compactStripShift a u.map) z)
      (d (compactStripShift a u.map) z (1,0))
      (continuationTimeDerivative D' (compactStripShift a u.map) z) =
    f (stripMap u.map (z+(a,0))) (d u.map (z+(a,0)) (1,0))
      (continuationTimeDerivative D u.map (z+(a,0)))
  rw [hd,hdt,stripMap_compactStripShift_add]
  rfl

/-- Both forms of the density used by the local graph estimate read the
same original native strip map. -/
theorem continuationRawDensity_native (D : ContinuationData form)
    (m : C(ChordInterval × ChordInterval, M)) (z : R2) :
    continuationRawDensity D (stripMap m) z = continuationDensity D m z := by
  rw [continuationRawDensity_eq]
  rfl

/-- The exact local density is integrable on a closed window.  Its two
boundary lines are null and its interior is an original translated mass. -/
theorem shifted_continuation_density_integrable_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {B : Set R2} (hB : MeasurableSet B) (hS : B ⊆ closedStrip)
    (h : ∀ z ∈ B, AgreesAt D D' (z+(a,0)) z) :
    IntegrableOn (continuationDensity D' (compactStripShift a u.map)) B := by
  let T : R2 ≃ₜ R2 := Homeomorph.addRight (a,0)
  have hV : MeasurePreserving T volume volume := by
    have h' := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h'
    convert h' using 1
    ext z <;> simp [T]
  have hT : T '' (B ∩ openStrip) ⊆ openStrip := by
    rintro z ⟨q,hq,rfl⟩
    change q.2+0 ∈ Ioo (0 : ℝ) 1
    rw [add_zero]
    exact hq.2
  have hBase := (hV.integrableOn_image T.measurableEmbedding).1
    (u.finiteEnergy.mono_set hT)
  have hInside : IntegrableOn
      (continuationDensity D' (compactStripShift a u.map)) (B ∩ openStrip) :=
    hBase.congr_fun
      (fun z hz ↦ (shifted_continuation_density_of_agrees u a hz.2 (h z hz.1)).symm)
      (hB.inter (isOpen_Ioo.preimage continuous_snd).measurableSet)
  refine hInside.mono_set_ae ?_
  filter_upwards [closedStrip_ae_le_openStrip hS] with z hz hzB
  exact ⟨hzB,hz hzB⟩

/-- No replacement lower label is inferred outside the agreeing window. -/
theorem shifted_continuation_lower_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {lower' : ChordInterval → Set M} {z : R2} (hz : z.2 = 0)
    (h : lower (stripParameter (z.1+a)) = lower' (stripParameter z.1)) :
    stripMap (compactStripShift a u.map) z ∈ lower' (stripParameter z.1) := by
  rw [stripMap_compactStripShift,stripMap,hz]
  have h0 : chordParameter 0 = chordStart := by apply Subtype.ext; simp [chordParameter]
  rw [h0,← h]
  exact u.atLower _

/-- The identical fixed upper brane is read at the same translated point. -/
theorem shifted_continuation_upper_of_agrees
    (u : ContinuationStrip D lower upper input output) (a : ℝ)
    {upper' : ChordInterval → Set M} {z : R2} (hz : z.2 = 1)
    (h : upper (stripParameter (z.1+a)) = upper' (stripParameter z.1)) :
    stripMap (compactStripShift a u.map) z ∈ upper' (stripParameter z.1) := by
  rw [stripMap_compactStripShift,stripMap,hz]
  have h1 : chordParameter 1 = chordFinish := by apply Subtype.ext; simp [chordParameter]
  rw [h1,← h]
  exact u.atUpper _

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
