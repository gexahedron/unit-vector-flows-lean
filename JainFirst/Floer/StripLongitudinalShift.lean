module

public import JainFirst.Floer.CompactStripShift
public import JainFirst.Floer.StripCore
import all JainFirst.Floer.Strip
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Longitudinal shifts preserve actual native Hamiltonian strips

The shift preserves the two trace branes, the chord ends, the actual
Hamiltonian equation and its finite geometric energy.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open JainFirst.Native.BlockG2 (lengthShift lengthShift_start lengthShift_finish)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

private theorem stripClosed_mem_nhds {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

private theorem measurePreserving_add_openStrip (a : ℝ) :
    MeasurePreserving (fun z : Point ↦ z + (a, 0)) ν ν := by
  have hV : MeasurePreserving (fun z : Point ↦ z + (a, 0)) volume volume := by
    have he := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at he
    convert he using 1
    ext z <;> simp
  have hOpen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have h := hV.restrict_preimage hOpen
  have hPre : (fun z : Point ↦ z + (a, 0)) ⁻¹' openStrip = openStrip := by
    ext z
    simp [openStrip]
  rwa [hPre] at h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- The genuine longitudinal translate is an actual finite-energy strip
for the same pair data and both prescribed chords. -/
def Strip.longitudinalShift (u : Strip A input output) (a : ℝ) : Strip A input output := by
  let map := compactStripShift a u.map
  let shift : Point → Point := fun z ↦ z + (a, 0)
  have hsnd (z : Point) : (shift z).2 = z.2 := by simp [shift]
  have hφ (z : Point) : stripMap map z = stripMap u.map (shift z) := by
    change stripMap (compactStripShift a u.map) z = _
    rw [stripMap_compactStripShift]
    exact congrArg (stripMap u.map) (Prod.ext rfl (hsnd z).symm)
  have hφ' : stripMap map = stripMap u.map ∘ shift := funext hφ
  have hOpen (z : Point) (hz : z ∈ openStrip) : shift z ∈ openStrip := by
    change (shift z).2 ∈ Ioo 0 1
    rwa [hsnd]
  have hDer (z : Point) (hz : z ∈ openStrip) :
      (mfderiv 𝓘(ℝ, Point) I (stripMap map) z : Point →L[ℝ] E) =
        mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (shift z) := by
    have hu := (u.smooth.contMDiffAt (stripClosed_mem_nhds (hOpen z hz))).mdifferentiableAt (by simp)
    have hShift : HasMFDerivAt 𝓘(ℝ, Point) 𝓘(ℝ, Point) shift z (ContinuousLinearMap.id ℝ Point) :=
      ((hasFDerivAt_id z).add_const (a, 0)).hasMFDerivAt
    have heq := (hu.hasMFDerivAt.comp z hShift).mfderiv
    rw [hφ']
    exact heq.trans (ContinuousLinearMap.comp_id _)
  let d (m : C(ChordInterval × ChordInterval, M)) (z : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ, Point) I (stripMap m) z
  let X (t : ℝ) (x : M) : E := form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x
  let J (t : ℝ) (x : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (t, x)
  have htime (z : Point) (hz : z ∈ openStrip) :
      (stripTimeDerivative A map z : E) = stripTimeDerivative A u.map (shift z) := by
    change d map z (0, 1) - X z.2 (stripMap map z) =
      d u.map (shift z) (0, 1) - X (shift z).2 (stripMap u.map (shift z))
    rw [show d map z = d u.map (shift z) from hDer z hz, hsnd z, hφ z]
  have hEq (z : Point) (hz : z ∈ openStrip) :
      (mfderiv 𝓘(ℝ, Point) I (stripMap map) z (1, 0)) +
        A.complexStructure.tangentEndomorphism (z.2, stripMap map z) (stripTimeDerivative A map z) = 0 := by
    change d map z (1, 0) + J z.2 (stripMap map z) (stripTimeDerivative A map z) = 0
    rw [show d map z = d u.map (shift z) from hDer z hz, hφ z, htime z hz, ← hsnd z]
    exact u.equation (shift z) (hOpen z hz)
  have hDensity (z : Point) (hz : z ∈ openStrip) : stripDensity A map z = stripDensity A u.map (shift z) := by
    let evalArea (x : M) (v w : E) : ℝ := form.eval₂ x v w
    change evalArea (stripMap map z) (d map z (1, 0)) (stripTimeDerivative A map z) =
      evalArea (stripMap u.map (shift z)) (d u.map (shift z) (1, 0)) (stripTimeDerivative A u.map (shift z))
    rw [hφ z, show d map z = d u.map (shift z) from hDer z hz, htime z hz]
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap map) closedStrip := by
    rw [hφ']
    have hShift : ContDiff ℝ ∞ shift := contDiff_id.add contDiff_const
    exact u.smooth.comp hShift.contMDiff.contMDiffOn (fun z hz ↦ by
      change (shift z).2 ∈ Icc 0 1
      rwa [hsnd])
  have hInt : IntegrableOn (stripDensity A map) openStrip := by
    apply ((measurePreserving_add_openStrip a).integrable_comp_of_integrable u.finiteEnergy).congr
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    exact (hDensity z hz).symm
  refine ⟨map, fun t ↦ ?_, fun t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, hSmooth, hEq, hInt⟩
  · simpa only [map, compactStripShift_apply, lengthShift_start] using u.atOutput t
  · simpa only [map, compactStripShift_apply, lengthShift_finish] using u.atInput t
  · simpa only [map, compactStripShift_apply] using u.atLower (lengthShift a s)
  · simpa only [map, compactStripShift_apply] using u.atUpper (lengthShift a s)

@[simp] theorem Strip.longitudinalShift_map (u : Strip A input output) (a : ℝ) :
    (u.longitudinalShift a).map = compactStripShift a u.map := by
  unfold Strip.longitudinalShift
  rfl

/-- Translation retains a nonstationary strip in the genuine quotient carrier. -/
theorem Strip.longitudinalShift_nonstationary (u : Strip A input output) (hu : u.Nonstationary) (a : ℝ) :
    (u.longitudinalShift a).Nonstationary := by
  obtain ⟨s, s', t, ht⟩ := hu
  refine ⟨s - a, s' - a, t, ?_⟩
  simpa only [Strip.longitudinalShift_map, compactStripShift_finite, sub_add_cancel] using ht

end JainFirst.Floer
