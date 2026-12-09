module

public import JainFirst.Floer.StripLongitudinalShift
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! Geometric strip energy is invariant under longitudinal translation
and therefore defines a function on the actual native strip quotient. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Translation in the infinite coordinate preserves the strip measure. -/
theorem measurePreserving_stripTranslate (a : ℝ) :
    MeasurePreserving (fun z : Point ↦ z+(a,0)) ν ν := by
  have hV : MeasurePreserving (fun z : Point ↦ z+(a,0)) volume volume := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
      (MeasurePreserving.id (volume : Measure ℝ))
    rw [← Measure.volume_eq_prod] at h
    convert h using 1
    ext z <;> simp
  have hOpen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  have h := hV.restrict_preimage hOpen
  have he : (fun z : Point ↦ z+(a,0)) ⁻¹' openStrip = openStrip := by
    ext z
    simp [openStrip]
  rwa [he] at h

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Translation of an actual strip translates its geometric density. -/
theorem Strip.density_eq_of_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ s t, u.map (stripParameter s,t)=v.map (stripParameter (s+a),t))
    (z : Point) (hz : z ∈ openStrip) :
    stripDensity D u.map z = stripDensity D v.map (z+(a,0)) := by
  let shift : Point → Point := fun z ↦ z+(a,0)
  have hsnd (z : Point) : (shift z).2=z.2 := by simp [shift]
  have hmap : stripMap u.map = stripMap v.map ∘ shift := by
    funext z
    simpa [stripMap,shift] using ha z.1 (chordParameter z.2)
  have hOpen : shift z ∈ openStrip := by
    change (shift z).2 ∈ Ioo (0 : ℝ) 1
    rwa [hsnd]
  have hclosed : closedStrip ∈ 𝓝 (shift z) :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hOpen)
      (fun _ h ↦ Ioo_subset_Icc_self h)
  have hv := (v.smooth.contMDiffAt hclosed).mdifferentiableAt (by simp)
  have hdshift : HasMFDerivAt 𝓘(ℝ,Point) 𝓘(ℝ,Point) shift z
      (ContinuousLinearMap.id ℝ Point) :=
    ((hasFDerivAt_id z).add_const (a,0)).hasMFDerivAt
  have hd : (mfderiv 𝓘(ℝ,Point) I (stripMap u.map) z : Point →L[ℝ] E)=
      mfderiv 𝓘(ℝ,Point) I (stripMap v.map) (shift z) := by
    rw [hmap]
    exact (hv.hasMFDerivAt.comp z hdshift).mfderiv.trans
      (ContinuousLinearMap.comp_id _)
  let evalArea (x : M) (p q : E) : ℝ := form.eval₂ x p q
  let d (m : C(ChordInterval × ChordInterval,M)) (z : Point) : Point →L[ℝ] E :=
    mfderiv 𝓘(ℝ,Point) I (stripMap m) z
  let X (t : ℝ) (x : M) : E :=
    form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t,y)) x
  change evalArea (stripMap u.map z)
      (d u.map z (1,0))
      (d u.map z (0,1)-X z.2 (stripMap u.map z)) =
    evalArea (stripMap v.map (shift z))
      (d v.map (shift z) (1,0))
      (d v.map (shift z) (0,1)-X (shift z).2 (stripMap v.map (shift z)))
  rw [show d u.map z=d v.map (shift z) from hd,
    congrFun hmap z,Function.comp_apply,hsnd]

/-- Equivalent actual strips have the same finite geometric energy. -/
theorem Strip.energy_eq_of_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ s t, u.map (stripParameter s,t)=v.map (stripParameter (s+a),t)) :
    u.energy=v.energy := by
  unfold Strip.energy
  calc
    (∫ z in openStrip, stripDensity D u.map z) =
        ∫ z in openStrip, stripDensity D v.map (z+(a,0)) := by
      apply integral_congr_ae
      filter_upwards [openStrip_ae] with z hz
      exact u.density_eq_of_translation v a ha z hz
    _ = _ := (measurePreserving_stripTranslate a).integral_comp
      (Homeomorph.addRight (a,0)).measurableEmbedding _

/-- The energy of an unparametrized native nonstationary strip. -/
def StripModuli.energy (q : StripModuli input output) : ℝ :=
  Quotient.lift (fun u ↦ u.val.energy)
    (fun u v h ↦ by obtain ⟨a,ha⟩ := h; exact u.val.energy_eq_of_translation v.val a ha) q

@[simp] theorem StripModuli.energy_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    StripModuli.energy (Quotient.mk (stripTranslation input output) u) =
      u.val.energy := rfl

/-- Literal longitudinal translation retains the geometric energy. -/
@[simp] theorem Strip.longitudinalShift_energy (u : Strip D input output) (a : ℝ) :
    (u.longitudinalShift a).energy=u.energy := by
  apply Strip.energy_eq_of_translation (a := a)
  intro s t
  rw [Strip.longitudinalShift_map,compactStripShift_finite]

end JainFirst.Floer
