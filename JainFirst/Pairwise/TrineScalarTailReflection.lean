module

public import JainFirst.Pairwise.TrineLocalAction
public import JainFirst.Pairwise.TrineArcComplexCoordinates
public import JainFirst.Native.StripReversal
import all JainFirst.Pairwise.TrineLocalAction
import all JainFirst.Pairwise.TrineConstantTube
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-! Exact negative-end reflection for the genuine balanced scalar equation.

Reflecting only length and conjugating the target preserves both native trace
planes. The force changes sign, which exchanges the two critical tangent
potentials. These are pointwise identities before any weighted membership.
-/

@[expose] public noncomputable section

open Complex Function MeasureTheory Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The reflected length coordinate leaves the two boundary labels in place. -/
def scalarTailReflectPoint (z : ℝ × ℝ) : ℝ × ℝ := (-z.1, z.2)

/-- Target conjugation restores the standard complex principal coefficient. -/
def scalarTailReflect (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) : ℂ :=
  star (u (scalarTailReflectPoint z))

@[simp] theorem scalarTailReflectPoint_twice (z : ℝ × ℝ) :
    scalarTailReflectPoint (scalarTailReflectPoint z) = z := by
  cases z
  simp [scalarTailReflectPoint]

@[simp] theorem scalarTailReflect_twice (u : ℝ × ℝ → ℂ) :
    scalarTailReflect (scalarTailReflect u) = u := by
  funext z
  simp [scalarTailReflect]

@[simp] theorem norm_scalarTailReflect (u : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    ‖scalarTailReflect u z‖ = ‖u (scalarTailReflectPoint z)‖ := by
  simp [scalarTailReflect]

/-- The actual balanced force is equivariant under complex conjugation. -/
theorem trineScalarEndForce_star (ε q : ℝ) (z : ℂ) :
    trineScalarEndForce ε q (star z) = star (trineScalarEndForce ε q z) := by
  apply Complex.ext
  · simp [trineScalarEndForce_re]
  · simp [trineScalarEndForce_im]

/-- Reversing length interchanges the two actual critical tangent signs. -/
theorem trineScalarEndForce_flip (ε : ℝ) (input : Bool) (z : ℂ) :
    trineScalarEndForce ε (trineConstantAngle (!input)) z =
      -trineScalarEndForce ε (trineConstantAngle input) z := by
  cases input <;> apply Complex.ext <;>
    simp [trineScalarEndForce_re, trineScalarEndForce_im, trineConstantAngle,
      endAngle, arcEnd, Real.sin_add, Real.cos_add]

theorem trineScalarEndHamiltonian_flip (ε : ℝ) (input : Bool) (z : ℂ) :
    trineScalarEndHamiltonian ε (trineConstantAngle (!input)) z =
      -trineScalarEndHamiltonian ε (trineConstantAngle input) z := by
  cases input <;>
    simp [trineScalarEndHamiltonian, trineConstantAngle, endAngle, arcEnd,
      Real.cos_add]

/-- The reflected tangent equation has the opposite critical sign. -/
theorem trineScalarEnd_equation_reflect (ε : ℝ) (input : Bool) (v ds dt : ℂ)
    (heq : ds + I * dt + trineScalarEndForce ε (trineConstantAngle input) v = 0) :
    -star ds + I * star dt +
      trineScalarEndForce ε (trineConstantAngle (!input)) (star v) = 0 := by
  rw [trineScalarEndForce_flip, trineScalarEndForce_star]
  have h := congrArg (fun z : ℂ ↦ -star z) heq
  have hI : star (I : ℂ) = -I := by simp
  simp only [star_add, star_mul, hI, star_zero, neg_zero] at h
  linear_combination h

/-- Conjugation also preserves the unperturbed normal equation. -/
theorem scalarNormalEnd_equation_reflect (ds dt : ℂ) (heq : ds + I * dt = 0) :
    -star ds + I * star dt = 0 := by
  have h := congrArg (fun z : ℂ ↦ -star z) heq
  have hI : star (I : ℂ) = -I := by simp
  simp only [star_add, star_mul, hI, star_zero, neg_zero] at h
  linear_combination h

theorem scalarTail_star_mem_real {v : ℂ} (hv : v ∈ scalarStripRealLine) :
    star v ∈ scalarStripRealLine := by
  rw [mem_scalarStripRealLine] at hv ⊢
  simpa using hv

theorem scalarTail_star_mem_imaginary {v : ℂ}
    (hv : v ∈ Submodule.span ℝ {Complex.I}) :
    star v ∈ Submodule.span ℝ {Complex.I} := by
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hv
  apply Submodule.mem_span_singleton.mpr
  refine ⟨-r, ?_⟩
  simp

private theorem scalarTailReflectPoint_eq : scalarTailReflectPoint = stripReflection := rfl

/-- Source reflection is a genuine real-linear isometry of the strip norm. -/
def scalarTailReflectLIE : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) where
  toLinearEquiv :=
    (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).toLinearEquiv.prodCongr
      (LinearEquiv.refl ℝ ℝ)
  norm_map' z := by simp [Prod.norm_def]

@[simp] theorem scalarTailReflectLIE_apply (z : ℝ × ℝ) :
    scalarTailReflectLIE z = scalarTailReflectPoint z := rfl

/-- Every within-jet norm is preserved by the genuine source reflection and
target conjugation. This requires no assumed derivative or decay estimate. -/
theorem norm_iteratedFDerivWithin_scalarTailReflect {u : ℝ × ℝ → ℂ}
    {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {z : ℝ × ℝ}
    (hz : scalarTailReflectPoint z ∈ S) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (scalarTailReflect u) (scalarTailReflectPoint ⁻¹' S) z‖ =
      ‖iteratedFDerivWithin ℝ k u S (scalarTailReflectPoint z)‖ := by
  have hpre : UniqueDiffOn ℝ (scalarTailReflectLIE ⁻¹' S) :=
    scalarTailReflectLIE.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr hS
  have hzpre : z ∈ scalarTailReflectLIE ⁻¹' S := hz
  calc
    _ = ‖iteratedFDerivWithin ℝ k (Complex.conjLIE ∘ (u ∘ scalarTailReflectLIE))
        (scalarTailReflectLIE ⁻¹' S) z‖ := rfl
    _ = ‖iteratedFDerivWithin ℝ k (u ∘ scalarTailReflectLIE)
        (scalarTailReflectLIE ⁻¹' S) z‖ :=
      Complex.conjLIE.norm_iteratedFDerivWithin_comp_left _ hpre hzpre k
    _ = _ := scalarTailReflectLIE.norm_iteratedFDerivWithin_comp_right u hS hz k

/-- The derivative set in native asymptotics is the original closed strip;
its jet norms are exactly preserved, at every order and at both edges. -/
theorem norm_iteratedFDerivWithin_scalarTailReflect_closedStrip
    (u : ℝ × ℝ → ℂ) {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (scalarTailReflect u) Floer.closedStrip z‖ =
      ‖iteratedFDerivWithin ℝ k u Floer.closedStrip (scalarTailReflectPoint z)‖ := by
  have hpre : scalarTailReflectPoint ⁻¹' Floer.closedStrip = Floer.closedStrip := rfl
  have hS : UniqueDiffOn ℝ Floer.closedStrip := Native.Slice.Block.uniqueDiffOn_closedStrip
  simpa only [hpre] using norm_iteratedFDerivWithin_scalarTailReflect hS hz k

/-- Reflection carries the entire closed positive tail into the corresponding
closed negative tail, with both boundary labels retained. -/
theorem scalarTailReflectPoint_mapsTo (a : ℝ) :
    MapsTo scalarTailReflectPoint (Ici a ×ˢ Icc (0 : ℝ) 1)
      (Iic (-a) ×ˢ Icc (0 : ℝ) 1) := by
  intro z hz
  exact ⟨neg_le_neg hz.1, hz.2⟩

theorem contDiffOn_scalarTailReflect {u : ℝ × ℝ → ℂ} {a : ℝ}
    (hu : ContDiffOn ℝ ∞ u (Iic (-a) ×ˢ Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ ∞ (scalarTailReflect u) (Ici a ×ˢ Icc (0 : ℝ) 1) := by
  have hs : ContDiff ℝ ∞ scalarTailReflectPoint := by
    rw [scalarTailReflectPoint_eq]
    exact stripReflection.contDiff
  exact Complex.conjCLE.contDiff.comp_contDiffOn
    (hu.comp hs.contDiffOn (scalarTailReflectPoint_mapsTo a))

/-- Actual uniform smallness at the negative end gives the corresponding
uniform smallness for the reflected positive tail. -/
theorem scalarTailReflect_uniform_small {u : ℝ × ℝ → ℂ}
    (hu : ∀ r > (0 : ℝ), ∀ᶠ s in Filter.atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t)‖ ≤ r) :
    ∀ r > (0 : ℝ), ∀ᶠ s in Filter.atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖scalarTailReflect u (s, t)‖ ≤ r := by
  intro r hr
  filter_upwards [Filter.tendsto_neg_atTop_atBot.eventually (hu r hr)] with s hs t ht
  simpa only [scalarTailReflect, scalarTailReflectPoint, norm_star] using hs t ht

/-- The reflected within derivative is the literal source/target chain rule. -/
theorem scalarTailReflect_hasFDerivWithinAt_preimage {u : ℝ × ℝ → ℂ}
    {S : Set (ℝ × ℝ)} {z : ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] ℂ}
    (hu : HasFDerivWithinAt u L S (scalarTailReflectPoint z)) :
    HasFDerivWithinAt (scalarTailReflect u)
      (Complex.conjCLE.toContinuousLinearMap.comp (L.comp stripReflection))
      (scalarTailReflectPoint ⁻¹' S) z := by
  have hs : HasFDerivWithinAt scalarTailReflectPoint stripReflection
      (scalarTailReflectPoint ⁻¹' S) z := by
    rw [scalarTailReflectPoint_eq]
    exact stripReflection.hasFDerivAt.hasFDerivWithinAt
  have h := hu.comp z hs (fun x hx ↦ hx)
  exact Complex.conjCLE.hasFDerivAt.comp_hasFDerivWithinAt z h

theorem scalarTailReflect_fderivWithin_closedStrip {u : ℝ × ℝ → ℂ}
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip)
    (hu : DifferentiableWithinAt ℝ u Floer.closedStrip (scalarTailReflectPoint z)) :
    fderivWithin ℝ (scalarTailReflect u) Floer.closedStrip z (1, 0) =
      -star (fderivWithin ℝ u Floer.closedStrip (scalarTailReflectPoint z) (1, 0)) ∧
    fderivWithin ℝ (scalarTailReflect u) Floer.closedStrip z (0, 1) =
      star (fderivWithin ℝ u Floer.closedStrip (scalarTailReflectPoint z) (0, 1)) := by
  have h := scalarTailReflect_hasFDerivWithinAt_preimage hu.hasFDerivWithinAt
  have hpre : scalarTailReflectPoint ⁻¹' Floer.closedStrip = Floer.closedStrip := rfl
  rw [hpre] at h
  have hD := h.fderivWithin (Native.Slice.Block.uniqueDiffOn_closedStrip z hz)
  constructor
  · rw [hD]
    have hdir : ((-1, 0) : ℝ × ℝ) = -((1, 0) : ℝ × ℝ) := by simp
    simp only [ContinuousLinearMap.comp_apply, stripReflection_apply]
    rw [hdir, map_neg, map_neg]
    exact congrArg Neg.neg (Complex.conjCLE_apply _)
  · rw [hD]
    simp [ContinuousLinearMap.comp_apply, stripReflection_apply]

/-- The reflected within derivative is the literal source/target chain rule. -/
theorem scalarTailReflect_hasFDerivWithinAt {u : ℝ × ℝ → ℂ} {a : ℝ}
    {z : ℝ × ℝ} {L : (ℝ × ℝ) →L[ℝ] ℂ}
    (hu : HasFDerivWithinAt u L (Iic (-a) ×ˢ Icc (0 : ℝ) 1)
      (scalarTailReflectPoint z)) :
    HasFDerivWithinAt (scalarTailReflect u)
      (Complex.conjCLE.toContinuousLinearMap.comp (L.comp stripReflection))
      (Ici a ×ˢ Icc (0 : ℝ) 1) z := by
  have hs : HasFDerivWithinAt scalarTailReflectPoint stripReflection
      (Ici a ×ˢ Icc (0 : ℝ) 1) z := by
    rw [scalarTailReflectPoint_eq]
    exact stripReflection.hasFDerivAt.hasFDerivWithinAt
  have h := hu.comp z hs (scalarTailReflectPoint_mapsTo a)
  exact Complex.conjCLE.hasFDerivAt.comp_hasFDerivWithinAt z h

/-- The canonical reflected horizontal and vertical derivatives have the
signs required by the actual reflected equation, including the trace edges. -/
theorem scalarTailReflect_fderivWithin {u : ℝ × ℝ → ℂ} {a : ℝ}
    {z : ℝ × ℝ} (hz : z ∈ Ici a ×ˢ Icc (0 : ℝ) 1)
    (hu : DifferentiableWithinAt ℝ u (Iic (-a) ×ˢ Icc (0 : ℝ) 1)
      (scalarTailReflectPoint z)) :
    fderivWithin ℝ (scalarTailReflect u) (Ici a ×ˢ Icc (0 : ℝ) 1) z (1, 0) =
      -star (fderivWithin ℝ u (Iic (-a) ×ˢ Icc (0 : ℝ) 1)
        (scalarTailReflectPoint z) (1, 0)) ∧
    fderivWithin ℝ (scalarTailReflect u) (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1) =
      star (fderivWithin ℝ u (Iic (-a) ×ˢ Icc (0 : ℝ) 1)
        (scalarTailReflectPoint z) (0, 1)) := by
  have h := (scalarTailReflect_hasFDerivWithinAt hu.hasFDerivWithinAt).fderivWithin
    (((uniqueDiffOn_Ici a).prod uniqueDiffOn_Icc_zero_one) z hz)
  constructor
  · rw [h]
    have hdir : ((-1, 0) : ℝ × ℝ) = -((1, 0) : ℝ × ℝ) := by simp
    simp only [ContinuousLinearMap.comp_apply, stripReflection_apply]
    rw [hdir, map_neg, map_neg]
    exact congrArg Neg.neg (Complex.conjCLE_apply _)
  · rw [h]
    simp [ContinuousLinearMap.comp_apply, stripReflection_apply]

/-- Source/target reflection carries the complete genuine semilinear PDE,
including both closed trace edges, to its transformed force. -/
theorem scalarTailReflect_equation {F G : ℂ → ℂ}
    (hFG : ∀ z, G (star z) = -star (F z)) {u : ℝ × ℝ → ℂ} {a : ℝ}
    (hu : ContDiffOn ℝ 1 u (Iic (-a) ×ˢ Icc (0 : ℝ) 1))
    (hpde : ∀ z ∈ Iic (-a) ×ˢ Icc (0 : ℝ) 1,
      fderivWithin ℝ u (Iic (-a) ×ˢ Icc (0 : ℝ) 1) z (1, 0) +
        I * fderivWithin ℝ u (Iic (-a) ×ˢ Icc (0 : ℝ) 1) z (0, 1) + F (u z) = 0) :
    ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1,
      fderivWithin ℝ (scalarTailReflect u) (Ici a ×ˢ Icc (0 : ℝ) 1) z (1, 0) +
        I * fderivWithin ℝ (scalarTailReflect u) (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1) +
          G (scalarTailReflect u z) = 0 := by
  intro z hz
  have hr := scalarTailReflectPoint_mapsTo a hz
  obtain ⟨hds, hdt⟩ := scalarTailReflect_fderivWithin hz
    (hu.differentiableOn one_ne_zero _ hr)
  rw [hds, hdt, scalarTailReflect, hFG]
  have h := congrArg (fun z : ℂ ↦ -star z) (hpde _ hr)
  have hI : star (I : ℂ) = -I := by simp
  simp only [star_add, star_mul, hI, star_zero, neg_zero] at h
  linear_combination h

/-- Longitudinal reflection preserves Lebesgue measure. -/
theorem measurePreserving_scalarTailReflectPoint :
    MeasurePreserving scalarTailReflectPoint volume volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod] at h
  exact h

/-- Finite negative-tail energy supplies finite reflected positive-tail
energy. This is a geometric change of variables, not a decay premise. -/
theorem integrableOn_scalarTailReflectPoint {G : ℝ × ℝ → ℝ} {a : ℝ}
    (hG : IntegrableOn G (Iic (-a) ×ˢ Icc (0 : ℝ) 1)) :
    IntegrableOn (G ∘ scalarTailReflectPoint) (Ici a ×ˢ Icc (0 : ℝ) 1) := by
  have hEmb : MeasurableEmbedding scalarTailReflectPoint := by
    exact ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).toMeasurableEquiv.measurableEmbedding
  have hpre : scalarTailReflectPoint ⁻¹' (Iic (-a) ×ˢ Icc (0 : ℝ) 1) =
      Ici a ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [scalarTailReflectPoint, neg_le_neg_iff]
  have hmp := measurePreserving_scalarTailReflectPoint.restrict_preimage_emb hEmb
    (Iic (-a) ×ˢ Icc (0 : ℝ) 1)
  rw [hpre] at hmp
  exact (hmp.integrable_comp_emb hEmb).mpr hG

end JainFirst.Pairwise.TrineAmbient
