module

public import JainFirst.Floer.V4.PairExistence.SphereProductAmbientStripEnergy
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Finite geometric strip energy from the actual ambient longitudinal derivative. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open Floer

variable (D : Type) [Fintype D]
  (A : StripData (I := sphereProductModel D) (sphereProductForm D))

/-- The physical equation and a square-integrable ambient longitudinal
derivative imply finite geometric energy for the same compactified map. -/
theorem sphereProduct_stripFiniteEnergy_of_longitudinal_memLp
    (q : C(ChordInterval × ChordInterval, D → UnitSphere))
    (hq : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel D) ∞ (stripMap q) closedStrip)
    (hEq : ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel D) (stripMap q) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z.2, stripMap q z)
          (stripTimeDerivative A q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (sphereProductInclusion D ∘ stripMap q) z (1, 0)) 2
      (volume.restrict openStrip)) :
    IntegrableOn (stripDensity A q) openStrip := by
  obtain ⟨C, _, hC⟩ := exists_sphereProduct_stripDensity_bound_of_equation D A
  have hm := (continuousOn_sphereProduct_stripDensity_of_equation D A q hq hEq).aestronglyMeasurable
    (μ := volume) (isOpen_Ioo.preimage continuous_snd).measurableSet
  apply ((hds.integrable_norm_pow (by decide)).const_mul C).mono' hm
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  simpa only [Real.norm_eq_abs] using hC q hq hEq z hz

end JainFirst.Floer.V4
