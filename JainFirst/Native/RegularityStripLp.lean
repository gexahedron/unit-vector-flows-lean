module

public import JainFirst.Native.RegularityStrips
public import JainFirst.StripLpCokernel
public import JainFirst.StripComplexRealization
import all JainFirst.StripComplexRealization

/-!
# Cokernel representation for the concrete completed strip operator

`completed_strip_cokernel` proves the integral-representation input of strip universal
regularity on the actual GLU2 completion. It combines the existing interior-test lift,
Lp duality and adjoint elliptic regularity. The complex and real strip measures are
identified by a measure-preserving equivalence, including the null boundary lines.

The boundary planes are arbitrary in this representation result. In a geometric
application they are the transverse tangent boundary planes in a native chart; their
Fredholm/index theorem and identification with the nonlinear derivative remain separate.
No Morse or pearl data occur.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ENNReal Distributions

namespace JainFirst.Native.Regularity

open JainFirst.UREG
open JainFirst.StripGluing
open TauCeti.StripSobolev

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- Every continuous annihilator of the actual completed strip jet operator has a
continuous integral representative on the real open strip. The coefficient identity
`hM` and its displayed regularity are the only realization inputs. In particular an
integral representation is a conclusion, not an additional premise. -/
theorem completed_strip_cokernel (F₀ F₁ : Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure) (J S : ℂ → V →L[ℝ] V)
    (hM : ∀ᵐ z ∂stripMeasure, M z =
      stripCRJetCoeff (J (Complex.equivRealProdCLM.symm z))
        (S (Complex.equivRealProdCLM.symm z)))
    (hJ : ContDiffOn ℝ 2 J openComplexStrip)
    (hS : ContDiffOn ℝ 1 S openComplexStrip)
    (hJ2 : ∀ z ∈ openComplexStrip, J z * J z = -1)
    (hp : 1 < p) (hpt : p ≠ ∞) (hq : 1 < q) (hqt : q ≠ ∞)
    (ℓ : Lp V p stripMeasure →L[ℝ] ℝ)
    (hℓ : ∀ x, ℓ (stripJetOperator p F₀ F₁ M x) = 0) :
    ∃ η : ℝ × ℝ → V →L[ℝ] ℝ,
      ContinuousOn η (univ ×ˢ Ioo (0 : ℝ) 1) ∧
      ∀ y : Lp V p stripMeasure,
        ℓ y = ∫ z in univ ×ˢ Ioo (0 : ℝ) 1, η z (y z) := by
  let e := complexStripLpEquiv (V := V) p
  let ℓc := ℓ.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hℓc : ∀ x, ℓc (complexStripJetOperator p F₀ F₁ M x) = 0 := by
    intro x
    change ℓ (e.symm (e (stripJetOperator p F₀ F₁ M x))) = 0
    rw [e.symm_apply_apply]
    exact hℓ x
  obtain ⟨η, hη, -, hrep⟩ := exists_continuousOn_Lp_cokernel
    (complexStripJetOperator p F₀ F₁ M) hJ hS hJ2 hp hpt hq hqt
    (exists_complexStripJetOperator_interiorTest p F₀ F₁ M J S hM) ℓc hℓc
  let ηr : ℝ × ℝ → V →L[ℝ] ℝ := η ∘ Complex.equivRealProdCLM.symm
  have hηr : ContinuousOn ηr (univ ×ˢ Ioo (0 : ℝ) 1) := by
    apply hη.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
    intro z hz
    exact hz.2
  have hcoords : (Complex.measurableEquivRealProd : ℂ → ℝ × ℝ) =
      Complex.equivRealProdCLM := by
    funext z
    simp only [Complex.measurableEquivRealProd_apply, Complex.equivRealProdCLM_apply]
  refine ⟨ηr, hηr, fun y ↦ ?_⟩
  calc
    ℓ y = ℓc (e y) := by simp [ℓc]
    _ = ∫ z in openComplexStrip, η z ((e y) z) := hrep (e y)
    _ = ∫ z in openComplexStrip, η z (y (Complex.equivRealProdCLM z)) :=
      integral_congr_ae ((complexStripLpEquiv_ae p y).mono fun z hz ↦ congrArg (η z) hz)
    _ = ∫ z, ηr z (y z) ∂stripMeasure := by
      have hi := measurePreserving_stripCoordinates.integral_comp'
        (fun z : ℝ × ℝ ↦ ηr z (y z))
      simpa only [ηr, comp_apply, hcoords,
        ContinuousLinearEquiv.symm_apply_apply] using hi
    _ = ∫ z in univ ×ˢ Ioo (0 : ℝ) 1, ηr z (y z) := by
      exact congrArg (fun μ : Measure (ℝ × ℝ) ↦ ∫ z, ηr z (y z) ∂μ)
        stripMeasure_eq_open

end JainFirst.Native.Regularity
