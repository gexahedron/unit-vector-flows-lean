module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveMetric
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveMetric
import all JainFirst.Floer.V5.Cards.Morse3Projective

/-!
# One constructed symmetric adapted RP3 field

Specialize the actual invariant-metric construction to the four weights 0,1,2,3.
The chosen field has proved adaptedness and actual coordinate-reflection
equivariance. No symmetry, Morse parity, or transversality assertion is stored
as an unproved field of a record.
-/

public noncomputable section

open Function Projectivization TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- CE03/LI02/AD04, adaptation. The explicit restricted chart of the actual RP3
moment function at its `k`-th coordinate critical point. -/
def rp3LocalChart (k : Fin 4) :
    MorseChart (Fin 3 → ℝ) Floer.V5.Morse3.rp3Function
      (Floer.V5.Morse3.coordinateLine k) := by
  simpa only [Floer.V5.Morse3.rp3Function, Floer.V5.Morse3.coordinateLine] using
    projectiveMomentLocalChart (n := 3) (k := k)
      (w := fun i : Fin 4 ↦ ((i : ℕ) : ℝ))
      (fun _i hi ↦ (Nat.strictMono_cast.comp Fin.val_strictMono).injective.ne hi)

/-- CE01/CE03/LI02/AD04, construction-existence and adaptation. The symmetric
actual field can be chosen with exact linear normal forms in the displayed
projective charts. This retains the construction needed for actual flag cells. -/
theorem exists_rp3_reflection_adapted_normalForm :
    ∃ X : (x : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x,
      IsAdaptedPseudoGradient Floer.V5.Morse3.rp3Function X ∧
        (∀ (b : Fin 4) x, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (projectiveReflection b) x (X x) = X (projectiveReflection b x)) ∧
        ∀ k y, y ∈ (rp3LocalChart k).toChart.source →
          (rp3LocalChart k).coord
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
              (rp3LocalChart k).toChart y (X y)) =
            fun i ↦ -((rp3LocalChart k).weight i *
              (rp3LocalChart k).coord ((rp3LocalChart k).toChart y) i) := by
  obtain ⟨X, hX, he, hnormal⟩ := exists_projectiveAdaptedField_explicitCharts
    (w := fun i : Fin 4 ↦ ((i : ℕ) : ℝ))
    (Nat.strictMono_cast.comp Fin.val_strictMono).injective
  refine ⟨X, ?_, (fun b x ↦ ?_), ?_⟩
  · simpa only [Floer.V5.Morse3.rp3Function] using hX
  · have hr : (projectiveReflection b : ℙ ℝ (Fin 4 → ℝ) → ℙ ℝ (Fin 4 → ℝ)) =
        (fun y ↦ (Pi.mulSingle b (-1) : Fin 4 → ℤˣ) • y) :=
      funext (projectiveReflection_apply b)
    rw [hr]
    exact he (Pi.mulSingle b (-1)) x
  · simpa only [rp3LocalChart, id_eq] using hnormal

/-- CE01/CE03/LI02/AD04, construction-existence and adaptation. The explicit RP3
Morse function admits an actual adapted field equivariant under every actual
coordinate reflection, by the proved invariant metric construction. -/
theorem exists_rp3_reflection_adapted :
    ∃ X : (x : ℙ ℝ (Fin 4 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x,
      IsAdaptedPseudoGradient Floer.V5.Morse3.rp3Function X ∧
        ∀ (b : Fin 4) x, mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
          (projectiveReflection b) x (X x) = X (projectiveReflection b x) := by
  obtain ⟨X, hX, he, -⟩ := exists_rp3_reflection_adapted_normalForm
  exact ⟨X, hX, he⟩

/-- CE01/LI02, construction-existence. One actual symmetric adapted field of
the explicit RP3 Morse function, chosen from its proved geometric existence. -/
@[expose] def rp3SymmetricField (x : ℙ ℝ (Fin 4 → ℝ)) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x :=
  Classical.choose exists_rp3_reflection_adapted_normalForm x

/-- CE03/LI02/AD04, adaptation. The constructed actual field is adapted; this is a
consequence of its invariant-metric construction, not a field assumption. -/
theorem rp3SymmetricField_adapted :
    IsAdaptedPseudoGradient Floer.V5.Morse3.rp3Function rp3SymmetricField :=
  (Classical.choose_spec exists_rp3_reflection_adapted_normalForm).1

/-- CE03/LI02/AD04, adaptation. The constructed actual field has the exact derivative
equivariance used by the finite trajectory-pairing theorem. -/
theorem rp3SymmetricField_reflection (b : Fin 4) (x : ℙ ℝ (Fin 4 → ℝ)) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (projectiveReflection b) x
      (rp3SymmetricField x) = rp3SymmetricField (projectiveReflection b x) :=
  (Classical.choose_spec exists_rp3_reflection_adapted_normalForm).2.1 b x

/-- CE03/LI02/AD04, adaptation. The same chosen actual symmetric field has the
proved exact normal form in each displayed projective Morse chart. -/
theorem rp3SymmetricField_normalForm (k : Fin 4) (y : ℙ ℝ (Fin 4 → ℝ))
    (hy : y ∈ (rp3LocalChart k).toChart.source) :
    (rp3LocalChart k).coord
      (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
        (rp3LocalChart k).toChart y (rp3SymmetricField y)) =
      fun i ↦ -((rp3LocalChart k).weight i *
        (rp3LocalChart k).coord ((rp3LocalChart k).toChart y) i) :=
  (Classical.choose_spec exists_rp3_reflection_adapted_normalForm).2.2 k y hy

end JainFirst.PaperFaithful.Pearl2
