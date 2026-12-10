module

public import JainFirst.ParametricTransversality

/-!
# The original relative section in the Sard--Smale product convention

The original source is State × (ℝ × Parameter). Selection treats the geometric
line as part of the state and keeps the relative parameter fixed. The section
below is the literal original composite with product reassociation.
The derivative is transported by its canonical linear isometry; no second
section, weight, frame, norm, or physical readout is selected.
-/

@[expose] public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Unconditional.RelativeHomotopyRegularity

set_option autoImplicit false

variable {X P Y : Type*}

/-- The literal original residual with its product factors regrouped. -/
def reassociateSection (Ψ : X × (ℝ × P) → Y) : (X × ℝ) × P → Y :=
  fun q ↦ Ψ (q.1.1, (q.1.2, q.2))

@[simp] theorem reassociateSection_apply (Ψ : X × (ℝ × P) → Y)
    (x : X) (τ : ℝ) (c : P) :
    reassociateSection Ψ ((x, τ), c) = Ψ (x, (τ, c)) := rfl

/-- Holding the same relative parameter fixed gives the original
state-plus-neck equation, definitionally. -/
theorem reassociateSection_fixedParameter (Ψ : X × (ℝ × P) → Y) (c : P) :
    (fun q : X × ℝ ↦ reassociateSection Ψ (q, c)) =
      (fun q : X × ℝ ↦ Ψ (q.1, (q.2, c))) := rfl

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The actual fixed-parameter derivative is unchanged by regrouping. -/
theorem reassociateSection_geometricDerivative (Ψ : X × (ℝ × P) → Y)
    (c : P) (q : X × ℝ) :
    fderiv ℝ (fun z : X × ℝ ↦ reassociateSection Ψ (z, c)) q =
      fderiv ℝ (fun z : X × ℝ ↦ Ψ (z.1, (z.2, c))) q := rfl

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The joint derivative includes the same original state, neck and
relative-parameter directions through the canonical product isometry. -/
theorem reassociateSection_hasFDerivAt
    {Ψ : X × (ℝ × P) → Y} {D : X × (ℝ × P) →L[ℝ] Y}
    {x : X} {τ : ℝ} {c : P} (hΨ : HasFDerivAt Ψ D (x, (τ, c))) :
    HasFDerivAt (reassociateSection Ψ)
      (D.comp ((LinearIsometryEquiv.prodAssoc ℝ X ℝ P).toContinuousLinearEquiv.toContinuousLinearMap))
      ((x, τ), c) := by
  let A : ((X × ℝ) × P) →L[ℝ] X × (ℝ × P) :=
    (LinearIsometryEquiv.prodAssoc ℝ X ℝ P).toContinuousLinearEquiv.toContinuousLinearMap
  exact hΨ.comp ((x, τ), c) A.hasFDerivAt

/-- Joint smoothness transports through the same reassociation. -/
theorem reassociateSection_contDiffAt
    {Ψ : X × (ℝ × P) → Y} {x : X} {τ : ℝ} {c : P}
    (hΨ : ContDiffAt ℝ ∞ Ψ (x, (τ, c))) :
    ContDiffAt ℝ ∞ (reassociateSection Ψ) ((x, τ), c) := by
  let A : ((X × ℝ) × P) →L[ℝ] X × (ℝ × P) :=
    (LinearIsometryEquiv.prodAssoc ℝ X ℝ P).toContinuousLinearEquiv.toContinuousLinearMap
  exact hΨ.comp ((x, τ), c) A.contDiff.contDiffAt

/-- Universal surjectivity is preserved by the bijective product
reassociation, without any restriction of the relative directions. -/
theorem reassociateSection_surjective_fderiv
    {Ψ : X × (ℝ × P) → Y} {x : X} {τ : ℝ} {c : P}
    (hΨ : DifferentiableAt ℝ Ψ (x, (τ, c)))
    (hOnto : Surjective (fderiv ℝ Ψ (x, (τ, c)))) :
    Surjective (fderiv ℝ (reassociateSection Ψ) ((x, τ), c)) := by
  rw [(reassociateSection_hasFDerivAt hΨ.hasFDerivAt).fderiv]
  exact hOnto.comp (LinearIsometryEquiv.prodAssoc ℝ X ℝ P).surjective

end JainFirst.Unconditional.RelativeHomotopyRegularity
