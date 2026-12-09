module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Residual
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ChartTubeH
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ResidualForcing

/-!
# Axiom audit of packages O1 (`Onto/Residual.lean`) and O2 (`Onto/ChartTubeH.lean`)

Every public theorem of the two modules depends only on the three standard axioms (enforced guards).

Reduction checks (`example`s): with `X = 0`, each statement of the originals
(`Conjugacy/TubeResidual.lean`, `Conjugacy/TubeSmooth.lean`, `Conjugacy/ChartTube.lean:324–451`) is recovered from
its `H`-version, with no further hypothesis; for the chart lemmas `X = 0` satisfies `hX` exactly when the Hamiltonian
vector field vanishes, in particular under the originals' `hZero`.
-/

/-! ## `Onto/Residual.lean` -/

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.sliceResidualH_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.sliceResidualH_zero

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ambientVariationH_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ambientVariationH_zero

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.hasDerivAt_sliceResidualH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.hasDerivAt_sliceResidualH

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.sliceResidualH_zero_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.sliceResidualH_zero_congr

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ambientVariationH_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ambientVariationH_congr

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeAmbientResidualH_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeAmbientResidualH_zero

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeResidualH_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeResidualH_zero

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeResidualH_hasFDerivAt_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeResidualH_hasFDerivAt_apply

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.contDiffAt_tubeResidualH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.contDiffAt_tubeResidualH

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeResidualH_derivative_conjugate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.tubeResidualH_derivative_conjugate

/-! ## `Onto/ChartTubeH.lean` -/

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.RealTube.ambient_stripResidualH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.RealTube.ambient_stripResidualH

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.RealTube.frame_stripResidual_eqH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.RealTube.frame_stripResidual_eqH

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.RealTube.fderiv_sectionMap_aeH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.RealTube.fderiv_sectionMap_aeH

/-! ## `Onto/ResidualForcing.lean` (agreement with `NativeBaseQuotientHamiltonianForcing`, `B = −J X`) -/

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.sliceResidualH_eq_forcedSliceResidual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.sliceResidualH_eq_forcedSliceResidual

/--
info: 'JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ambientVariationH_eq_forcedAmbientVariation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ambientVariationH_eq_forcedAmbientVariation

/-! ## Reduction to the originals at `X = 0` -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ResidualAudit

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance bo1ResidualAudit_factOneLeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- `hasDerivAt_sliceResidual` (`TubeResidual.lean:104`) from the `H`-version at `X = 0`. -/
example {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Jt : ℝ × W → W →L[ℝ] W}
    {M : ℝ × Point → W} {w : Point} (hM : ContDiffAt ℝ 2 M (0, w))
    (hJ : DifferentiableAt ℝ Jt (w.2, M (0, w))) :
    HasDerivAt (sliceResidual Jt M w) (ambientVariation Jt M w) 0 := by
  have h := hasDerivAt_sliceResidualH (X := 0) hM hJ (differentiableAt_const _)
  rwa [sliceResidualH_zero, ambientVariationH_zero] at h

/-- `ambientVariation_congr` (`TubeResidual.lean:127`) from the `H`-version at `X = 0`. -/
example {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {Jt : ℝ × W → W →L[ℝ] W}
    {M₁ M₂ : ℝ × Point → W} {w : Point}
    (h0 : (fun w' ↦ M₁ (0, w')) =ᶠ[𝓝 w] fun w' ↦ M₂ (0, w'))
    (hv : timeVariation M₁ =ᶠ[𝓝 w] timeVariation M₂) :
    ambientVariation Jt M₁ w = ambientVariation Jt M₂ w := by
  rw [← ambientVariationH_zero Jt M₁ w, ← ambientVariationH_zero Jt M₂ w]
  exact ambientVariationH_congr h0 hv

section Tube

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- `tubeResidual_hasFDerivAt_apply` (`TubeResidual.lean:237`) from the `H`-version at `X = 0`. -/
example {Jt : ℝ × W → W →L[ℝ] W} {τ : Point × E → W} {x η : Point → E} {w : Point}
    (hτ : ContDiffAt ℝ 2 τ (w, x w)) (hx : ContDiffAt ℝ 2 x w) (hη : ContDiffAt ℝ 2 η w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ (w, x w)))
    (hinj : Injective (vertical τ w (x w)))
    (hzero : tubeAmbientResidual Jt τ w (pointJet x w) = 0)
    {D : E × E × E →L[ℝ] E} (hD : HasFDerivAt (tubeResidual Jt τ w) D (pointJet x w)) :
    D (pointJet η w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ w (x w))
      (ambientVariation Jt (tubeFamily τ x η) w) := by
  have h := tubeResidualH_hasFDerivAt_apply (X := 0) hτ hx hη hJ (differentiableAt_const _) hinj
    (by rw [tubeAmbientResidualH_zero]; exact hzero) (by rw [tubeResidualH_zero]; exact hD)
  rwa [ambientVariationH_zero] at h

/-- `contDiffAt_tubeResidual` (`TubeSmooth.lean:44`) from the `H`-version at `X = 0`. -/
example {Jt : ℝ × W → W →L[ℝ] W} {τ : Point × E → W} {w : Point} {x : E}
    (hτ : ContDiffAt ℝ 2 τ (w, x)) (hJ : ContDiffAt ℝ 1 Jt (w.2, τ (w, x)))
    (hinj : Injective (vertical τ w x)) (p : E × E) :
    ContDiffAt ℝ 1 (tubeResidual Jt τ w) (x, p) := by
  rw [← tubeResidualH_zero Jt τ]
  exact contDiffAt_tubeResidualH hτ hJ contDiffAt_const hinj p

/-- `tubeResidual_derivative_conjugate` (`TubeResidual.lean:372`) from the `H`-version at `X = 0`. -/
example {Jt : ℝ × W → W →L[ℝ] W}
    {τ₁ τ₂ : Point × E → W} {x₁ x₂ η₁ η₂ : Point → E} {w : Point}
    (hτ₁ : ContDiffAt ℝ 2 τ₁ (w, x₁ w)) (hτ₂ : ContDiffAt ℝ 2 τ₂ (w, x₂ w))
    (hx₁ : ContDiffAt ℝ 2 x₁ w) (hx₂ : ContDiffAt ℝ 2 x₂ w)
    (hη₁ : ContDiffAt ℝ 2 η₁ w) (hη₂ : ContDiffAt ℝ 2 η₂ w)
    (hJ : DifferentiableAt ℝ Jt (w.2, τ₁ (w, x₁ w)))
    (hinj₁ : Injective (vertical τ₁ w (x₁ w))) (hinj₂ : Injective (vertical τ₂ w (x₂ w)))
    (hrange : LinearMap.range (vertical τ₁ w (x₁ w) : E →ₗ[ℝ] W) =
      LinearMap.range (vertical τ₂ w (x₂ w) : E →ₗ[ℝ] W))
    (hmap : (fun w' ↦ τ₁ (w', x₁ w')) =ᶠ[𝓝 w] fun w' ↦ τ₂ (w', x₂ w'))
    (hvar : (fun w' ↦ vertical τ₁ w' (x₁ w') (η₁ w')) =ᶠ[𝓝 w]
      fun w' ↦ vertical τ₂ w' (x₂ w') (η₂ w'))
    (hzero : tubeAmbientResidual Jt τ₁ w (pointJet x₁ w) = 0)
    {D₁ D₂ : E × E × E →L[ℝ] E}
    (hD₁ : HasFDerivAt (tubeResidual Jt τ₁ w) D₁ (pointJet x₁ w))
    (hD₂ : HasFDerivAt (tubeResidual Jt τ₂ w) D₂ (pointJet x₂ w)) :
    D₁ (pointJet η₁ w) = cobordismFixedBoundary_smoothLeftInverse (vertical τ₁ w (x₁ w))
      (vertical τ₂ w (x₂ w) (D₂ (pointJet η₂ w))) :=
  tubeResidualH_derivative_conjugate (X := 0) hτ₁ hτ₂ hx₁ hx₂ hη₁ hη₂ hJ (differentiableAt_const _)
    hinj₁ hinj₂ hrange hmap hvar (by rw [tubeAmbientResidualH_zero]; exact hzero)
    (by rw [tubeResidualH_zero]; exact hD₁) (by rw [tubeResidualH_zero]; exact hD₂)

end Tube

section Chart

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- Under the originals' `hZero`, the field `X = 0` satisfies `hX` (audit helper). -/
private theorem zero_hX_of_hZero {form : SmoothTwoForm I M} {A : StripData form} (i : M → W)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0) :
    ∀ t x, (0 : ℝ × W → W) (t, i x) = mfderiv I 𝓘(ℝ, W) i x
      (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x) := by
  intro t x
  rw [show (fun y ↦ A.hamiltonian (t, y)) = fun _ ↦ 0 from funext (hZero t),
    SmoothTwoForm.hamiltonianVectorField_const]
  exact (map_zero (mfderiv I 𝓘(ℝ, W) i x)).symm

/-- `RealTube.ambient_stripResidual` (`ChartTube.lean:324`) from the `H`-version at `X = 0`. -/
example {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} (R : RealTube c)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {lower upper : BraneData I M}
    (hc : c.SectionRealized A input output lower upper) (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ openStrip) :
    mfderiv I 𝓘(ℝ, W) i (stripMap (c.map b) z) (stripResidual A (c.map b) z) =
      tubeAmbientResidual Jt (R.ambient i) z (pointJet ξ z) := by
  rw [← tubeAmbientResidualH_zero]
  exact RealTube.ambient_stripResidualH R i hi hc Jt hJt 0 (zero_hX_of_hZero i hZero) hb hξ hjet hz

/-- `RealTube.frame_stripResidual_eq` (`ChartTube.lean:366`) from the `H`-version at `X = 0`. -/
example {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} (R : RealTube c)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {lower upper : BraneData I M}
    (hc : c.SectionRealized A input output lower upper)
    (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x)) (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {b : StripW1p δ c.planes 4} (hb : b ∈ c.core) {ξ : Point → E} (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ) {z : Point} (hz : z ∈ openStrip) :
    c.frame b z (stripResidual A (c.map b) z) = tubeResidual Jt (R.ambient i) z (pointJet ξ z) := by
  rw [← tubeResidualH_zero]
  exact RealTube.frame_stripResidual_eqH R i hi hc hiInj Jt hJt 0 (zero_hX_of_hZero i hZero) hb hξ
    hjet hz

/-- `RealTube.fderiv_sectionMap_ae` (`ChartTube.lean:382`) from the `H`-version at `X = 0`. -/
example {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} {δ : ℝ}
    {c : StripSectionChart A input output 4 δ} (R : RealTube c)
    (i : M → W) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i) {lower upper : BraneData I M}
    (hc : c.SectionRealized A input output lower upper)
    (hiInj : ∀ x, Injective (mfderiv I 𝓘(ℝ, W) i x)) (Jt : ℝ × W → W →L[ℝ] W)
    (hJt : ∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v))
    (hJs : ∀ t x, ContDiffAt ℝ 1 Jt (t, i x))
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {b₀ : StripW1p δ c.planes 4} (hb₀ : b₀ ∈ c.core) {ξ₀ : Point → E}
    (hξ₀ : ContDiffOn ℝ ∞ ξ₀ closedStrip) (hjet₀ : (b₀.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ₀)
    (k : StripW1p δ c.planes 4) :
    (fderiv ℝ c.sectionMap b₀ k : Point → E) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • fderiv ℝ (tubeResidual Jt (R.ambient i) z) (pointJet ξ₀ z)
        (Real.exp (-(δ * |z.1|)) • k.val z) := by
  rw [← tubeResidualH_zero]
  exact RealTube.fderiv_sectionMap_aeH R i hi hc hiInj Jt hJt hJs 0 (zero_hX_of_hZero i hZero)
    (fun _ _ ↦ contDiffAt_const) hb₀ hξ₀ hjet₀ k

end Chart

end JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.ResidualAudit
