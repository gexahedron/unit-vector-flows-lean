module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.NativeRelativeContinuationSectionGaugeLocal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompact

/-!
# Exact local coefficient tails for the original moving relative family

The physical tube is transported with the actual moving lower boundary.
A one-unit margin beyond the common tail supplies a source-neighbourhood
identity, so both horizontal derivatives and the vertical frame are retained.
Combining this geometric fact with the original translated Hamiltonian tails
proves equality of the complete zeroth coefficients at every displacement.
No coefficient-freezing conclusion is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Λ" => HilbertParameters

variable {D : Type} [Fintype D]
local notation "Target(" D ")" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model(" D ")" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre(" D ")" => ((ℂ × (R² × R²)) × (D → R²))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The original physical gauge is the identity on a source neighbourhood
of every point beyond the enlarged local tail, for every target point. -/
theorem relativeContinuationTubeGauge_eventually_identity (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (z : Point)
    (hfar : |T₀| + 3 ≤ |z.1|) :
    ∀ᶠ w : Point in 𝓝 z, ∀ y : Target(D),
      (relativeContinuationTubeGauge W forward T₀ T).action
        (stripParameter w.1, chordParameter w.2) y = y := by
  have hN : {w : Point | |T₀| + 2 < |w.1|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_abs.comp continuous_fst)).mem_nhds
      (by change |T₀| + 2 < |z.1|; linarith)
  filter_upwards [hN] with w hw y
  exact sectionGaugeMotion_local_tails W forward T₀ hT
    (mem_sourceTails_of_le_abs (le_of_lt hw)) (chordParameter w.2) y

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre(D)}
  (S : SpatialStripTube Model(D) (M := Target(D)) δ planes)
  {form : SmoothTwoForm Model(D) Target(D)} {A : StripData form} {O K : Set Target(D)}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The complete native zeroth coefficient has common local tails for the
same transported physical tube and the same original translated family.
The estimate includes every nearby neck, every original relative parameter,
every displaced state and both genuine source derivatives of the gauge. -/
theorem moving_gaugeZeroth_local_tails (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (c₀ c : Λ × Λ)
    (z : Point) (hfar : |T₀| + 3 ≤ |z.1|) (x : Fibre(D)) :
    (relativeMovingTube W forward S T₀ T).continuationZerothResidualInFrame
        (translatedData Kplus Kminus bplus bminus T c) z x =
      (relativeMovingTube W forward S T₀ T₀).continuationZerothResidualInFrame
        (translatedData Kplus Kminus bplus bminus T₀ c₀) z x := by
  have h₀ : T₀ ∈ Ioo (T₀ - 1) (T₀ + 1) := by constructor <;> linarith
  have hz : z.1 ∈ sourceTails (|T₀| + 2) :=
    mem_sourceTails_of_le_abs (by linarith)
  calc
    _ = S.continuationZerothResidualInFrame
        (translatedData Kplus Kminus bplus bminus T c) z x :=
      S.postcomposeContinuationGauge_zeroth_eq_of_eventually_identity
        (relativeContinuationTubeGauge W forward T₀ T)
        (translatedData Kplus Kminus bplus bminus T c) z
        (relativeContinuationTubeGauge_eventually_identity W forward T₀ hT z hfar) x
    _ = S.continuationZerothResidualInFrame
        (translatedData Kplus Kminus bplus bminus T₀ c₀) z x :=
      S.continuationZerothResidualInFrame_eq_of_exactData
        (moving_exact_local_tails Kplus Kminus bplus bminus T₀ hT c)
        (moving_exact_local_tails Kplus Kminus bplus bminus T₀ h₀ c₀) z hz x
    _ = _ :=
      (S.postcomposeContinuationGauge_zeroth_eq_of_eventually_identity
        (relativeContinuationTubeGauge W forward T₀ T₀)
        (translatedData Kplus Kminus bplus bminus T₀ c₀) z
        (relativeContinuationTubeGauge_eventually_identity W forward T₀ h₀ z hfar) x).symm

end JainFirst.Pairwise.NativeRelativeContinuationMoving
