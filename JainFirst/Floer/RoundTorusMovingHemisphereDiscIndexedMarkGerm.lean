module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedSection
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedAugmentedLinearization
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscAugmentedMarkGerm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFredholm
import all JainFirst.NativeInterface.V2.Decorated

/-! The exact sliced zero set of the actual indexed nonlinear CR section
has an open marked-coordinate germ. No bootstrap or quotient identification
is asserted here: the geometric representative is attached by explicit
nearby smooth returns in these same coordinates. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 85000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Y" => Lp E q μ
local notation "R" => (Fin 3 → ℝ)
local notation "σ" => roundTorusMovingHemisphereDiscIndexedSlice
local notation "A" => roundTorusMovingHemisphereDiscIndexedSlicedResidual
local notation "S" => roundTorusMovingHemisphereDiscIndexedSection
local notation "ev" => roundTorusMovingHemisphereDiscIndexedEvaluation

/-- Literal normalized zero carrier, used unchanged in the endpoint predicate. -/
abbrev RoundTorusMovingHemisphereDiscIndexedZero (hq : 2 < q) :=
  {x : (σ hq).ker // S hq x.val = 0}

/-- The true normalized zero vector. -/
def roundTorusMovingHemisphereDiscIndexedZeroOrigin (hq : 2 < q) :
    RoundTorusMovingHemisphereDiscIndexedZero hq :=
  ⟨0, roundTorusMovingHemisphereDiscIndexedSection_zero hq⟩

/-- Smooth inverse-coordinate germ of the actual sliced zero set, read
by the literal moving/constant Cayley trace vector. -/
theorem exists_roundTorusMovingHemisphereDiscIndexedMarkGerm (hq : 2 < q) :
    ∃ k : OpenPartialHomeomorph (RoundTorusMovingHemisphereDiscIndexedZero hq) R,
      roundTorusMovingHemisphereDiscIndexedZeroOrigin hq ∈ k.source ∧
      k (roundTorusMovingHemisphereDiscIndexedZeroOrigin hq) = 0 ∧
      ∀ x ∈ k.source, k x = ev hq x.val.val := by
  let X := (σ hq).ker
  let i : X →L[ℝ] U := (σ hq).ker.subtypeL
  let A₀ : X →L[ℝ] Y := A hq
  let e : X →L[ℝ] R := (ev hq).comp i
  let F₀ : X → Y := S hq ∘ i
  let : CompleteSpace U := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace X := (σ hq).isClosed_ker.completeSpace_coe
  have hbij : Bijective (A₀.prod e) := roundTorusMovingHemisphereDiscIndexedAugmented_bijective hq
  have hci : ContDiff ℝ ∞ i :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) («E» := X) («F» := U) (n := ∞) i
  have hc : ContDiff ℝ ∞ F₀ := (contDiff_roundTorusMovingHemisphereDiscIndexedSection hq).comp hci
  have hA := hasFDerivAt_roundTorusMovingHemisphereDiscIndexedSection hq
  have hi := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) («E» := X) («F» := U) (x := (0 : X)) i
  have hz : i (0 : X) = (0 : U) := i.map_zero
  have hb : HasFDerivAt F₀ A₀ 0 := (hz.symm ▸ hA).comp 0 hi
  have hF₀ : F₀ 0 = 0 := roundTorusMovingHemisphereDiscIndexedSection_zero hq
  exact exists_roundTorusMovingHemisphereDisc_augmentedMarkGerm
    (X := X) («Y» := Y) («R» := R) F₀ A₀ e hc hb hF₀ hbij

end JainFirst.NativeInterface.V2
