module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
import all JainFirst.Floer.StripDomain

/-!
Exact finite-clock readout transport for one retained compact tube.
This is a geometry-only input to the joint fixed finite-H constructor.
The compact tube, its supplied frame, the raw weighted tube and its radius
are fixed inputs; the physical tube is their literal gauge postcomposition.
No clock continuity, gauge construction, frame budget or PDE is re-proved.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × Base)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- Only the clock slot is generalized. The base feature still belongs to
the literal supplied compact tube and frame. -/
def clockedPhysicalFeature
    (c : C(ChordInterval, ℝ)) (τ : C(Square, ℝ)) (base : C(Square, Base)) :
    C(Square, Feature) :=
  ⟨fun q ↦ ((c q.1, (q.2 : ℝ)), (τ q, base q)),
    ((c.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).prodMk
      (τ.continuous.prodMk base.continuous)⟩

/-- The bounded source field reads coefficients only; the physical strip
and all of its source derivatives remain at the original source z. -/
theorem clockedPhysicalFeature_source
    (c : C(ChordInterval, ℝ)) (τ : C(Square, ℝ)) (base : C(Square, Base))
    (cap : ℝ) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength cap s)
    {z : Point} (hz : z ∈ closedStrip) :
    (stripMap (clockedPhysicalFeature c τ base) z).1 =
      (continuationBoundedLength cap z.1, z.2) :=
  Prod.ext (hc z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

/-- The clock is exactly the original finite-neck clock, not the one-way
comparison clock. This is an identity of the physical feature slot. -/
theorem clockedPhysicalFeature_finiteNeckClock
    (forward : Bool) (T : ℝ) (c : C(ChordInterval, ℝ))
    (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    (base : C(Square, Base)) {z : Point} (hz : z ∈ closedStrip) :
    (stripMap (clockedPhysicalFeature c τ base) z).2.1 =
      (1 - z.2) * compactClock forward T (stripParameter z.1) := by
  change τ (stripParameter z.1, chordParameter z.2) = _
  rw [hτ, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- Exact off-shell readout at every displacement of the same radius.
The physical chart is definitionally the postcomposition of this S,
not an arbitrary second existential tube. -/
theorem readout_postcompose_exact
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    {v : C(Square, Target)} (frame : CobordismFixedBoundaryAmbientFrame incl v)
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v frame.matrix)
    (c : C(ChordInterval, ℝ)) (τ : C(Square, ℝ))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes)
    (hCompact : S.compactTube = C.tube) (hr : S.radius ≤ C.radius)
    (g : ContinuationTubeGauge I (M := Target))
    (hAction : ∀ q y, g.action q y = planarGaugeMotion W (τ q) y)
    (z : Point) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    continuationPhysicalReadout W C.smoothReadout
      (stripMap (clockedPhysicalFeature c τ
        (cobordismFixedBoundaryFeature incl v frame.matrix)) z, x) =
      incl ((S.postcomposeContinuationGauge g).tube (z, x)) := by
  let q := (stripParameter z.1, chordParameter z.2)
  change planarGaugeAmbientMotion W (τ q)
    (C.smoothReadout (cobordismFixedBoundaryFeature incl v frame.matrix q, x)) = _
  rw [← C.exact_readout q x (ball_subset_ball hr hx), planarGaugeAmbientMotion_inclusion]
  change incl (planarGaugeMotion W (τ q) (C.tube (q, x))) =
    incl (g.action q (S.tube (z, x)))
  rw [hAction, ← S.compactTube_pullback z x, hCompact]

/-- Fixed-T specialization, with the original finite clock supplied
literally. No relative Hamiltonian data, state weight, frame or radius
is changed by this readout lemma. -/
theorem finiteNeck_readout_postcompose_exact
    (forward : Bool) (T : ℝ)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    {v : C(Square, Target)} (frame : CobordismFixedBoundaryAmbientFrame incl v)
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v frame.matrix)
    (c : C(ChordInterval, ℝ)) (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes)
    (hCompact : S.compactTube = C.tube) (hr : S.radius ≤ C.radius)
    (g : ContinuationTubeGauge I (M := Target))
    (hAction : ∀ q y, g.action q y =
      planarGaugeMotion W ((1 - (q.2 : ℝ)) * compactClock forward T q.1) y)
    (z : Point) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    continuationPhysicalReadout W C.smoothReadout
      (stripMap (clockedPhysicalFeature c τ
        (cobordismFixedBoundaryFeature incl v frame.matrix)) z, x) =
      incl ((S.postcomposeContinuationGauge g).tube (z, x)) := by
  apply readout_postcompose_exact W frame C c τ S hCompact hr g _ z hx
  intro q y
  rw [hτ]
  exact hAction q y

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport.readout_postcompose_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readout_postcompose_exact

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport.finiteNeck_readout_postcompose_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteNeck_readout_postcompose_exact

end JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport
