module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedClock
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The finite physical readout of the very same retained moving-boundary tube.
The third field is differentiated together with the taper; the physical
horizontal term thus includes the shear drift. The bounded length field is
only for reading the original s-dependent coefficients under their collars. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- Ambient shear acts on the exact included complex planar factor,
and leaves all embedded sphere factors unchanged. -/
def planarGaugeAmbientMotion (r : ℝ) (x : A) : A :=
  ((cylindricalTestComplexShear W.C W.H r x.1.1, x.1.2), x.2)

theorem contDiff_planarGaugeAmbientMotion :
    ContDiff ℝ ∞ (fun p : ℝ × A ↦ planarGaugeAmbientMotion W p.1 p.2) :=
  (((contDiff_cylindricalTestComplexShear W.C W.H).comp
    (contDiff_fst.prodMk contDiff_snd.fst.fst)).prodMk contDiff_snd.fst.snd).prodMk contDiff_snd.snd


/-- Injectivity of the true ambient derivative at all shear times follows
from the actual opposite-time inverse, not from smallness of the motion. -/
theorem injective_fderiv_planarGaugeAmbientMotion (r : ℝ) (x : A) :
    Injective (fderiv ℝ (planarGaugeAmbientMotion W r) x) := by
  let f : A → A := planarGaugeAmbientMotion W r
  let g : A → A := planarGaugeAmbientMotion W (-r)
  have he : g ∘ f = id := by
    funext y
    rcases y with ⟨⟨z, y₀⟩, y₁⟩
    simp [f, g, planarGaugeAmbientMotion, cylindricalTestComplexShear_add]
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hd := fderiv_comp x (hg.differentiable (by simp) (f x))
    (hf.differentiable (by simp) x)
  rw [he, fderiv_id] at hd
  intro v w h
  have heq := congrArg (fderiv ℝ g (f x)) h
  change ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) v =
    ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) w at heq
  rwa [← hd, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply] at heq

theorem planarGaugeAmbientMotion_inclusion (r : ℝ) (x : Target) :
    planarGaugeAmbientMotion W r (i x) = i (planarGaugeMotion W r x) := by
  simp only [planarGaugeAmbientMotion, planarGaugeMotion, cobordismFixedBoundary_fullAmbientInclusion,
    cobordismFixedBoundary_prodAmbient_apply, SmoothEmbedding.coe_id, id_eq]

/-- At each compactified source point this records the exact source clock,
the taper, and the original compact tube's feature. -/
def compactContinuationPhysicalFeature
    (boundedLength : C(ChordInterval, ℝ)) (base : C(Square, Base)) : C(Square, Feature) :=
  ⟨fun q ↦ ((boundedLength q.1, (q.2 : ℝ)), (taperedGaugeClock forward q, base q)),
    ((boundedLength.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_taperedGaugeClock forward).prodMk base.continuous)⟩

/-- Compose *the retained* compact readout with the physical forward shear.
The derivative in its finite feature coordinates sees the full motion of the
actual tube, including both source derivatives of the taper. -/
def continuationPhysicalReadout (baseReadout : Base × Fibre → A) (p : Feature × Fibre) : A :=
  planarGaugeAmbientMotion W p.1.2.1 (baseReadout (p.1.2.2, p.2))

theorem contDiff_continuationPhysicalReadout
    {baseReadout : Base × Fibre → A} (h : ContDiff ℝ ∞ baseReadout) :
    ContDiff ℝ ∞ (continuationPhysicalReadout W baseReadout) :=
  (contDiff_planarGaugeAmbientMotion W).comp
    (contDiff_fst.snd.fst.prodMk (h.comp (contDiff_fst.snd.snd.prodMk contDiff_snd)))

theorem compactContinuationPhysicalFeature_clock
    (c : C(ChordInterval, ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (base : C(Square, Base)) {z : Point} (hz : z ∈ closedStrip) :
    (stripMap (compactContinuationPhysicalFeature forward c base) z).1 =
      (continuationBoundedLength 1 z.1, z.2) := by
  change (c (stripParameter z.1), (chordParameter z.2 : ℝ)) = _
  exact Prod.ext (hc z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))

theorem contDiffOn_compactContinuationPhysicalFeature
    (c : C(ChordInterval, ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (base : C(Square, Base)) (hb : ContDiffOn ℝ ∞ (stripMap base) closedStrip) :
    ContDiffOn ℝ ∞ (stripMap (compactContinuationPhysicalFeature forward c base)) closedStrip := by
  have hc' : ContDiff ℝ ∞ (fun z : Point ↦ c (stripParameter z.1)) := by
    simp only [hc]
    exact (contDiff_continuationBoundedLength 1).comp contDiff_fst
  have ht : ContDiffOn ℝ ∞ (fun z : Point ↦ (chordParameter z.2 : ℝ)) closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  exact (hc'.contDiffOn.prodMk ht).prodMk ((contDiffOn_taperedGaugeClock forward).prodMk hb)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Exact off-shell finite readout after pushing the chart back to the original
member's moving track. It agrees at every displacement of the same tube, not
just at the solution or on a compact support. -/
theorem continuationPhysicalReadout_eq_tube
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    {v : C(Square, Target)} (F : CobordismFixedBoundaryAmbientFrame i v)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ v F.matrix)
    (c : C(ChordInterval, ℝ))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube I (M := Target) δ planes) (hr : S.radius ≤ T.radius)
    (hTube : ∀ q x, S.compactTube (q, x) =
      planarGaugeMotion W (taperedGaugeClock forward q) (T.tube (q, x)))
    (z : Point) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    continuationPhysicalReadout W T.smoothReadout
      (stripMap (compactContinuationPhysicalFeature forward c
        (cobordismFixedBoundaryFeature i v F.matrix)) z, x) = i (S.tube (z, x)) := by
  let q := (stripParameter z.1, chordParameter z.2)
  change planarGaugeAmbientMotion W (taperedGaugeClock forward q)
    (T.smoothReadout (cobordismFixedBoundaryFeature i v F.matrix q, x)) = _
  rw [← T.exact_readout q x (ball_subset_ball hr hx),
    planarGaugeAmbientMotion_inclusion, ← hTube, S.compactTube_pullback]


/-- At every compactified source point (including both full chord faces) the
same pushed finite readout has an injective vertical derivative and its value
at zero is the included center. This provides the open coefficient domain
around the actual entire compact feature range. -/
theorem continuationPhysicalReadout_centerFiniteDomain
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    {v : C(Square, Target)} (F : CobordismFixedBoundaryAmbientFrame i v)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ v F.matrix)
    (c : C(ChordInterval, ℝ)) (q : Square) :
    let feature := compactContinuationPhysicalFeature forward c
      (cobordismFixedBoundaryFeature i v F.matrix) q
    let readout := continuationPhysicalReadout W T.smoothReadout
    Injective (NativeSelectedContinuationSection.vertical readout (feature, 0)) ∧
      readout (feature, 0) = i (planarGaugeMotion W (taperedGaugeClock forward q) (v q)) := by
  dsimp only
  let f := cobordismFixedBoundaryFeature i v F.matrix q
  let x := compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature i v F.matrix) q
  let g := continuationPhysicalReadout W T.smoothReadout
  let m : A → A := planarGaugeAmbientMotion W (taperedGaugeClock forward q)
  have hv := hasFDerivAt_fiberDerivative T.smoothReadout
    (T.readout_smooth.differentiable (by simp) (f, 0))
  have hg := hasFDerivAt_fiberDerivative g
    ((contDiff_continuationPhysicalReadout W T.readout_smooth).differentiable (by simp) (x, 0))
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hcomp := (hm.differentiable (by simp) (T.smoothReadout (f, 0))).hasFDerivAt.comp (0 : Fibre) hv
  have he : NativeSelectedContinuationSection.vertical g (x, 0) =
      (fderiv ℝ m (T.smoothReadout (f, 0))).comp (fiberDerivative T.smoothReadout (f, 0)) :=
    by simpa only [NativeSelectedContinuationSection.vertical, fiberDerivative] using hg.unique hcomp
  refine ⟨he.symm ▸ (injective_fderiv_planarGaugeAmbientMotion W _ _).comp
    (T.readout_deriv_injective q 0 (mem_ball_self T.radius_pos)), ?_⟩
  change planarGaugeAmbientMotion W (taperedGaugeClock forward q)
    (T.smoothReadout (f, 0)) = _
  rw [← T.exact_readout q 0 (mem_ball_self T.radius_pos), T.center_eq,
    planarGaugeAmbientMotion_inclusion]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
