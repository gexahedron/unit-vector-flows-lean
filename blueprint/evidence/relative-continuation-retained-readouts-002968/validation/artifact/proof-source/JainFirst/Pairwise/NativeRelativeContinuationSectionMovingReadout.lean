module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# The retained finite readout under the actual relative boundary motion

The shear time depends on the parameter and finite source feature, never on
the displaced state.  Its vertical derivative is therefore the exact chain
rule with the original vertical derivative.  The ambient shear is invertible
at every real time and leaves every sphere factor unchanged, so the complete
injective normalization domain is identical before and after the motion.
In particular no new source neighborhood or radius is selected.

The final readback uses the original relative clock and the literal
`relativeMovingTube`.  The finite bounded source clock is exact on the
original neighborhood of the reference neck.  A retained reference readout
is an explicit input; neither its existence nor the completed nonlinear
coefficient construction is assumed to follow from this module.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout

open Floer Floer.V4 NativeInterface.V2
  NativeSelectedContinuationSection NativeCylindricalSelectedComparison
  NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- The original ambient product, without any reindexing of sphere factors. -/
def ambientSphereOpen : Set Ambient :=
  {y | y.1.2.1 ≠ 0 ∧ y.1.2.2 ≠ 0 ∧ ∀ d, y.2 d ≠ 0}

theorem isOpen_ambientSphereOpen : IsOpen (ambientSphereOpen (D := D)) := by
  have hlast : IsOpen {y : Ambient | ∀ d, y.2 d ≠ 0} := by
    have he : {y : Ambient | ∀ d, y.2 d ≠ 0} =
        ⋂ d, {y : Ambient | y.2 d ≠ 0} := by ext y; simp
    rw [he]
    exact isOpen_iInter_of_finite fun d ↦
      isOpen_ne_fun ((continuous_apply d).comp continuous_snd) continuous_const
  exact (isOpen_ne_fun continuous_fst.snd.fst continuous_const).inter
    ((isOpen_ne_fun continuous_fst.snd.snd continuous_const).inter hlast)

theorem inclusion_mem_ambientSphereOpen (x : Target) :
    incl x ∈ ambientSphereOpen (D := D) := by
  have h : (x.1.2.1 : Vec3) ≠ 0 ∧ (x.1.2.2 : Vec3) ≠ 0 ∧
      ∀ d, (x.2 d : Vec3) ≠ 0 :=
    ⟨ne_zero_of_mem_unit_sphere x.1.2.1,
      ne_zero_of_mem_unit_sphere x.1.2.2,
      fun d ↦ ne_zero_of_mem_unit_sphere (x.2 d)⟩
  simpa only [ambientSphereOpen, Set.mem_ofPred_eq,
    cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_prodAmbient_apply,
    cobordismFixedBoundary_sphereInclusion, cobordismFixedBoundary_sphereProductInclusion,
    SmoothEmbedding.coe_ofIsSmoothEmbedding, sphereProductInclusion] using h

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

omit [Fintype D] in
/-- Domain preservation holds for every shear time, not only bounded times. -/
@[simp] theorem planarGaugeAmbientMotion_mem_ambientSphereOpen (t : ℝ) (y : Ambient) :
    planarGaugeAmbientMotion W t y ∈ ambientSphereOpen (D := D) ↔
      y ∈ ambientSphereOpen (D := D) := Iff.rfl

section GeneralReadout

variable {E X P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The parameter-dependent readout uses the same base displacement. -/
def shearReadout (τ : P × X → ℝ) (q : X × E → Ambient)
    (p : P × (X × E)) : Ambient :=
  planarGaugeAmbientMotion W (τ (p.1, p.2.1)) (q p.2)

theorem contDiff_shearReadout
    {τ : P × X → ℝ} {q : X × E → Ambient}
    (hτ : ContDiff ℝ ∞ τ) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (shearReadout W τ q) :=
  (contDiff_planarGaugeAmbientMotion W).comp
    ((hτ.comp (contDiff_fst.prodMk contDiff_snd.fst)).prodMk
      (hq.comp contDiff_snd))

theorem contDiff_shearReadout_atParameter
    {τ : P × X → ℝ} {q : X × E → Ambient}
    (hτ : ContDiff ℝ ∞ τ) (hq : ContDiff ℝ ∞ q) (a : P) :
    ContDiff ℝ ∞ (fun p : X × E ↦ shearReadout W τ q (a, p)) :=
  (contDiff_shearReadout W hτ hq).comp (contDiff_const.prodMk contDiff_id)

/-- The source clock is held fixed in this vertical derivative. -/
theorem vertical_shearReadout
    {τ : P × X → ℝ} {q : X × E → Ambient}
    (hτ : ContDiff ℝ ∞ τ) (hq : ContDiff ℝ ∞ q)
    (a : P) (ξ : X) (x : E) :
    vertical (fun p : X × E ↦ shearReadout W τ q (a, p)) (ξ, x) =
      (fderiv ℝ (planarGaugeAmbientMotion W (τ (a, ξ))) (q (ξ, x))).comp
        (vertical q (ξ, x)) := by
  let g : X × E → Ambient := fun p ↦ shearReadout W τ q (a, p)
  let m : Ambient → Ambient := planarGaugeAmbientMotion W (τ (a, ξ))
  have hqv := hasFDerivAt_fiberDerivative q
    (hq.differentiable (by simp) (ξ, x))
  have hgv := hasFDerivAt_fiberDerivative g
    ((contDiff_shearReadout_atParameter W hτ hq a).differentiable (by simp) (ξ, x))
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hcomp :=
    (hm.differentiable (by simp) (q (ξ, x))).hasFDerivAt.comp x hqv
  simpa only [g, m, shearReadout, vertical, fiberDerivative] using hgv.unique hcomp

theorem injective_vertical_shearReadout_iff
    {τ : P × X → ℝ} {q : X × E → Ambient}
    (hτ : ContDiff ℝ ∞ τ) (hq : ContDiff ℝ ∞ q)
    (a : P) (ξ : X) (x : E) :
    Injective (vertical (fun p : X × E ↦ shearReadout W τ q (a, p)) (ξ, x)) ↔
      Injective (vertical q (ξ, x)) := by
  rw [vertical_shearReadout W hτ hq]
  constructor
  · intro h v w hvw
    apply h
    exact congrArg (fderiv ℝ (planarGaugeAmbientMotion W (τ (a, ξ))) (q (ξ, x))) hvw
  · intro h
    exact (injective_fderiv_planarGaugeAmbientMotion W _ _).comp h

/-- The entire original coefficient domain is retained, in both directions. -/
theorem domain_shearReadout_eq
    {τ : P × X → ℝ} {q : X × E → Ambient}
    (hτ : ContDiff ℝ ∞ τ) (hq : ContDiff ℝ ∞ q) (a : P) :
    domain (fun p : X × E ↦ shearReadout W τ q (a, p))
        (ambientSphereOpen (D := D)) =
      domain q (ambientSphereOpen (D := D)) := by
  ext p
  change (Injective (vertical (fun p : X × E ↦ shearReadout W τ q (a, p))
      (p.1.1, p.2)) ∧ shearReadout W τ q (a, (p.1.1, p.2)) ∈
        ambientSphereOpen (D := D)) ↔
    (Injective (vertical q (p.1.1, p.2)) ∧ q (p.1.1, p.2) ∈
        ambientSphereOpen (D := D))
  rw [injective_vertical_shearReadout_iff W hτ hq]
  rfl

/-- No parameter-dependent radius or smaller feature neighborhood is needed. -/
theorem domain_shearReadout_contains_original
    {τ : P × X → ℝ} {q : X × E → Ambient}
    (hτ : ContDiff ℝ ∞ τ) (hq : ContDiff ℝ ∞ q)
    {U : Set (X × (Point →L[ℝ] X))} {r : ℝ}
    (hDomain : U ×ˢ ball (0 : E) r ⊆ domain q (ambientSphereOpen (D := D)))
    (a : P) :
    U ×ˢ ball (0 : E) r ⊆
      domain (fun p : X × E ↦ shearReadout W τ q (a, p))
        (ambientSphereOpen (D := D)) := by
  rw [domain_shearReadout_eq W hτ hq]
  exact hDomain

end GeneralReadout

/-- The finite clock is smooth on all finite feature coordinates. -/
def relativeFiniteClock (forward : Bool) (T₀ : ℝ) (p : ℝ × Point) : ℝ :=
  (1 - p.2.2) * (compactClock forward p.1 (stripParameter p.2.1) -
    compactClock forward T₀ (stripParameter p.2.1))

theorem contDiff_relativeFiniteClock (forward : Bool) (T₀ : ℝ) :
    ContDiff ℝ ∞ (relativeFiniteClock forward T₀) :=
  (contDiff_const.sub contDiff_snd.snd).mul
    (((contDiff_compactClock_stripParameter forward).comp
      (contDiff_fst.prodMk contDiff_snd.fst)).sub
    ((contDiff_compactClock_stripParameter forward).comp
      (contDiff_const.prodMk contDiff_snd.fst)))

theorem relativeFiniteClock_eq_sectionGaugeClock
    (forward : Bool) (T₀ T : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    relativeFiniteClock forward T₀ (T, z) =
      sectionGaugeClock forward T₀ T (stripParameter z.1, chordParameter z.2) := by
  simp only [relativeFiniteClock, sectionGaugeClock]
  rw [show (chordParameter z.2 : ℝ) = z.2 from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]

/-- The bounded source remains in the same exact tail as the original one. -/
theorem sectionGaugeClock_at_boundedLength
    (forward : Bool) (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1)) (s : ℝ) (t : ChordInterval) :
    sectionGaugeClock forward T₀ T
        (stripParameter (continuationBoundedLength (|T₀| + 2) s), t) =
      sectionGaugeClock forward T₀ T (stripParameter s, t) := by
  by_cases hleft : s ≤ -(|T₀| + 2)
  · rw [sectionGaugeClock_local_tails forward T₀ hT
        (Or.inl (continuationBoundedLength_le_left (by positivity) hleft)),
      sectionGaugeClock_local_tails forward T₀ hT (Or.inl hleft)]
  by_cases hright : |T₀| + 2 ≤ s
  · rw [sectionGaugeClock_local_tails forward T₀ hT
        (Or.inr (le_continuationBoundedLength_right (by positivity) hright)),
      sectionGaugeClock_local_tails forward T₀ hT (Or.inr hright)]
  · rw [continuationBoundedLength_eq_of_mem ⟨le_of_not_ge hleft, le_of_not_ge hright⟩]

section ActualRelativeReadout

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The original reference readout moved by the actual relative clock. -/
def relativePhysicalReadout (forward : Bool) (T₀ : ℝ) (source : X → Point)
    (q : X × E → Ambient) : ℝ × (X × E) → Ambient :=
  shearReadout W
    (fun p : ℝ × X ↦ relativeFiniteClock forward T₀ (p.1, source p.2)) q

omit [Fintype D] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- At the reference parameter the retained finite readout is literally
the original one, at every feature and displacement. -/
@[simp] theorem relativePhysicalReadout_reference (forward : Bool) (T : ℝ)
    (source : X → Point) (q : X × E → Ambient) (p : X × E) :
    relativePhysicalReadout W forward T source q (T, p) = q p := by
  simp [relativePhysicalReadout, shearReadout, relativeFiniteClock,
    planarGaugeAmbientMotion]

theorem contDiff_relativePhysicalReadout (forward : Bool) (T₀ : ℝ)
    {source : X → Point} {q : X × E → Ambient}
    (hsource : ContDiff ℝ ∞ source) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (relativePhysicalReadout W forward T₀ source q) :=
  contDiff_shearReadout W
    ((contDiff_relativeFiniteClock forward T₀).comp
      (contDiff_fst.prodMk (hsource.comp contDiff_snd))) hq

theorem domain_relativePhysicalReadout_eq (forward : Bool) (T₀ : ℝ)
    {source : X → Point} {q : X × E → Ambient}
    (hsource : ContDiff ℝ ∞ source) (hq : ContDiff ℝ ∞ q) (T : ℝ) :
    domain (fun p : X × E ↦ relativePhysicalReadout W forward T₀ source q (T, p))
        (ambientSphereOpen (D := D)) =
      domain q (ambientSphereOpen (D := D)) :=
  domain_shearReadout_eq W
    ((contDiff_relativeFiniteClock forward T₀).comp
      (contDiff_fst.prodMk (hsource.comp contDiff_snd))) hq T

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- At every displaced state of the original ball, the finite readout is
exactly the actual transported tube, including its whole original source. -/
theorem relativePhysicalReadout_eq_tube
    (forward : Bool) (T₀ : ℝ) {T : ℝ}
    (hT : T ∈ Ioo (T₀ - 1) (T₀ + 1))
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    (source : X → Point) (q : X × Fibre → Ambient) (χ : Point → X)
    (hsource : ∀ z ∈ Floer.closedStrip,
      source (χ z) = (continuationBoundedLength (|T₀| + 2) z.1, z.2))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) S.radius,
      q (χ z, x) = incl (S.tube (z, x)))
    {z : Point} (hz : z ∈ Floer.closedStrip) {x : Fibre} (hx : x ∈ ball 0 S.radius) :
    relativePhysicalReadout W forward T₀ source q (T, (χ z, x)) =
      incl ((relativeMovingTube W forward S T₀ T).tube (z, x)) := by
  change planarGaugeAmbientMotion W
    (relativeFiniteClock forward T₀ (T, source (χ z))) (q (χ z, x)) = _
  rw [hsource z hz, hRead z hz x hx]
  have hclock :
      relativeFiniteClock forward T₀
          (T, (continuationBoundedLength (|T₀| + 2) z.1, z.2)) =
        sectionGaugeClock forward T₀ T (stripParameter z.1, chordParameter z.2) := by
    rw [relativeFiniteClock_eq_sectionGaugeClock forward T₀ T
      (show (continuationBoundedLength (|T₀| + 2) z.1, z.2) ∈ Floer.closedStrip from hz)]
    exact sectionGaugeClock_at_boundedLength forward T₀ hT z.1 (chordParameter z.2)
  rw [hclock, planarGaugeAmbientMotion_inclusion]
  rfl

end ActualRelativeReadout
end JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
