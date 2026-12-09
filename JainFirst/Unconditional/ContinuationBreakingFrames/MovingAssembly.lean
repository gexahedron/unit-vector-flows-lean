module

public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSections
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingSplice

/-!
# The retained frames of one moving breaking (roadmap R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
moving constructor `selectedMoving` (agent `cbf-m`).

For a member `a₀` of an admissible continuation family on the noncompact edge-first ambient
`(ℂ × (S² × S²)) × (D → S²)` with the moving lower track `c ↦ cobordismFixedBoundaryLower
(movingProfile W forward c) K₀` and a fixed upper brane, an exact collar to a ZERO-Hamiltonian end
datum, chord-flow coordinates `C` (whose flow is then the identity, MovingFlow.lean), a K-strip `w`
and an endpoint strip `u` with bounded ambient first jets:

`NegativeMovingFrames` / `PositiveMovingFrames`: the TYPE of admissible retained families of a moving
breaking (a `NegativeBreakingFrames` / `PositiveBreakingFrames` family of Interfaces.lean with the
fixed transports and their certificates (`Tu_certified`, `Tw_certified`), the spliced rotation fields of the sphere part, their bounds, the alignments and the
O3 identities, the fixed clock and base readout, and `features_eq`: the retained frame IS the ambient
frame `movingAmbientFrame` of the spliced field); consequences about every member (hence the retained
one): `frame_beyond`, `frame_central`, `features_frame`, `features_frame_beyond`,
`features_frame_central`; `mono`.

`nonempty_negativeMovingFrames` / `nonempty_positiveMovingFrames`: ONE such family (structured
conclusion) about the literal preglue family,
with the published moving branes `movingEndBrane`, tube radius, coefficient domain, coefficient maps and
background set fixed before the neck length (`exists_uniformMovingSections`), the frame of the
planar-gauge pullback of the preglue being the product of the constant identity on the planar factor and
the spliced rotation fields of the sphere part (`movingAmbientFrame`, `exists_*MovingRotationFields`).

Compact sets fixed before `R`: one compact image `KP` of all large preglues (Neck.lean), its planar-gauge
pullback `Kv` (the taper clock ranges over a compact set), planar positions `Kc`, the moving features
`movingFeatures p Kc` at the midpoint sphere part `p` of `w`, and the boundary positions on the closed
branes `range j₀`, `range j₁`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "S₀" => Floer.closedStrip
local notation "mid" => stripTransportMidpoint
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-! ## Two tools -/

/-- The strip derivative of a smooth map of a strip map. -/
theorem norm_fderivWithin_comp_smooth_le {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {G : X → Y} (hG : ContDiff ℝ ∞ G) {f : Point → X}
    {z : Point} (hz : z ∈ S₀) (hf : DifferentiableWithinAt ℝ f S₀ z) :
    ‖fderivWithin ℝ (fun z ↦ G (f z)) S₀ z‖ ≤ ‖fderiv ℝ G (f z)‖ * ‖fderivWithin ℝ f S₀ z‖ := by
  have hD := ((hG.differentiable (by simp) (f z)).hasFDerivAt.comp_hasFDerivWithinAt z
    hf.hasFDerivWithinAt).fderivWithin (uniqueDiffOn_closedStrip_sections z hz)
  change ‖fderivWithin ℝ (G ∘ f) S₀ z‖ ≤ _
  rw [hD]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- A rotation field transported along an equality of maps (same matrices). -/
def RotationField.ofEq {D : Type} [Fintype D] {u u' : C(Square, D → UnitSphere)} (h : u = u')
    (F : RotationField u) : RotationField u' where
  matrix := F.matrix
  orthogonal := F.orthogonal
  transport d q := by
    subst h
    exact F.transport d q
  smooth := F.smooth

theorem RotationField.ofEq_matrixMap {D : Type} [Fintype D] {u u' : C(Square, D → UnitSphere)}
    (h : u = u') (F : RotationField u) : (F.ofEq h).matrixMap = F.matrixMap := rfl

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => (Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))
local notation "Jet" => ((Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3)))) × (Point →L[ℝ] (Point × (ℝ × CobordismFixedBoundaryFeatures
    ((ℂ × (R² × R²)) × (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingAssemblyBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingAssemblyBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingAssemblyFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingAssemblyFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingAssemblyJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance movingAssemblyJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- The planar gauge does not move the sphere part. -/
theorem sphereCoordsC_pullback (P : C(Square, Target)) :
    sphereCoordsC (planarGaugePullbackCenter W forward P) = sphereCoordsC P := by
  refine ContinuousMap.ext fun q ↦ funext fun i ↦ ?_
  rcases i with b | d
  · cases b <;> rfl
  · rfl

/-- **The ambient first jet of the planar-gauge pullback**: one bound for every centre whose ambient
positions lie in a fixed compact set. -/
theorem exists_pullback_fderiv_bound {Kimg : Set Amb} (hK : IsCompact Kimg) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (P : C(Square, Target)),
      ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap P) S₀ → (∀ p, incl (P p) ∈ Kimg) → ∀ z ∈ S₀,
        ‖fderivWithin ℝ (fun z ↦ incl (stripMap (planarGaugePullbackCenter W forward P) z)) S₀ z‖ ≤
          C * (B + ‖fderivWithin ℝ (fun z ↦ incl (stripMap P z)) S₀ z‖) := by
  let mA : ℝ × Amb → Amb := fun p ↦ planarGaugeAmbientMotion W (-p.1) p.2
  have hmA : ContDiff ℝ ∞ mA :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_fst.neg.prodMk contDiff_snd)
  let τc : C(Square, ℝ) := ⟨taperedGaugeClock forward, continuous_taperedGaugeClock forward⟩
  have hK' : IsCompact (range τc ×ˢ Kimg) := (isCompact_range τc.continuous).prod hK
  obtain ⟨Cm, hCm0, hCm⟩ := exists_fderiv_bound_of_compact hmA hK'
  obtain ⟨BR, hBR0, hBR⟩ := exists_taperedGaugeClock_firstJetBound forward
  refine ⟨Cm, BR, hCm0, hBR0, fun P hP hPK z hz ↦ ?_⟩
  let τ : Point → ℝ := fun z ↦ taperedGaugeClock forward (stripParameter z.1, chordParameter z.2)
  let f : Point → ℝ × Amb := fun z ↦ (τ z, incl (stripMap P z))
  have hτ : ContDiffOn ℝ ∞ τ S₀ := contDiffOn_taperedGaugeClock forward
  have hPi : ContDiffOn ℝ ∞ (fun z ↦ incl (stripMap P z)) S₀ :=
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn hP).contDiffOn
  have hτd := (hτ.differentiableOn (by simp) z hz)
  have hPd := (hPi.differentiableOn (by simp) z hz)
  have heq : (fun z ↦ incl (stripMap (planarGaugePullbackCenter W forward P) z)) =
      fun z ↦ mA (f z) := by
    funext z
    exact (planarGaugeAmbientMotion_inclusion W _ _).symm
  rw [heq]
  have hfz : f z ∈ range τc ×ˢ Kimg :=
    ⟨mem_range_self (stripParameter z.1, chordParameter z.2), hPK _⟩
  have hD : HasFDerivWithinAt f ((fderivWithin ℝ τ S₀ z).prod
      (fderivWithin ℝ (fun z ↦ incl (stripMap P z)) S₀ z)) S₀ z :=
    hτd.hasFDerivWithinAt.prodMk hPd.hasFDerivWithinAt
  have hfd : ‖fderivWithin ℝ f S₀ z‖ ≤ BR + ‖fderivWithin ℝ (fun z ↦ incl (stripMap P z)) S₀ z‖ := by
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz), ContinuousLinearMap.opNorm_prod,
      Prod.norm_def]
    exact max_le ((hBR z hz).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left hBR0)
  refine (norm_fderivWithin_comp_smooth_le hmA hz hD.differentiableWithinAt).trans ?_
  exact mul_le_mul (hCm _ hfz) hfd (norm_nonneg _) hCm0

/-- The fixed compact sets of the pulled-back centres: planar gauge images of a compact set. -/
def pullbackImage (KP : Set Target) : Set Target :=
  (fun p : ℝ × Target ↦ planarGaugeMotion W (-p.1) p.2) ''
    (range (taperedGaugeClock forward) ×ˢ KP)

theorem isCompact_pullbackImage {KP : Set Target} (hKP : IsCompact KP) :
    IsCompact (pullbackImage W forward KP) :=
  ((isCompact_range (continuous_taperedGaugeClock forward)).prod hKP).image
    ((contMDiff_planarGaugeMotion W).continuous.comp (continuous_fst.neg.prodMk continuous_snd))

theorem pullback_mem_pullbackImage {KP : Set Target} {P : C(Square, Target)} (hP : ∀ p, P p ∈ KP)
    (q : Square) : planarGaugePullbackCenter W forward P q ∈ pullbackImage W forward KP :=
  ⟨(taperedGaugeClock forward q, P q), ⟨mem_range_self q, hP q⟩, rfl⟩

/-! ### The types of admissible retained families of a moving breaking -/

/-- **The admissible retained frames of a negative moving breaking** (the TYPE of which one member
is retained). A `NegativeBreakingFrames` family read by the full edge-first inclusion, together with
the data that produced its frames: the fixed certified transports `Tu`, `Tw` of the sphere parts of
the two pieces (zero Hamiltonian: the chord flow is the identity, so the pieces need no
straightening); for every `R ≥ start` the spliced rotation field `field R` of the sphere part of the
preglue, with its derivative bound `frameBound` fixed before `R`, the constant alignments and the O3
identities off the splice window (`field_left`, `field_right`); the ambient first-jet bound
`mapBound` of the planar-gauge pullback of the preglue and the derivative bound `ambientBound` of the
retained ambient frame, both fixed before `R`; the fixed clock; the fixed base readout of which the
readout is the physical readout, with its centre identities on the fixed features; and
`features_eq`: the retained features at `R` are the physical features of the frame features of the
ambient frame `movingAssemble` (identity on the planar factor, the rotations on the sphere factors)
of `field R` along the pulled-back preglue, i.e. the retained frame IS that ambient frame. The
sections are a per-`R` choice; no continuity in `R` is stated
(`continuation-maps--breaking-equation-continuity` may re-select a neck-continuous member). -/
structure NegativeMovingFrames
    {form : SmoothTwoForm IM Target}
    {K : ContinuationData form} {lower upper : ChordInterval → Set Target}
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target) (δ : ℝ)
    {P : StripData form} {L₀ L₁ : Set Target}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) extends
    NegativeBreakingFrames (cobordismFixedBoundary_fullAmbientInclusion D) Feature lowerBrane
      upperBrane δ C w u where
  /-- Fixed certified transports of the sphere part of the endpoint strip. -/
  Tu : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i)
  /-- Fixed certified transports of the sphere part of the `K`-strip. -/
  Tw : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i)
  /-- The spliced rotation field of the sphere part of the preglue at each neck length. -/
  field : ∀ R, start ≤ R → RotationField (sphereCoordsC (negativeBreakingPreglue C w u R))
  /-- Its derivative bound, fixed before the neck length. -/
  frameBound : ℝ
  field_bound : ∀ R (hR : start ≤ R), ∀ z ∈ S₀,
    ‖fderivWithin ℝ (stripMap (field R hR).matrixMap) S₀ z‖ ≤ frameBound
  /-- The constant left alignments. -/
  leftAlign : ∀ R, start ≤ R → Bool ⊕ D → M₃
  leftAlign_mem : ∀ R (hR : start ≤ R) i, leftAlign R hR i ∈ SO₃
  /-- O3 beyond the window: the fixed transport of `u(· + R)` times a constant rotation. -/
  field_left : ∀ R (hR : start ≤ R) i, ∀ z ∈ S₀, z.1 ≤ -(R / 2) - 1 →
    (field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (Tu i).matrix (z.1 + R, z.2) * leftAlign R hR i
  /-- The constant right alignments. -/
  rightAlign : ∀ R, start ≤ R → Bool ⊕ D → M₃
  rightAlign_mem : ∀ R (hR : start ≤ R) i, rightAlign R hR i ∈ SO₃
  /-- O3 on the central region: the fixed transport of `w` times a constant rotation. -/
  field_right : ∀ R (hR : start ≤ R) i, ∀ z ∈ S₀, -(R / 2) + 1 ≤ z.1 →
    (field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (Tw i).matrix z * rightAlign R hR i
  /-- The ambient first-jet bound of the pulled-back preglue, fixed before the neck length. -/
  mapBound : ℝ
  map_bound : ∀ R, start ≤ R → ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
    incl (stripMap (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)) z))
      S₀ z‖ ≤ mapBound
  /-- The derivative bound of the retained ambient frame, fixed before the neck length. -/
  ambientBound : ℝ
  ambient_bound : ∀ R (hR : start ≤ R), ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap
    (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
      ((field R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤ ambientBound
  /-- The fixed bounded clock. -/
  clock : C(ChordInterval, ℝ)
  clock_eq : ∀ s, clock (stripParameter s) = continuationBoundedLength 1 s
  /-- The frame part of a feature is its last component. -/
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2.2
  /-- The fixed base readout. -/
  baseReadout : Base × Fibre → Amb
  baseReadout_smooth : ContDiff ℝ ∞ baseReadout
  /-- The readout is the physical readout of the base readout. -/
  readout_eq : coefficients.readout = continuationPhysicalReadout W baseReadout
  /-- At the centre of every fixed feature the base readout is the position and its vertical
  derivative is the frame matrix. -/
  baseReadout_centre : ∀ f ∈ coefficients.featureSet, baseReadout (f.2.2, 0) = f.2.2.2.1 ∧
    (fderiv ℝ baseReadout (f.2.2, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre) = f.2.2.2.2
  /-- **The retained frame is the ambient frame of the spliced rotation field** of the sphere part,
  along the pulled-back preglue. -/
  features_eq : ∀ (R : ℝ) (hR : start ≤ R), (frames R hR).features =
    compactContinuationPhysicalFeature forward clock (cobordismFixedBoundaryFeature incl
      (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
      (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
        ((field R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix)
  /-- The fixed transport of the sphere part of the endpoint strip has certified tails. -/
  Tu_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i)
    (Tu i).matrix
  /-- The fixed transport of the sphere part of the `K`-strip has certified tails. -/
  Tw_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC w.map) i)
    (Tw i).matrix

/-- **The admissible retained frames of a positive moving breaking** (the TYPE of which one member
is retained): as `NegativeMovingFrames`, for the positive preglue family (O3: the fixed transport of
`w` on the central region `s ≤ R/2 - 1`, of `u(· - R)` beyond `s ≥ R/2 + 1`). Per-`R` choice; no
continuity in `R`. -/
structure PositiveMovingFrames
    {form : SmoothTwoForm IM Target}
    {K : ContinuationData form} {lower upper : ChordInterval → Set Target}
    (lowerBrane upperBrane : ChordInterval → BraneData IM Target) (δ : ℝ)
    {P : StripData form} {L₀ L₁ : Set Target}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) extends
    PositiveBreakingFrames (cobordismFixedBoundary_fullAmbientInclusion D) Feature lowerBrane
      upperBrane δ C w u where
  /-- Fixed certified transports of the sphere part of the `K`-strip. -/
  Tw : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC w.map) i)
  /-- Fixed certified transports of the sphere part of the endpoint strip. -/
  Tu : ∀ i, SphereStripTransport (stripSphereCoordinate (sphereCoordsC u.map) i)
  /-- The spliced rotation field of the sphere part of the preglue at each neck length. -/
  field : ∀ R, start ≤ R → RotationField (sphereCoordsC (positiveBreakingPreglue C w u R))
  /-- Its derivative bound, fixed before the neck length. -/
  frameBound : ℝ
  field_bound : ∀ R (hR : start ≤ R), ∀ z ∈ S₀,
    ‖fderivWithin ℝ (stripMap (field R hR).matrixMap) S₀ z‖ ≤ frameBound
  /-- The constant left alignments. -/
  leftAlign : ∀ R, start ≤ R → Bool ⊕ D → M₃
  leftAlign_mem : ∀ R (hR : start ≤ R) i, leftAlign R hR i ∈ SO₃
  /-- O3 on the central region: the fixed transport of `w` times a constant rotation. -/
  field_left : ∀ R (hR : start ≤ R) i, ∀ z ∈ S₀, z.1 ≤ R / 2 - 1 →
    (field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (Tw i).matrix z * leftAlign R hR i
  /-- The constant right alignments. -/
  rightAlign : ∀ R, start ≤ R → Bool ⊕ D → M₃
  rightAlign_mem : ∀ R (hR : start ≤ R) i, rightAlign R hR i ∈ SO₃
  /-- O3 beyond the window: the fixed transport of `u(· - R)` times a constant rotation. -/
  field_right : ∀ R (hR : start ≤ R) i, ∀ z ∈ S₀, R / 2 + 1 ≤ z.1 →
    (field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (Tu i).matrix (z.1 - R, z.2) * rightAlign R hR i
  /-- The ambient first-jet bound of the pulled-back preglue, fixed before the neck length. -/
  mapBound : ℝ
  map_bound : ∀ R, start ≤ R → ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
    incl (stripMap (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)) z))
      S₀ z‖ ≤ mapBound
  /-- The derivative bound of the retained ambient frame, fixed before the neck length. -/
  ambientBound : ℝ
  ambient_bound : ∀ R (hR : start ≤ R), ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap
    (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
      ((field R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤ ambientBound
  /-- The fixed bounded clock. -/
  clock : C(ChordInterval, ℝ)
  clock_eq : ∀ s, clock (stripParameter s) = continuationBoundedLength 1 s
  /-- The frame part of a feature is its last component. -/
  frameFeature_eq : ∀ f, coefficients.frameFeature f = f.2.2
  /-- The fixed base readout. -/
  baseReadout : Base × Fibre → Amb
  baseReadout_smooth : ContDiff ℝ ∞ baseReadout
  /-- The readout is the physical readout of the base readout. -/
  readout_eq : coefficients.readout = continuationPhysicalReadout W baseReadout
  /-- At the centre of every fixed feature the base readout is the position and its vertical
  derivative is the frame matrix. -/
  baseReadout_centre : ∀ f ∈ coefficients.featureSet, baseReadout (f.2.2, 0) = f.2.2.2.1 ∧
    (fderiv ℝ baseReadout (f.2.2, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre) = f.2.2.2.2
  /-- **The retained frame is the ambient frame of the spliced rotation field** of the sphere part,
  along the pulled-back preglue. -/
  features_eq : ∀ (R : ℝ) (hR : start ≤ R), (frames R hR).features =
    compactContinuationPhysicalFeature forward clock (cobordismFixedBoundaryFeature incl
      (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
      (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
        ((field R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix)
  /-- The fixed transport of the sphere part of the `K`-strip has certified tails. -/
  Tw_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC w.map) i)
    (Tw i).matrix
  /-- The fixed transport of the sphere part of the endpoint strip has certified tails. -/
  Tu_certified : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (sphereCoordsC u.map) i)
    (Tu i).matrix

section MovingFacts

variable {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lowerBrane upperBrane : ChordInterval → BraneData (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))} {δ : ℝ}
  {P : StripData form} {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

namespace NegativeMovingFrames

variable {W forward} {input : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
  (T : NegativeMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- The retained preglues have the midpoint value of `w`. -/
theorem preglue_mid (R : ℝ) (hR : T.start ≤ R) :
    negativeBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
  have h4 := T.preglue_at.four_le
  refine (T.preglue_at.at_length R hR).central_compact (mid, mid) ?_
  change stripParameter (-(R / 2) + 1) ≤ stripTransportMidpoint
  rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
  exact stripParameter_strictMono.monotone (by linarith)

/-- **O3 for the retained moving family, beyond the splice** (named moving analogue of
`NegativeCompactFrames.frame_beyond`): for `s ≤ -R/2 - 1` the rotation field of the sphere part whose
ambient frame is retained is the FIXED certified transport of the sphere part of `u(· + R)` times a
constant `SO(3)` alignment (zero Hamiltonian: no chord-flow rotation). -/
theorem frame_beyond (R : ℝ) (hR : T.start ≤ R) (i : Bool ⊕ D) (z : Point) (hz : z ∈ S₀)
    (hzR : z.1 ≤ -(R / 2) - 1) :
    (T.field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (T.Tu i).matrix (z.1 + R, z.2) * T.leftAlign R hR i :=
  T.field_left R hR i z hz hzR

/-- **O3 for the retained moving family, central region**: for `s ≥ -R/2 + 1` the rotation field of
the sphere part whose ambient frame is retained is the FIXED certified transport of the sphere part
of `w` times a constant `SO(3)` alignment. -/
theorem frame_central (R : ℝ) (hR : T.start ≤ R) (i : Bool ⊕ D) (z : Point) (hz : z ∈ S₀)
    (hzR : -(R / 2) + 1 ≤ z.1) :
    (T.field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (T.Tw i).matrix z * T.rightAlign R hR i :=
  T.field_right R hR i z hz hzR

/-- **The retained moving frame matrix** at `R` is `movingAssemble` (identity on the planar factor,
the read rotations on the sphere factors) of the spliced rotation matrices, at the midpoint sphere
part of `w`. -/
theorem features_frame (R : ℝ) (hR : T.start ≤ R) (q : Square) :
    ((T.frames R hR).features q).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid))) ((T.field R hR).matrixMap q) := by
  rw [T.features_eq R hR, ← T.preglue_mid R hR]
  rfl

/-- **O3 on the retained moving features, beyond the splice.** -/
theorem features_frame_beyond (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ S₀)
    (hzR : z.1 ≤ -(R / 2) - 1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid)))
        (fun i ↦ stripMap (T.Tu i).matrix (z.1 + R, z.2) * T.leftAlign R hR i) := by
  rw [T.features_frame R hR]
  congr 1
  funext i
  exact T.frame_beyond R hR i z hz hzR

/-- **O3 on the retained moving features, central region.** -/
theorem features_frame_central (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ S₀)
    (hzR : -(R / 2) + 1 ≤ z.1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid)))
        (fun i ↦ stripMap (T.Tw i).matrix z * T.rightAlign R hR i) := by
  rw [T.features_frame R hR]
  congr 1
  funext i
  exact T.frame_central R hR i z hz hzR

/-- Increasing the threshold keeps every retained datum ("only thresholds may increase"). -/
def mono (R₁ : ℝ) (h : T.start ≤ R₁) :
    NegativeMovingFrames W forward lowerBrane upperBrane δ C w u where
  toNegativeBreakingFrames := T.toNegativeBreakingFrames.mono R₁ h
  Tu := T.Tu
  Tw := T.Tw
  field R hR := T.field R (h.trans hR)
  frameBound := T.frameBound
  field_bound R hR := T.field_bound R (h.trans hR)
  leftAlign R hR := T.leftAlign R (h.trans hR)
  leftAlign_mem R hR := T.leftAlign_mem R (h.trans hR)
  field_left R hR := T.field_left R (h.trans hR)
  rightAlign R hR := T.rightAlign R (h.trans hR)
  rightAlign_mem R hR := T.rightAlign_mem R (h.trans hR)
  field_right R hR := T.field_right R (h.trans hR)
  mapBound := T.mapBound
  map_bound R hR := T.map_bound R (h.trans hR)
  ambientBound := T.ambientBound
  ambient_bound R hR := T.ambient_bound R (h.trans hR)
  clock := T.clock
  clock_eq := T.clock_eq
  frameFeature_eq := T.frameFeature_eq
  baseReadout := T.baseReadout
  baseReadout_smooth := T.baseReadout_smooth
  readout_eq := T.readout_eq
  baseReadout_centre := T.baseReadout_centre
  features_eq R hR := T.features_eq R (h.trans hR)
  Tu_certified := T.Tu_certified
  Tw_certified := T.Tw_certified

end NegativeMovingFrames

namespace PositiveMovingFrames

variable {W forward} {output : C(ChordInterval, CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
  (T : PositiveMovingFrames W forward lowerBrane upperBrane δ C w u)

/-- The retained preglues have the midpoint value of `w`. -/
theorem preglue_mid (R : ℝ) (hR : T.start ≤ R) :
    positiveBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
  have h4 := T.preglue_at.four_le
  refine (T.preglue_at.at_length R hR).central_compact (mid, mid) ?_
  change stripTransportMidpoint ≤ stripParameter (R / 2 - 1)
  rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
  exact stripParameter_strictMono.monotone (by linarith)

/-- **O3 for the retained moving family, central region**: for `s ≤ R/2 - 1` the rotation field of
the sphere part whose ambient frame is retained is the FIXED certified transport of the sphere part
of `w` times a constant `SO(3)` alignment. -/
theorem frame_central (R : ℝ) (hR : T.start ≤ R) (i : Bool ⊕ D) (z : Point) (hz : z ∈ S₀)
    (hzR : z.1 ≤ R / 2 - 1) :
    (T.field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (T.Tw i).matrix z * T.leftAlign R hR i :=
  T.field_left R hR i z hz hzR

/-- **O3 for the retained moving family, beyond the splice**: for `s ≥ R/2 + 1` the rotation field of
the sphere part whose ambient frame is retained is the FIXED certified transport of the sphere part
of `u(· - R)` times a constant `SO(3)` alignment. -/
theorem frame_beyond (R : ℝ) (hR : T.start ≤ R) (i : Bool ⊕ D) (z : Point) (hz : z ∈ S₀)
    (hzR : R / 2 + 1 ≤ z.1) :
    (T.field R hR).matrix i (stripParameter z.1, chordParameter z.2) =
      stripMap (T.Tu i).matrix (z.1 - R, z.2) * T.rightAlign R hR i :=
  T.field_right R hR i z hz hzR

/-- **The retained moving frame matrix** at `R` is `movingAssemble` (identity on the planar factor,
the read rotations on the sphere factors) of the spliced rotation matrices, at the midpoint sphere
part of `w`. -/
theorem features_frame (R : ℝ) (hR : T.start ≤ R) (q : Square) :
    ((T.frames R hR).features q).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid))) ((T.field R hR).matrixMap q) := by
  rw [T.features_eq R hR, ← T.preglue_mid R hR]
  rfl

/-- **O3 on the retained moving features, central region.** -/
theorem features_frame_central (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ S₀)
    (hzR : z.1 ≤ R / 2 - 1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid)))
        (fun i ↦ stripMap (T.Tw i).matrix z * T.leftAlign R hR i) := by
  rw [T.features_frame R hR]
  congr 1
  funext i
  exact T.frame_central R hR i z hz hzR

/-- **O3 on the retained moving features, beyond the splice.** -/
theorem features_frame_beyond (R : ℝ) (hR : T.start ≤ R) (z : Point) (hz : z ∈ S₀)
    (hzR : R / 2 + 1 ≤ z.1) :
    ((T.frames R hR).features (stripParameter z.1, chordParameter z.2)).2.2.2.2 =
      movingAssemble (sphereCoords (w.map (mid, mid)))
        (fun i ↦ stripMap (T.Tu i).matrix (z.1 - R, z.2) * T.rightAlign R hR i) := by
  rw [T.features_frame R hR]
  congr 1
  funext i
  exact T.frame_beyond R hR i z hz hzR

/-- Increasing the threshold keeps every retained datum ("only thresholds may increase"). -/
def mono (R₁ : ℝ) (h : T.start ≤ R₁) :
    PositiveMovingFrames W forward lowerBrane upperBrane δ C w u where
  toPositiveBreakingFrames := T.toPositiveBreakingFrames.mono R₁ h
  Tw := T.Tw
  Tu := T.Tu
  field R hR := T.field R (h.trans hR)
  frameBound := T.frameBound
  field_bound R hR := T.field_bound R (h.trans hR)
  leftAlign R hR := T.leftAlign R (h.trans hR)
  leftAlign_mem R hR := T.leftAlign_mem R (h.trans hR)
  field_left R hR := T.field_left R (h.trans hR)
  rightAlign R hR := T.rightAlign R (h.trans hR)
  rightAlign_mem R hR := T.rightAlign_mem R (h.trans hR)
  field_right R hR := T.field_right R (h.trans hR)
  mapBound := T.mapBound
  map_bound R hR := T.map_bound R (h.trans hR)
  ambientBound := T.ambientBound
  ambient_bound R hR := T.ambient_bound R (h.trans hR)
  clock := T.clock
  clock_eq := T.clock_eq
  frameFeature_eq := T.frameFeature_eq
  baseReadout := T.baseReadout
  baseReadout_smooth := T.baseReadout_smooth
  readout_eq := T.readout_eq
  baseReadout_centre := T.baseReadout_centre
  features_eq R hR := T.features_eq R (h.trans hR)
  Tw_certified := T.Tw_certified
  Tu_certified := T.Tu_certified

end PositiveMovingFrames

end MovingFacts

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **The admissible retained frames of a negative moving breaking exist** (structured conclusion:
a `NegativeMovingFrames` family, every datum fixed before `R`; the sections are a per-`R` choice). -/
theorem nonempty_negativeMovingFrames
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hLower : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      chordStart t).support =
        cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
    (hUpper : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      chordFinish t).support = range j₁)
    {form : SmoothTwoForm IM Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set Target}
    (family : Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K')
    (a₀ : Λ) {P : StripData form} (hH : ∀ t x, P.hamiltonian (t, x) = 0) {L₀ L₁ : Set Target}
    (hcol : NegativeExactCollar (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
      input x.val)
    (u : Strip P x y)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (NegativeMovingFrames W forward
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ C w u) := by
  classical
  -- nonempty brane carriers
  have hw₀ : planarGaugePullbackCenter W forward w.map (chordStart, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward w.map chordStart K₀ (w.atLower chordStart)
  obtain ⟨n₀, -⟩ := hw₀
  obtain ⟨n₁, -⟩ := w.atUpper chordStart
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  -- the data fixed before the neck length
  obtain ⟨Ta, Tb, Cf, hTaC, hTbC, hRF⟩ :=
    exists_negativeMovingRotationFields_certified C hH w u hcol hBu hBw
  obtain ⟨Bm, hBm⟩ := exists_negative_moving_map_bound C hH w u hcol hBu hBw
  obtain ⟨KP, hKP, hKPev⟩ := exists_negative_compactImage C w u hcol
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  let Kv := pullbackImage W forward KP
  have hKv : IsCompact Kv := isCompact_pullbackImage W forward hKP
  let Kc : Set ℂ := (fun z : Target ↦ z.1.1) '' Kv
  have hKc : IsCompact Kc := hKv.image (continuous_fst.comp continuous_fst)
  let p := sphereCoords (w.map (mid, mid))
  obtain ⟨Λ', hΛ'⟩ := exists_movingFeatures_norm_bound p hKc
  obtain ⟨Cpb, Bpb, hCpb0, _, hCpb⟩ := exists_pullback_fderiv_bound W forward
    (hKP.image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous)
  obtain ⟨Cas, hCas0, hCas⟩ := exists_movingAmbientFrame_bound p
  let Kb₀ : Set Amb := incl '' (Kv ∩ range j₀)
  let Kb₁ : Set Amb := incl '' (Kv ∩ range j₁)
  have hKb₀ : IsCompact Kb₀ :=
    (hKv.inter_right hclosed₀).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₁ : IsCompact Kb₁ :=
    (hKv.inter_right hclosed₁).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₀i : Kb₀ ⊆ range (incl ∘ j₀) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hKb₁i : Kb₁ ⊆ range (incl ∘ j₁) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨A, ℓc, hℓc, hfst, hKFA, ⟨readout₀, hro₀, hreq, hroc⟩, hA⟩ :=
    exists_uniformMovingSections W forward j₀ j₁ K₀ hj₀ hLower hUpper hω family a₀
    hδ (isCompact_movingFeatures p hKc) (fun f hf ↦ actualFrameFeature_movingFeatures p Kc hf) hΛ'
    hKb₀ hKb₀i hKb₁ hKb₁i (Cpb * (Bpb + Bm)) (Cas * Cf)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hRF.and (hBm.and hKPev))
  let start := max (max S R₀) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : R₀ ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hEx (R : ℝ) (hR : start ≤ R) := (hS R (hs₁ R hR)).1
  choose RFf hRFb hLR using hEx
  choose La hLam hLaf using fun R hR ↦ (hLR R hR).1
  choose Lb hLbm hLbf using fun R hR ↦ (hLR R hR).2
  have hmidP (R : ℝ) (hR : start ≤ R) : negativeBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
    refine (hR₀.at_length R (hs₂ R hR)).central_compact (mid, mid) ?_
    change stripParameter (-(R / 2) + 1) ≤ stripTransportMidpoint
    rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hmid (R : ℝ) (hR : start ≤ R) :
      sphereCoordsC (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)) (mid, mid) = p := by
    rw [sphereCoordsC_pullback]
    change sphereCoords (negativeBreakingPreglue C w u R (mid, mid)) = p
    rw [hmidP R hR]
  have hMapB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
      incl (stripMap (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R)) z)) S₀ z‖ ≤
        Cpb * (Bpb + Bm) := by
    intro z hz
    obtain ⟨-, hBmR, hKPR⟩ := hS R (hs₁ R hR)
    refine (hCpb _ (hR₀.at_length R (hs₂ R hR)).smooth
      (fun q ↦ ⟨negativeBreakingPreglue C w u R q, hKPR q, rfl⟩) z hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hBmR z hz]) hCpb0
  have hAmbB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap
      (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
        ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤ Cas * Cf := by
    intro z hz
    refine (hCas _ _ (hmid R hR) z hz).trans (mul_le_mul_of_nonneg_left ?_ hCas0)
    rw [RotationField.ofEq_matrixMap]
    exact hRFb R hR z hz
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ Wf : FramedSectionAt (family.data a₀) δ (fun c ↦ cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish)
        input y.val A (negativeBreakingPreglue C w u R),
        Wf.features = compactContinuationPhysicalFeature forward ℓc (cobordismFixedBoundaryFeature
          incl (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
          (movingAmbientFrame (planarGaugePullbackCenter W forward (negativeBreakingPreglue C w u R))
            ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) := by
    have hAt := hR₀.at_length R (hs₂ R hR)
    obtain ⟨-, -, hKPR⟩ := hS R (hs₁ R hR)
    let PR := negativeBreakingPreglue C w u R
    let v := planarGaugePullbackCenter W forward PR
    let RF' : RotationField (sphereCoordsC v) :=
      (RFf R hR).ofEq (sphereCoordsC_pullback W forward PR).symm
    let Fr := movingAmbientFrame v RF'
    have hvKv (q : Square) : v q ∈ Kv := pullback_mem_pullbackImage W forward hKPR q
    refine hA PR hAt.smooth (fun c ↦ hAt.atLower c) (fun c ↦ hAt.atUpper c) Fr
      (movingFeature_mem v RF' (hmid R hR) (fun q ↦ ⟨v q, hvKv q, rfl⟩)) (fun s ↦ ?_) (fun s ↦ ?_)
      (hMapB R hR) (hAmbB R hR) input y.val (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩)
      (-(R / 2) - 1) (-(R / 2) + 1) (fun z hz hz' ↦ ?_)
    · refine ⟨v (s, chordStart), ⟨hvKv _, ?_⟩, rfl⟩
      rw [hj₀]
      exact planarGaugePullbackCenter_lower W forward PR s K₀ (hAt.atLower s)
    · refine ⟨v (s, chordFinish), ⟨hvKv _, ?_⟩, rfl⟩
      change planarGaugePullbackCenter W forward PR (s, chordFinish) ∈ range j₁
      rw [planarGaugePullbackCenter_upper]
      exact hAt.atUpper s
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  exact ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := hR₀.mono (hs₂ start le_rfl)
           Tu := Ta
           Tw := Tb
           field := RFf
           frameBound := Cf
           field_bound := hRFb
           leftAlign := La
           leftAlign_mem := hLam
           field_left := fun R hR i z hz hzl ↦ by
             have h := hLaf R hR i z hz hzl
             rwa [show R / 2 - -(R / 2) = R by ring] at h
           rightAlign := Lb
           rightAlign_mem := hLbm
           field_right := fun R hR i z hz hzr ↦ by
             have h := hLbf R hR i z hz hzr
             rwa [show z.1 + (-(R / 2) - -(R / 2)) = z.1 by ring, Prod.mk.eta] at h
           mapBound := Cpb * (Bpb + Bm)
           map_bound := hMapB
           ambientBound := Cas * Cf
           ambient_bound := hAmbB
           clock := ℓc
           clock_eq := hℓc
           frameFeature_eq := hfst
           baseReadout := readout₀
           baseReadout_smooth := hro₀
           readout_eq := hreq
           baseReadout_centre := fun f hf ↦ hroc f.2.2 (hKFA f hf)
           features_eq := fun R hR ↦ Classical.choose_spec (hframes R hR)
           Tu_certified := hTaC
           Tw_certified := hTbC }⟩

/-- **The admissible retained frames of a positive moving breaking exist** (structured conclusion:
a `PositiveMovingFrames` family, every datum fixed before `R`; the sections are a per-`R` choice). -/
theorem nonempty_positiveMovingFrames
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hLower : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      chordStart t).support =
        cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
    (hUpper : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      chordFinish t).support = range j₁)
    {form : SmoothTwoForm IM Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set Target}
    (family : Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K')
    (a₀ : Λ) {P : StripData form} (hH : ∀ t x, P.hamiltonian (t, x) = 0) {L₀ L₁ : Set Target}
    (hcol : PositiveExactCollar (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁) P L₀ L₁)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip (family.data a₀) (fun c ↦ cobordismFixedBoundaryLower
      (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
      x.val output)
    (u : Strip P y x)
    (hBu : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap u.map z)) S₀ z‖ ≤ B)
    (hBw : ∃ B, ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦ incl (stripMap w.map z)) S₀ z‖ ≤ B)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (PositiveMovingFrames W forward
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ C w u) := by
  classical
  have hw₀ : planarGaugePullbackCenter W forward w.map (chordStart, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward w.map chordStart K₀ (w.atLower chordStart)
  obtain ⟨n₀, -⟩ := hw₀
  obtain ⟨n₁, -⟩ := w.atUpper chordStart
  have _ : Nonempty N₀ := ⟨n₀⟩
  have _ : Nonempty N₁ := ⟨n₁⟩
  obtain ⟨Ta, Tb, Cf, hTaC, hTbC, hRF⟩ :=
    exists_positiveMovingRotationFields_certified C hH w u hcol hBu hBw
  obtain ⟨Bm, hBm⟩ := exists_positive_moving_map_bound C hH w u hcol hBu hBw
  obtain ⟨KP, hKP, hKPev⟩ := exists_positive_compactImage C w u hcol
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  let Kv := pullbackImage W forward KP
  have hKv : IsCompact Kv := isCompact_pullbackImage W forward hKP
  let Kc : Set ℂ := (fun z : Target ↦ z.1.1) '' Kv
  have hKc : IsCompact Kc := hKv.image (continuous_fst.comp continuous_fst)
  let p := sphereCoords (w.map (mid, mid))
  obtain ⟨Λ', hΛ'⟩ := exists_movingFeatures_norm_bound p hKc
  obtain ⟨Cpb, Bpb, hCpb0, _, hCpb⟩ := exists_pullback_fderiv_bound W forward
    (hKP.image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous)
  obtain ⟨Cas, hCas0, hCas⟩ := exists_movingAmbientFrame_bound p
  let Kb₀ : Set Amb := incl '' (Kv ∩ range j₀)
  let Kb₁ : Set Amb := incl '' (Kv ∩ range j₁)
  have hKb₀ : IsCompact Kb₀ :=
    (hKv.inter_right hclosed₀).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₁ : IsCompact Kb₁ :=
    (hKv.inter_right hclosed₁).image (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous
  have hKb₀i : Kb₀ ⊆ range (incl ∘ j₀) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have hKb₁i : Kb₁ ⊆ range (incl ∘ j₁) := by
    rintro _ ⟨z, ⟨-, n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨A, ℓc, hℓc, hfst, hKFA, ⟨readout₀, hro₀, hreq, hroc⟩, hA⟩ :=
    exists_uniformMovingSections W forward j₀ j₁ K₀ hj₀ hLower hUpper hω family a₀
    hδ (isCompact_movingFeatures p hKc) (fun f hf ↦ actualFrameFeature_movingFeatures p Kc hf) hΛ'
    hKb₀ hKb₀i hKb₁ hKb₁i (Cpb * (Bpb + Bm)) (Cas * Cf)
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hRF.and (hBm.and hKPev))
  let start := max (max S R₀) 2
  have hs₁ (R : ℝ) (hR : start ≤ R) : S ≤ R :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hs₂ (R : ℝ) (hR : start ≤ R) : R₀ ≤ R :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hs₃ (R : ℝ) (hR : start ≤ R) : 2 ≤ R := (le_max_right _ _).trans hR
  have hEx (R : ℝ) (hR : start ≤ R) := (hS R (hs₁ R hR)).1
  choose RFf hRFb hLR using hEx
  choose La hLam hLaf using fun R hR ↦ (hLR R hR).1
  choose Lb hLbm hLbf using fun R hR ↦ (hLR R hR).2
  have hmidP (R : ℝ) (hR : start ≤ R) : positiveBreakingPreglue C w u R (mid, mid) = w.map (mid, mid) := by
    refine (hR₀.at_length R (hs₂ R hR)).central_compact (mid, mid) ?_
    change stripTransportMidpoint ≤ stripParameter (R / 2 - 1)
    rw [← JainFirst.Unconditional.StageGluing.Frames.Transport.stripParameter_zero]
    exact stripParameter_strictMono.monotone (by linarith [hs₃ R hR])
  have hmid (R : ℝ) (hR : start ≤ R) :
      sphereCoordsC (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)) (mid, mid) = p := by
    rw [sphereCoordsC_pullback]
    change sphereCoords (positiveBreakingPreglue C w u R (mid, mid)) = p
    rw [hmidP R hR]
  have hMapB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
      incl (stripMap (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R)) z)) S₀ z‖ ≤
        Cpb * (Bpb + Bm) := by
    intro z hz
    obtain ⟨-, hBmR, hKPR⟩ := hS R (hs₁ R hR)
    refine (hCpb _ (hR₀.at_length R (hs₂ R hR)).smooth
      (fun q ↦ ⟨positiveBreakingPreglue C w u R q, hKPR q, rfl⟩) z hz).trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith [hBmR z hz]) hCpb0
  have hAmbB (R : ℝ) (hR : start ≤ R) : ∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap
      (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
        ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) S₀ z‖ ≤ Cas * Cf := by
    intro z hz
    refine (hCas _ _ (hmid R hR) z hz).trans (mul_le_mul_of_nonneg_left ?_ hCas0)
    rw [RotationField.ofEq_matrixMap]
    exact hRFb R hR z hz
  have hframes (R : ℝ) (hR : start ≤ R) :
      ∃ Wf : FramedSectionAt (family.data a₀) δ (fun c ↦ cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀) (fun _ ↦ range j₁)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish)
        y.val output A (positiveBreakingPreglue C w u R),
        Wf.features = compactContinuationPhysicalFeature forward ℓc (cobordismFixedBoundaryFeature
          incl (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
          (movingAmbientFrame (planarGaugePullbackCenter W forward (positiveBreakingPreglue C w u R))
            ((RFf R hR).ofEq (sphereCoordsC_pullback W forward _).symm)).matrix) := by
    have hAt := hR₀.at_length R (hs₂ R hR)
    obtain ⟨-, -, hKPR⟩ := hS R (hs₁ R hR)
    let PR := positiveBreakingPreglue C w u R
    let v := planarGaugePullbackCenter W forward PR
    let RF' : RotationField (sphereCoordsC v) :=
      (RFf R hR).ofEq (sphereCoordsC_pullback W forward PR).symm
    let Fr := movingAmbientFrame v RF'
    have hvKv (q : Square) : v q ∈ Kv := pullback_mem_pullbackImage W forward hKPR q
    refine hA PR hAt.smooth (fun c ↦ hAt.atLower c) (fun c ↦ hAt.atUpper c) Fr
      (movingFeature_mem v RF' (hmid R hR) (fun q ↦ ⟨v q, hvKv q, rfl⟩)) (fun s ↦ ?_) (fun s ↦ ?_)
      (hMapB R hR) (hAmbB R hR) y.val output (fun t ↦ ⟨hAt.atOutput t, hAt.atInput t⟩)
      (R / 2 - 1) (R / 2 + 1) (fun z hz hz' ↦ ?_)
    · refine ⟨v (s, chordStart), ⟨hvKv _, ?_⟩, rfl⟩
      rw [hj₀]
      exact planarGaugePullbackCenter_lower W forward PR s K₀ (hAt.atLower s)
    · refine ⟨v (s, chordFinish), ⟨hvKv _, ?_⟩, rfl⟩
      change planarGaugePullbackCenter W forward PR (s, chordFinish) ∈ range j₁
      rw [planarGaugePullbackCenter_upper]
      exact hAt.atUpper s
    · refine hAt.off_splice z hz ?_
      rw [mem_Icc, not_and_or, not_le, not_le] at hz'
      rcases hz' with h | h
      · rw [lt_abs]; right; linarith
      · rw [lt_abs]; left; linarith
  exact ⟨{ start := start
           coefficients := A
           frames := fun R hR ↦ Classical.choose (hframes R hR)
           preglue_at := hR₀.mono (hs₂ start le_rfl)
           Tw := Ta
           Tu := Tb
           field := RFf
           frameBound := Cf
           field_bound := hRFb
           leftAlign := La
           leftAlign_mem := hLam
           field_left := fun R hR i z hz hzl ↦ by
             have h := hLaf R hR i z hz hzl
             rwa [show z.1 + (R / 2 - R / 2) = z.1 by ring, Prod.mk.eta] at h
           rightAlign := Lb
           rightAlign_mem := hLbm
           field_right := fun R hR i z hz hzr ↦ by
             have h := hLbf R hR i z hz hzr
             rwa [show z.1 + (-(R / 2) - R / 2) = z.1 - R by ring] at h
           mapBound := Cpb * (Bpb + Bm)
           map_bound := hMapB
           ambientBound := Cas * Cf
           ambient_bound := hAmbB
           clock := ℓc
           clock_eq := hℓc
           frameFeature_eq := hfst
           baseReadout := readout₀
           baseReadout_smooth := hro₀
           readout_eq := hreq
           baseReadout_centre := fun f hf ↦ hroc f.2.2 (hKFA f hf)
           features_eq := fun R hR ↦ Classical.choose_spec (hframes R hR)
           Tw_certified := hTaC
           Tu_certified := hTbC }⟩

end Moving

end JainFirst.Unconditional.ContinuationBreakingFrames
