module

public import JainFirst.Validation.CompositionBoundedHamiltonian
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import JainFirst.Unconditional.ContinuationPreglueResidual.Frame
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.StripDomain
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

/-!
# Relative-channel vertical defect in one held moving tube

The long tube is never reconstructed. At a fixed physical source point,
the two zeroth maps are evaluated in exactly this tube. Only the relative
parameter channel is dropped, neither bounded longitudinal clock nor time.
Smoothness and compactness are used BEFORE choosing a neck or a section.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Validation.MovingCompositionExterior

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeRelativeContinuationMoving.Readout
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Validation.CompositionBoundedHamiltonian
open JainFirst.Pairwise.NativeRelativeContinuation (tendsto_relativeScale_zero)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 250000

local instance heldClockLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Clock" => ((ℝ × ℝ) × (ℝ × ℝ))
local notation "Λ" => HilbertParameters

/-- The same clipped left, clipped right and time, with just the relative amplitude zero. -/
@[expose] def dropRelativeChannel (p : Clock) : Clock := (p.1, (0, p.2.2))

private theorem uniform_clock_column
    {F V : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set ((Clock × F) × V)} {K : Set F} (hU : IsOpen U) (hK : IsCompact K)
    (G : (Clock × F) × V → V) (hG : ContDiffOn ℝ ∞ G U)
    (hm : ∀ p : Clock, ∀ f ∈ K, ((p, f), (0 : V)) ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ z ∈ JainFirst.Floer.closedStrip, ∀ f ∈ K,
      let p := compositionHChannels T z
      ‖fiberDerivative G ((dropRelativeChannel p, f), 0) -
        fiberDerivative G ((p, f), 0)‖ < ε := by
  obtain ⟨C, hC, hc⟩ := exists_compact_compositionHChannels
  let C' := C ∪ dropRelativeChannel '' C
  have hdrop : Continuous dropRelativeChannel :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd.snd)
  have hC' : IsCompact C' := hC.union (hC.image hdrop)
  have hd : ContDiffOn ℝ 0 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hc' : ContDiffOn ℝ 0 (fiberDerivative G) U :=
    hd.clm_comp contDiffOn_const
  let A (q : Clock × F) := fiberDerivative G (q, 0)
  have ha : ContinuousOn A (C' ×ˢ K) := hc'.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn (fun q hq ↦ hm q.1 q.2 hq.2)
  have hu := (hC'.prod hK).uniformContinuousOn_of_continuous ha
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Metric.tendsto_nhds.1 tendsto_relativeScale_zero r hr] with T hT hsmall
  intro z hz f hf
  let p := compositionHChannels T z
  have hp : p ∈ C := hc T hT z hz
  have hdist : dist (dropRelativeChannel p, f) (p, f) < r := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    change dist (p.1, ((0 : ℝ), p.2.2)) (p.1, (p.2.1, p.2.2)) < r
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq,
      dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hsmall
  have h := hclose (dropRelativeChannel p, f) ⟨Or.inr ⟨p, hp, rfl⟩, hf⟩
    (p, f) ⟨Or.inl hp, hf⟩ hdist
  rwa [dist_eq_norm] at h

section Physical

variable {Index : Type} [Fintype Index]
local notation "R2" => (EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (Index → Vec3))
local notation "Fibre" => ((ℂ × (R2 × R2)) × (Index → R2))
local notation "Target" => (CobordismFixedBoundaryAmbient (Index → UnitSphere))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel Index))
local notation "incl" => (cobordismFixedBoundary_fullAmbientInclusion Index)

private def actualSphereCarrier (ι : Type) :
    Set ((ℂ × (Vec3 × Vec3)) × (ι → Vec3)) :=
  {y | y.1.2.1 ∈ Metric.sphere 0 1 ∧ y.1.2.2 ∈ Metric.sphere 0 1 ∧ ∀ d, y.2 d ∈ Metric.sphere 0 1}

omit [Fintype Index] in
private theorem isClosed_actualSphereCarrier :
    IsClosed (actualSphereCarrier Index) := by
  have hlast : IsClosed {y : Ambient | ∀ d, y.2 d ∈ Metric.sphere 0 1} := by
    have he : {y : Ambient | ∀ d, y.2 d ∈ Metric.sphere 0 1} =
        ⋂ d, {y : Ambient | y.2 d ∈ Metric.sphere 0 1} := by ext y; simp
    rw [he]
    exact isClosed_iInter fun d ↦
      isClosed_sphere.preimage ((continuous_apply d).comp continuous_snd)
  exact (isClosed_sphere.preimage continuous_fst.snd.fst).inter
    ((isClosed_sphere.preimage continuous_fst.snd.snd).inter hlast)

private theorem actualSphereCarrier_incl (x : Target) :
    incl x ∈ actualSphereCarrier Index := by
  have h : (x.1.2.1 : Vec3) ∈ Metric.sphere 0 1 ∧ (x.1.2.2 : Vec3) ∈ Metric.sphere 0 1 ∧
      ∀ d, (x.2 d : Vec3) ∈ Metric.sphere 0 1 :=
    ⟨x.1.2.1.property, x.1.2.2.property, fun d ↦ (x.2 d).property⟩
  simpa only [actualSphereCarrier, Set.mem_ofPred_eq,
    cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_prodAmbient_apply,
    cobordismFixedBoundary_sphereInclusion, cobordismFixedBoundary_sphereProductInclusion,
    SmoothEmbedding.coe_ofIsSmoothEmbedding, sphereProductInclusion] using h

omit [Fintype Index] in
private theorem actualSphereCarrier_open {y : Ambient} (hy : y ∈ actualSphereCarrier Index) :
    y ∈ ambientSphereOpen (D := Index) := by
  have nz (v : Vec3) (hv : v ∈ Metric.sphere 0 1) : v ≠ 0 := by
    intro he
    rw [he, mem_sphere, dist_self] at hv
    exact zero_ne_one hv
  exact ⟨nz _ hy.1, nz _ hy.2.1, fun d ↦ nz _ (hy.2.2 d)⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def responseDomain (Q : F × Fibre → Ambient) : Set ((Clock × F) × Fibre) :=
  {p | Injective (vertical Q (p.1.2, p.2)) ∧ Q (p.1.2, p.2) ∈ ambientSphereOpen (D := Index)}

private theorem responseDomain_isOpen (Q : F × Fibre → Ambient) (hQ : ContDiff ℝ ∞ Q) :
    IsOpen (responseDomain Q) := by
  let v (p : (Clock × F) × Fibre) := (p.1.2, p.2)
  have hv : Continuous v := continuous_fst.snd.prodMk continuous_snd
  exact ((isOpen_cobordismFixedBoundary_injectiveOperator (E := Fibre) (W := Ambient)).preimage
    ((contDiff_vertical Q hQ).continuous.comp hv)).inter
      (isOpen_ambientSphereOpen.preimage (hQ.continuous.comp hv))

variable {form : SmoothTwoForm (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
    (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index))
      (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ) (c : Λ × Λ)

/-- Positive J X_H, put into the displacement frame before taking the
vertical derivative. The native zeroth coefficient subtracts this term. -/
@[expose] def heldFramedForce (Q : F × Fibre → Ambient) (p : (Clock × F) × Fibre) : Fibre :=
  let v := (p.1.2, p.2)
  let J := spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
    (p.1.1.2.2, Q v)
  let X := boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c (p.1.1, Q v)
  cobordismFixedBoundary_smoothLeftInverse (vertical Q v) (J X)

set_option maxHeartbeats 3500000 in
private theorem heldFramedForce_smooth (hω : form.IsNondegenerate)
    (Q : F × Fibre → Ambient) (hQ : ContDiff ℝ ∞ Q) :
    ContDiffOn ℝ ∞ (heldFramedForce Kplus Kminus bplus bminus c Q) (responseDomain Q) := by
  let U := responseDomain Q
  let v (p : (Clock × F) × Fibre) := (p.1.2, p.2)
  have hv : ContDiff ℝ ∞ v := contDiff_fst.snd.prodMk contDiff_snd
  have hV := (contDiff_vertical Q hQ).comp hv
  have hL : ContDiffOn ℝ ∞
      (fun p ↦ cobordismFixedBoundary_smoothLeftInverse (vertical Q (v p))) U :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV.contDiffOn (fun _ hp ↦ hp.1)
  have hJ₀ := contDiffOn_spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
    isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
  have hJ : ContDiffOn ℝ ∞ (fun p : (Clock × F) × Fibre ↦
      spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
        (p.1.1.2.2, Q (v p))) U :=
    hJ₀.comp (contDiff_fst.fst.snd.snd.prodMk (hQ.comp hv)).contDiffOn
      (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  have hX₀ := contDiffOn_boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c hω
  have hX : ContDiffOn ℝ ∞ (fun p : (Clock × F) × Fibre ↦
      boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c (p.1.1, Q (v p))) U :=
    hX₀.comp (contDiff_fst.fst.prodMk (hQ.comp hv)).contDiffOn
      (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  exact hL.clm_apply (hJ.clm_apply hX)

private theorem clock_at_baseline {T : ℝ} (hT : 1 ≤ T) (z : Point) :
    boundedHamiltonian Kplus Kminus bplus bminus c
      (dropRelativeChannel (compositionHChannels T z)) =
      fun y ↦ (data Kplus Kminus bplus bminus T).hamiltonian (z, y) := by
  funext y
  have h := boundedHamiltonian_eq_translatedData Kplus Kminus bplus bminus 0 hT z y
  rw [translatedData_parameter_zero] at h
  refine Eq.trans ?_ h
  simp only [boundedHamiltonian, dropRelativeChannel, zero_smul,
    Prod.fst_zero, Prod.snd_zero, smul_zero]

variable (AC : FixedCoefficients (cobordismFixedBoundary_fullAmbientInclusion Index) F)

private def heldCentres : Set F :=
  AC.featureSet ∩ (fun f ↦ AC.readout (f, 0)) ⁻¹' actualSphereCarrier Index

private theorem heldCentres_compact : IsCompact (heldCentres AC) :=
  AC.featureSet_compact.inter_right (isClosed_actualSphereCarrier.preimage
    (AC.readout_smooth.continuous.comp (continuous_id.prodMk continuous_const)))

private theorem heldCentres_mem (p : Clock) (f : F) (hf : f ∈ heldCentres AC) :
    ((p, f), 0) ∈ responseDomain AC.readout :=
  ⟨AC.readout_injective f hf.1, actualSphereCarrier_open hf.2⟩

section Row

variable [ProperSpace (F × (Point →L[ℝ] F))]
  {δ T : ℝ} {lo hi : ChordInterval → Set (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {lB uB : ChordInterval → BraneData (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ)
     (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel Index))
     (CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  {Y : C(Square, CobordismFixedBoundaryAmbient (Index → UnitSphere))}
  (S : FramedSectionAt (translatedData Kplus Kminus bplus bminus T c) δ
    lo hi lB uB input output AC Y)

private theorem heldCentres_of_realized {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip) :
    stripMap S.features z ∈ heldCentres AC := by
  refine ⟨S.features_mem (stripParameter z.1, chordParameter z.2), ?_⟩
  change AC.readout (stripMap S.features z, 0) ∈ actualSphereCarrier Index
  rw [S.readout_tube z hz 0 (mem_ball_self AC.radius_pos)]
  exact actualSphereCarrier_incl _

set_option maxHeartbeats 4300000 in
private theorem force_on_held_displacement {z : Point} (hz : z ∈ JainFirst.Floer.closedStrip)
    {x : Fibre} (hx : x ∈ ball (0 : Fibre) S.tube.radius) (p : Clock) :
    let y := S.tube.tube (z, x)
    heldFramedForce Kplus Kminus bplus bminus c AC.readout ((p, stripMap S.features z), x) =
      S.tube.tube_frame z x hx
        (A.complexStructure.tangentEndomorphism (p.2.2, y)
          (form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c p) y)) := by
  let y := S.tube.tube (z, x)
  let e := S.tube.tube_frame z x hx
  let di := mfderiv Model 𝓘(ℝ, Ambient) incl y
  let V := vertical AC.readout (stripMap S.features z, x)
  have hread (q : Point) (hq : q ∈ JainFirst.Floer.closedStrip)
      (v : Fibre) (hv : v ∈ ball (0 : Fibre) S.tube.radius) :
      AC.readout (stripMap S.features q, v) = incl (S.tube.tube (q, v)) := by
    rw [S.tube_radius] at hv
    exact S.readout_tube q hq v hv
  have hxA : x ∈ ball (0 : Fibre) AC.radius := by rwa [← S.tube_radius]
  have hVi : Injective V := AC.readout_injective_ball (stripMap S.features z)
    (S.features_mem (stripParameter z.1, chordParameter z.2)) x hxA
  have hInv (u : TangentSpace Model y) :
      cobordismFixedBoundary_smoothLeftInverse V (di u) = e u := by
    have hV : V (e u) = di u :=
      readout_vertical_tube_frame S.tube incl (stripMap S.features)
        AC.readout AC.readout_smooth hread hz hx u
    rw [← hV]
    exact cobordismFixedBoundary_smoothLeftInverse_left V hVi _
  let X := form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c p) y
  have hX : boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c (p, incl y) = di X := by
    change mfderiv Model 𝓘(ℝ, Ambient) incl (fullAmbientNormalize (incl y))
      (form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c p)
        (fullAmbientNormalize (incl y))) = _
    rw [fullAmbientNormalize_inclusion]
  have hJ : spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
      (p.2.2, incl y) (di X) = di (A.complexStructure.tangentEndomorphism (p.2.2, y) X) :=
    spatialAmbientStructure_apply_inclusion incl fullAmbientNormalize A.complexStructure
      isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
      (fun w _ ↦ inclusion_mem_ambientSphereOpen w) fullAmbientNormalize_inclusion p.2.2 y X
  change cobordismFixedBoundary_smoothLeftInverse V
    (spatialAmbientStructure incl fullAmbientNormalize A.complexStructure
      (p.2.2, AC.readout (stripMap S.features z, x))
      (boundedAmbientHamiltonianVector Kplus Kminus bplus bminus c
        (p, AC.readout (stripMap S.features z, x)))) =
          e (A.complexStructure.tangentEndomorphism (p.2.2, y) X)
  have hRead : AC.readout (stripMap S.features z, x) = incl y := hread z hz x hx
  rw [hRead, hX, hJ, hInv]

set_option maxHeartbeats 5500000 in
private theorem baseline_at_displacement (hT : 1 ≤ T)
    {z : Point} (hz : z ∈ JainFirst.Floer.openStrip)
    {x : Fibre} (hx : x ∈ ball (0 : Fibre) AC.radius) :
    let G := heldFramedForce Kplus Kminus bplus bminus c AC.readout
    let p := compositionHChannels T z
    let f := stripMap S.features z
    S.tube.continuationZerothResidualInFrame (data Kplus Kminus bplus bminus T) z x =
      AC.zeroth (S.background z, x) +
        (G ((p, f), x) - G ((dropRelativeChannel p, f), x)) := by
  classical
  let D := translatedData Kplus Kminus bplus bminus T c
  let D₀ := data Kplus Kminus bplus bminus T
  let p := compositionHChannels T z
  let f := stripMap S.features z
  let G := heldFramedForce Kplus Kminus bplus bminus c AC.readout
  have hxS : x ∈ ball (0 : Fibre) S.tube.radius := by rwa [S.tube_radius]
  let y := S.tube.tube (z, x)
  let e := S.tube.tube_frame z x hxS
  let ds : TangentSpace Model y :=
    mfderiv 𝓘(ℝ, Point) Model (fun q ↦ S.tube.tube (q, x)) z (1, 0)
  let dt : TangentSpace Model y :=
    mfderiv 𝓘(ℝ, Point) Model (fun q ↦ S.tube.tube (q, x)) z (0, 1)
  let J := A.complexStructure.tangentEndomorphism (z.2, y)
  let X := form.hamiltonianVectorField (fun a ↦ D.hamiltonian (z, a)) y
  let X₀ := form.hamiltonianVectorField (fun a ↦ D₀.hamiltonian (z, a)) y
  have hJ : D.complexStructure.tangentEndomorphism (z, y) = J :=
    data_structure Kplus Kminus (shiftedParameter bplus T c.1)
      (shiftedParameter bminus T c.2) T z.1 z.2 y
  have hJ₀ : D₀.complexStructure.tangentEndomorphism (z, y) = J :=
    data_structure Kplus Kminus bplus bminus T z.1 z.2 y
  have hForce := force_on_held_displacement Kplus Kminus bplus bminus c AC S
    (Ioo_subset_Icc_self hz) hxS
  have hG : G ((p, f), x) = e (J X) := by
    have hH : boundedHamiltonian Kplus Kminus bplus bminus c p =
        fun a ↦ D.hamiltonian (z, a) :=
      funext (boundedHamiltonian_eq_translatedData Kplus Kminus bplus bminus c hT z)
    have h : G ((p, f), x) = e (J
        (form.hamiltonianVectorField (boundedHamiltonian Kplus Kminus bplus bminus c p) y)) :=
      hForce p
    rw [hH] at h
    exact h
  have hG₀ : G ((dropRelativeChannel p, f), x) = e (J X₀) := by
    have hH : boundedHamiltonian Kplus Kminus bplus bminus c (dropRelativeChannel p) =
        fun a ↦ D₀.hamiltonian (z, a) :=
      clock_at_baseline Kplus Kminus bplus bminus c hT z
    have h : G ((dropRelativeChannel p, f), x) = e (J
        (form.hamiltonianVectorField
          (boundedHamiltonian Kplus Kminus bplus bminus c (dropRelativeChannel p)) y)) :=
      hForce (dropRelativeChannel p)
    rw [hH] at h
    exact h
  change S.tube.continuationZerothResidualInFrame D₀ z x =
    AC.zeroth (S.background z, x) + (G ((p, f), x) - G ((dropRelativeChannel p, f), x))
  rw [S.zeroth_native z hz x hx, hG, hG₀]
  change S.tube.continuationZerothResidualInFrame D₀ z x =
    S.tube.continuationZerothResidualInFrame D z x + (e (J X) - e (J X₀))
  have ha : S.tube.continuationZerothResidualInFrame D z x = e (ds + J (dt - X)) := by
    rw [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hxS]
    exact congrArg (fun L : TangentSpace Model y →L[ℝ] TangentSpace Model y ↦
      e (ds + L (dt - X))) hJ
  have hb : S.tube.continuationZerothResidualInFrame D₀ z x = e (ds + J (dt - X₀)) := by
    rw [SpatialStripTube.continuationZerothResidualInFrame, dite_eq_left hxS]
    exact congrArg (fun L : TangentSpace Model y →L[ℝ] TangentSpace Model y ↦
      e (ds + L (dt - X₀))) hJ₀
  rw [ha, hb]
  simp only [map_add, map_sub]
  abel

set_option maxHeartbeats 5800000 in
/-- The actual derivative difference in the *same* tube is the difference
of the two first derivatives of a single smooth framed Hamiltonian term.
The sign is baseline J X minus actual J X. The derivative differentiates
the inverse frame too; no centre Hamiltonian direction is discarded. -/
theorem held_relative_vertical_identity (hω : form.IsNondegenerate)
    (hT : 1 ≤ T) {z : Point} (hz : z ∈ JainFirst.Floer.openStrip) :
    let G := heldFramedForce Kplus Kminus bplus bminus c AC.readout
    let p := compositionHChannels T z
    let f := stripMap S.features z
    fderiv ℝ (S.tube.continuationZerothResidualInFrame
        (translatedData Kplus Kminus bplus bminus T c) z) 0 -
      fderiv ℝ (S.tube.continuationZerothResidualInFrame
        (data Kplus Kminus bplus bminus T) z) 0 =
      fiberDerivative G ((dropRelativeChannel p, f), 0) - fiberDerivative G ((p, f), 0) := by
  let D := translatedData Kplus Kminus bplus bminus T c
  let D₀ := data Kplus Kminus bplus bminus T
  let G := heldFramedForce Kplus Kminus bplus bminus c AC.readout
  let p := compositionHChannels T z
  let f := stripMap S.features z
  let b := S.background z
  have hf : f ∈ heldCentres AC :=
    heldCentres_of_realized Kplus Kminus bplus bminus c AC S (Ioo_subset_Icc_self hz)
  have hG : ContDiffOn ℝ ∞ G (responseDomain AC.readout) :=
    heldFramedForce_smooth Kplus Kminus bplus bminus c hω AC.readout AC.readout_smooth
  have hGd (q : Clock) : HasFDerivAt (fun v : Fibre ↦ G ((q, f), v))
      (fiberDerivative G ((q, f), 0)) 0 := by
    have hm := heldCentres_mem AC q f hf
    exact hasFDerivAt_fiberDerivative G (p := ((q, f), 0))
      (((hG _ hm).contDiffAt ((responseDomain_isOpen _ AC.readout_smooth).mem_nhds hm)).differentiableAt
        (by simp))
  have hb : (b, (0 : Fibre)) ∈ AC.domain ×ˢ ball (0 : Fibre) AC.radius :=
    ⟨AC.backgroundSet_subset (S.background_mem z), mem_ball_self AC.radius_pos⟩
  have hZ := hasFDerivAt_fiberDerivative AC.zeroth (p := (b, (0 : Fibre)))
    (((AC.zeroth_smooth _ hb).contDiffAt
      ((AC.domain_open.prod isOpen_ball).mem_nhds hb)).differentiableAt (by simp))
  have hn : ball (0 : Fibre) AC.radius ∈ 𝓝 (0 : Fibre) :=
    isOpen_ball.mem_nhds (mem_ball_self AC.radius_pos)
  have hR : S.tube.continuationZerothResidualInFrame D z =ᶠ[𝓝 0]
      (fun v : Fibre ↦ AC.zeroth (b, v)) := by
    filter_upwards [hn] with v hv
    exact (S.zeroth_native z hz v hv).symm
  have hR₀ : S.tube.continuationZerothResidualInFrame D₀ z =ᶠ[𝓝 0]
      (fun v : Fibre ↦ AC.zeroth (b, v) +
        (G ((p, f), v) - G ((dropRelativeChannel p, f), v))) := by
    filter_upwards [hn] with v hv
    exact baseline_at_displacement Kplus Kminus bplus bminus c AC S hT hz hv
  have hd := (hZ.congr_of_eventuallyEq hR).fderiv
  have hd₀ := ((hZ.add ((hGd p).sub (hGd (dropRelativeChannel p)))).congr_of_eventuallyEq hR₀).fderiv
  change fderiv ℝ (S.tube.continuationZerothResidualInFrame D z) 0 -
    fderiv ℝ (S.tube.continuationZerothResidualInFrame D₀ z) 0 =
      fiberDerivative G ((dropRelativeChannel p, f), 0) - fiberDerivative G ((p, f), 0)
  rw [hd, hd₀]
  abel

end Row

set_option maxHeartbeats 3500000 in
/-- Uniform in the entire physical strip, the neck, the two boundary
families, centre and section, once the original fixed readout and member
parameters are fixed. The very same S.tube occurs on both sides. -/
theorem held_relative_vertical_eventually_small
    [ProperSpace (F × (Point →L[ℝ] F))]
    (hω : form.IsNondegenerate) (δ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop,
      ∀ {lo hi : ChordInterval → Set Target} {lB uB : ChordInterval → BraneData Model Target}
        {input output : C(ChordInterval, Target)} {Y : C(Square, Target)}
        (S : FramedSectionAt (translatedData Kplus Kminus bplus bminus T c) δ
          lo hi lB uB input output AC Y), ∀ z ∈ JainFirst.Floer.openStrip,
        ‖fderiv ℝ (S.tube.continuationZerothResidualInFrame
            (translatedData Kplus Kminus bplus bminus T c) z) 0 -
          fderiv ℝ (S.tube.continuationZerothResidualInFrame
            (data Kplus Kminus bplus bminus T) z) 0‖ < ε := by
  let G := heldFramedForce Kplus Kminus bplus bminus c AC.readout
  have hG : ContDiffOn ℝ ∞ G (responseDomain AC.readout) :=
    heldFramedForce_smooth Kplus Kminus bplus bminus c hω AC.readout AC.readout_smooth
  have h := uniform_clock_column (responseDomain_isOpen _ AC.readout_smooth)
    (heldCentres_compact AC) G hG (heldCentres_mem AC) hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with T hT hcol
  intro lo hi lB uB input output Y S z hz
  have heq := held_relative_vertical_identity Kplus Kminus bplus bminus c AC S hω hT hz
  dsimp only at heq
  rw [heq]
  exact hcol z (Ioo_subset_Icc_self hz) _
    (heldCentres_of_realized Kplus Kminus bplus bminus c AC S (Ioo_subset_Icc_self hz))

/--
info: 'JainFirst.Validation.MovingCompositionExterior.held_relative_vertical_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms held_relative_vertical_identity

/--
info: 'JainFirst.Validation.MovingCompositionExterior.held_relative_vertical_eventually_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms held_relative_vertical_eventually_small

end Physical

end JainFirst.Validation.MovingCompositionExterior
