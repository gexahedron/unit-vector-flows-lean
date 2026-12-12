module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeAmbientPairJet
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceCoefficients
public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryOffCentreReadout
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PlateauCoefficients
public import JainFirst.GraphNativeStripConcentration
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Literal preglue and ordinary coefficients through the same ambient calculus

UNCOMPILED RESEARCH SOURCE. The original Hamiltonian equality is explicit.
Both identities hold throughout the original fibre balls. The preglue
identity uses the original continuation datum where it is exactly the
ordinary pair datum. No native equation for the preglue is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

variable {P : StripData (sphereProductForm (Dart E))} {δ : ℝ}

omit [DecidableEq E] in
/-- The actual round ambient structure and the original height field are
smooth at every physical sphere-product point. -/
theorem ordinaryAmbientData_contDiffAt (t : ℝ) (y : Pt) :
    ContDiffAt ℝ ∞ (roundSpatialAmbientStructure D P.complexStructure) (t, ι y) ∧
      ContDiffAt ℝ ∞ (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (t, ι y) := by
  constructor
  · exact (contDiffOn_roundSpatialAmbientStructure D P.complexStructure).contDiffAt
      ((isOpen_univ.prod (sphereProductAmbientOpen D).isOpen).mem_nhds
        ⟨mem_univ _, sphereProductInclusion_mem_ambientOpen D y⟩)
  · exact ((spatialAmbientHeightField D axes).contDiff.comp contDiff_snd).contDiffAt

omit [DecidableEq E] in
/-- The common-metric ambient reader gives the original pair residual
on the entire original tube ball, including nonzero residuals. -/
theorem heightTubeResidual_eq_pair
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := Pt) δ planes)
    (shift : ℝ) {z : Point} (hz : z ∈ openStrip) (x xs xt : Fibre)
    (hx : x ∈ ball (0 : Fibre) S.radius) :
    tubeResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (S.ambientShift ι shift) z (x, xs, xt) =
      xs + S.pairPrincipalInFrame P (z + (shift, 0)) x xt +
        S.pairZerothResidualInFrame P (z + (shift, 0)) x := by
  apply S.tubeResidualH_ambientShift_eq_pair ι (sphereProductInclusion_contMDiff D)
    (fun y ↦ (sphereProductInclusion_isImmersion D).mfderiv_injective (by simp) y)
    P _ _ (roundSpatialAmbientStructure_apply_inclusion D P.complexStructure) _ shift hz x xs xt hx
  intro t y
  simpa only [mixedStageCompatibleCore_chordVectorField axes hH] using
    spatialAmbientHeightField_eq D axes y

section Ordinary

variable {stage : Finset E} {i o : mixedStageChord G P stage}
  (u : Strip P i o) (C : CompletedPhysicalSection G φ axes u δ)

/-- The full raw-jet derivative of the translated original physical tube
is exactly the original retained four-term ordinary coefficient. The
translation changes only the source point; the weight and tube are fixed. -/
theorem ordinaryAmbientFirstJet_eq_finite
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (shift : ℝ) {z : Point} (hz : z ∈ openStrip)
    (x xs xt : Fibre) (hx : x ∈ ball (0 : Fibre) C.tube.radius)
    (j : Fibre × Fibre × Fibre) :
    fderiv ℝ (tubeResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (C.tube.ambientShift ι shift) z) (x, xs, xt) j =
      ordinaryFiniteFirstJet G φ axes u C (z + (shift, 0)) x xt j := by
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ axes (core u) P.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ axes (core u) P.complexStructure
  let w := z + (shift, 0)
  have hw : w ∈ openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hmem : (C.background w, x) ∈ C.domain ×ˢ ball (0 : Fibre) C.tube.radius :=
    ⟨C.background_mem (subset_closure (mem_range_self w)), hx⟩
  have hOpen : IsOpen (C.domain ×ˢ ball (0 : Fibre) C.tube.radius) :=
    C.domain_open.prod isOpen_ball
  have hg : DifferentiableAt ℝ g (C.background w, x) :=
    (C.principal_smooth.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hfFull : DifferentiableAt ℝ f (C.background w, x) :=
    (C.residual_smooth.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fun y : Fibre ↦ f (C.background w, y)) x :=
    hfFull.comp x ((differentiableAt_const (C.background w)).prodMk differentiableAt_id)
  have hBall : ∀ᶠ p : Fibre × Fibre × Fibre in 𝓝 (x, xs, xt),
      p.1 ∈ ball (0 : Fibre) C.tube.radius :=
    (continuous_fst.tendsto (x, xs, xt)).eventually (isOpen_ball.mem_nhds hx)
  have hEq :
      tubeResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (C.tube.ambientShift ι shift) z =ᶠ[𝓝 (x, xs, xt)]
      coefficientJetResidual g f (C.background w) := by
    filter_upwards [hBall] with p hp
    rw [heightTubeResidual_eq_pair axes hH C.tube shift hz p.1 p.2.1 p.2.2 hp]
    obtain ⟨hG, hF⟩ := completedSection_coefficients_eq_pair C hH w hw p.1 hp
    change p.2.1 + C.tube.pairPrincipalInFrame P w p.1 p.2.2 +
      C.tube.pairZerothResidualInFrame P w p.1 =
        p.2.1 + g (C.background w, p.1) p.2.2 + f (C.background w, p.1)
    rw [← hG, ← hF]
  rw [hEq.fderiv_eq]
  exact fderiv_coefficientJetResidual g f (C.background w) x xs xt hg hf j

end Ordinary

section Preglue

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance ambientPairJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {K : ContinuationData (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}
  (A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion (Dart E)) F)
  {centre : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

omit [DecidableEq E] in
/-- At a literal continuation plateau, the actual preglue finite symbol
is the derivative of its actual physical tube residual. The equation of
the preglue is never assumed, including at the noncentral fibre states. -/
theorem preglueAmbientFirstJet_eq_finite
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {S : Set ℝ} (hExact : K.ExactOnStripData P S)
    {z : Point} (hz : z ∈ openStrip) (hzS : z.1 ∈ S)
    (x xs xt : Fibre) (hx : x ∈ ball (0 : Fibre) A.radius)
    (j : Fibre × Fibre × Fibre) :
    fderiv ℝ (tubeResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (W.tube.ambientShift ι 0) z) (x, xs, xt) j =
      spatialCoefficientFirstJet A.principal A.zeroth (W.background z) x xt j := by
  have hmem : (W.background z, x) ∈ A.domain ×ˢ ball (0 : Fibre) A.radius :=
    ⟨A.backgroundSet_subset (W.background_mem z), hx⟩
  have hOpen : IsOpen (A.domain ×ˢ ball (0 : Fibre) A.radius) :=
    A.domain_open.prod isOpen_ball
  have hg : DifferentiableAt ℝ A.principal (W.background z, x) :=
    (A.principal_smooth.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hfFull : DifferentiableAt ℝ A.zeroth (W.background z, x) :=
    (A.zeroth_smooth.contDiffAt (hOpen.mem_nhds hmem)).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ (fun y : Fibre ↦ A.zeroth (W.background z, y)) x :=
    hfFull.comp x ((differentiableAt_const (W.background z)).prodMk differentiableAt_id)
  have hBall : ∀ᶠ p : Fibre × Fibre × Fibre in 𝓝 (x, xs, xt),
      p.1 ∈ ball (0 : Fibre) A.radius :=
    (continuous_fst.tendsto (x, xs, xt)).eventually (isOpen_ball.mem_nhds hx)
  obtain ⟨hG, hF⟩ := continuation_coefficients_eq_pair_of_exact W.tube hExact hzS
  have hEq :
      tubeResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (W.tube.ambientShift ι 0) z =ᶠ[𝓝 (x, xs, xt)]
      coefficientJetResidual A.principal A.zeroth (W.background z) := by
    filter_upwards [hBall] with p hp
    have hpTube : p.1 ∈ ball (0 : Fibre) W.tube.radius := by
      simpa only [W.tube_radius] using hp
    rw [heightTubeResidual_eq_pair axes hH W.tube 0 hz p.1 p.2.1 p.2.2 hpTube]
    have hShift : z + ((0, 0) : Point) = z := by
      apply Prod.ext
      · change z.1 + 0 = z.1
        exact add_zero _
      · change z.2 + 0 = z.2
        exact add_zero _
    rw [hShift]
    change p.2.1 + W.tube.pairPrincipalInFrame P z p.1 p.2.2 +
      W.tube.pairZerothResidualInFrame P z p.1 =
        p.2.1 + A.principal (W.background z, p.1) p.2.2 + A.zeroth (W.background z, p.1)
    rw [W.principal_native z hz p.1 hp, W.zeroth_native z hz p.1 hp, hG, hF]
  rw [hEq.fderiv_eq]
  exact fderiv_coefficientJetResidual A.principal A.zeroth (W.background z) x xs xt hg hf j

end Preglue

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
