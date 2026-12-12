module

public import JainFirst.Validation.CompactIdentitySameRetainedSection
public import JainFirst.Unconditional.ContinuationIdentityFace.FrameGauge
public import JainFirst.Unconditional.StageRegularity.Stationary.ConstantFrame
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! At a stationary original compact identity zero, freeze the held ambient
frame on one finite vertical line, without replacing the original section.
The resulting whole-strip gauge is legal on the original growing norm and
both trace planes. This unit does not claim equality of first-order symbols
or an inverse; the full-Hamiltonian time-gauge calculation is separate. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationIdentityFace Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityStationaryFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Edge : Type} [Fintype Edge]
local notation "D" => Dart Edge
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData Form}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br c : HilbertParameters}
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}

/-- Pointwise stationarity extends to the two original complete chord
faces, not just to a sample at one time. -/
theorem compactIdentity_stationary_map_eq_input
    (hL : range ⇑j₀ = L₀) (hU : range ⇑j₁ = L₁)
    (hs : ¬ (compactIdentityStrip hL hU u).Nonstationary) :
    ∀ q : Square, u.map q = input.val q.2 := by
  let v := compactIdentityStrip hL hU u
  rintro ⟨r,t⟩
  have he : (fun x : ChordInterval ↦ v.map (x,t)) = fun _ ↦ input.val t := by
    apply stationary_denseRange_stripParameter.equalizer
      (v.map.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    funext x
    have heq := v.stripMap_eq_chord_of_not_nonstationary hs false (x,(t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem _ t.property
    change v.map (stripParameter x, chordParameter (t : ℝ)) =
      input.val (chordParameter (t : ℝ)) at heq
    simpa only [ht, Function.comp_apply, id_eq] using heq
  exact congrFun he r

section ActualFrame

variable (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
  (K : FixedSphereProductReadoutGeometry P.reference)

local notation "F" => K.ambientFrame

/-- Project the proved physical feature first-jet bound to the actual ambient
vertical derivative matrix. This works for the P already retained by #346
and needs no new certificate from either compactified longitudinal end. -/
theorem compactIdentity_heldFrame_firstJetBound :
    ∃ M ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ M := by
  let p : CobordismFixedBoundaryFeatures Fibre Ambient →L[ℝ] (Fibre →L[ℝ] Ambient) :=
    (ContinuousLinearMap.snd ℝ Ambient (Fibre →L[ℝ] Ambient)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Ambient × (Fibre →L[ℝ] Ambient)))
  let χ := stripMap (cobordismFixedBoundaryFeature incl u.map F.matrix)
  have hp : p ∘ χ = stripMap F.matrix := rfl
  have hχ := contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map F u.smooth
  obtain ⟨B,hB,hJet⟩ := K.physicalFeature_firstJetBound
  refine ⟨‖p‖ * B, mul_nonneg (norm_nonneg _) hB, fun z hz ↦ ?_⟩
  have hd := p.hasFDerivAt.comp_hasFDerivWithinAt z
    ((hχ.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  rw [← hp, hd.fderivWithin (stationary_uniqueDiffOn_closedStrip z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (hJet z hz) (norm_nonneg _))

/-- A time-only frame of the identical stationary physical map: evaluate
the already held frame at longitudinal coordinate zero. Its ambient matrix
is an exact restriction, not a normalized or Hamiltonian-free surrogate. -/
def compactIdentity_clockFrozenFrame (hMap : ∀ q : Square, u.map q = input.val q.2) :
    CobordismFixedBoundaryAmbientFrame incl u.map where
  frame q := F.frame (stripParameter 0,q.2)
  matrix := F.matrix.comp ⟨fun q : Square ↦ (stripParameter 0,q.2),
    continuous_const.prodMk continuous_snd⟩
  matrix_eq q v := by
    have he : u.map (stripParameter 0,q.2) = u.map q := (hMap _).trans (hMap q).symm
    exact (F.matrix_eq (stripParameter 0,q.2) v).trans
      (congrArg (fun x : Target ↦ (mfderiv Model 𝓘(ℝ, Ambient) incl x
        (F.frame (stripParameter 0,q.2) v) : Ambient)) he)
  matrix_smooth := by
    have hc : ContDiff ℝ ∞ (fun z : Point ↦ ((0 : ℝ),z.2)) :=
      contDiff_const.prodMk contDiff_snd
    exact F.matrix_smooth.comp hc.contDiffOn (fun _ hz ↦ hz)

theorem compactIdentity_clockFrozenFrame_firstJetBound
    (hMap : ∀ q : Square, u.map q = input.val q.2) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (compactIdentity_clockFrozenFrame P K hMap).matrix)
        Floer.closedStrip z‖ ≤ B := by
  obtain ⟨B,hB,hF⟩ := compactIdentity_heldFrame_firstJetBound P K
  let pr : Point →L[ℝ] Point :=
    (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  let f := stripMap F.matrix
  have hpr (z : Point) (hz : z ∈ Floer.closedStrip) : pr z ∈ Floer.closedStrip := hz
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip := F.matrix_smooth
  refine ⟨B * ‖pr‖, mul_nonneg hB (norm_nonneg _), fun z hz ↦ ?_⟩
  have hd := ((hf.differentiableOn (by simp) _ (hpr z hz)).hasFDerivWithinAt).comp z
    pr.hasFDerivAt.hasFDerivWithinAt hpr
  change ‖fderivWithin ℝ (f ∘ pr) Floer.closedStrip z‖ ≤ _
  rw [hd.fderivWithin (stationary_uniqueDiffOn_closedStrip z hz)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (hF (pr z) (hpr z hz)) (norm_nonneg _))

/-- Both actual trace planes and the original completed growing weight
are retained by the physical clock-frame equivalence. -/
theorem compactIdentity_clockFrozenFrame_completed_source
    (hMap : ∀ q : Square, u.map q = input.val q.2) (hδ : 0 ≤ δ) :
    Nonempty (StripW1p δ P.reference.planes 4 ≃L[ℝ]
      StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
        (compactIdentity_clockFrozenFrame P K hMap).frame u.atLower u.atUpper) 4) := by
  rw [K.planes_eq_original]
  exact ⟨ambientFrames_sourceEquiv F (compactIdentity_clockFrozenFrame P K hMap) j₀ j₁
    u.atLower u.atUpper (compactIdentity_heldFrame_firstJetBound P K)
    (compactIdentity_clockFrozenFrame_firstJetBound P K hMap) δ hδ 4⟩

end ActualFrame

end JainFirst.Unconditional.CompactIdentityFace
