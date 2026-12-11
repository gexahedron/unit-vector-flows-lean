module

public import JainFirst.Pairwise.NativeRetainedCompactReadoutUniform
public import JainFirst.Pairwise.NativeRetainedCompactRawJetPhysicalError
public import JainFirst.Pairwise.NativeRetainedCompactEndpointCoefficient
public import JainFirst.Native.BlockF2FibreFieldBounds

/-!
# A pointwise centre comparison for the same retained packet

One radius and three constants precede every framed preglue, shift,
locally smooth displacement and source point. The displacement is supplied
by the caller, so this result can be applied to the stronger original
recovery map together with its separately retained boundary certificates.
No existential recovery is unpacked and no Q, P, tube or frame is chosen.

The full original Hamiltonian and both reader-residual corrections enter
through the actual native residual bound. The component difference is the
finite first jet of the same P.reference, compared with its literal zero
state. Both Gram directions, their complete source derivatives and their
reader derivatives remain visible.

This is an uncompiled pointwise source candidate. Physical matching on a
neighborhood and the exact endpoint plateau are genuine geometric inputs.
Boundary traces, completed cut maps, directional/smooth-weight density
factors and the current-neck phase-sliced inverse remain separate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Native.Slice.Block (stripFibreJetField norm_stripFibreJetField_le)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance retainedPacketCentrePointwiseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

/-- Replacing the recovered coefficient by its centre costs the full
component difference, with both product-rule frame jets retained. -/
private theorem retained_packetCentre_pointwise_covariance_norm_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Dpre Dstate Dcentre : (E × E × E) →L[ℝ] E)
    (M N : E →L[ℝ] E)
    (JM JN : (E × E × E) →L[ℝ] (E × E × E))
    {L a b : ℝ} (hL : 0 ≤ L) (hb : 0 ≤ b)
    (hM : ‖M‖ ≤ L) (hJN : ‖JN‖ ≤ L)
    (hForward : ‖Dpre - M.comp (Dstate.comp JN)‖ ≤ a)
    (hReverse : ‖Dstate - N.comp (Dpre.comp JM)‖ ≤ a)
    (hCentre : ‖Dstate - Dcentre‖ ≤ b) :
    ‖Dpre - M.comp (Dcentre.comp JN)‖ ≤ a + L * L * b ∧
      ‖Dcentre - N.comp (Dpre.comp JM)‖ ≤ a + b := by
  have hTransport : ‖M.comp ((Dstate - Dcentre).comp JN)‖ ≤ L * L * b := by
    calc
      _ ≤ ‖M‖ * ‖(Dstate - Dcentre).comp JN‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖M‖ * (‖Dstate - Dcentre‖ * ‖JN‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg M)
      _ ≤ L * (b * L) :=
        mul_le_mul hM (mul_le_mul hCentre hJN (norm_nonneg _) hb)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hL
      _ = L * L * b := by ring
  have hForwardEq :
      Dpre - M.comp (Dcentre.comp JN) =
        (Dpre - M.comp (Dstate.comp JN)) + M.comp ((Dstate - Dcentre).comp JN) := by
    ext j
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hReverseEq :
      Dcentre - N.comp (Dpre.comp JM) =
        (Dstate - N.comp (Dpre.comp JM)) - (Dstate - Dcentre) := by
    ext j
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    abel
  constructor
  · rw [hForwardEq]
    exact (norm_add_le _ _).trans (add_le_add hForward hTransport)
  · rw [hReverseEq]
    exact (norm_sub_le _ _).trans (add_le_add hReverse hCentre)

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Fibre" => Dart Edge → R²

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {input output : C(ChordInterval, Dart Edge → UnitSphere)}
  {v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ : ℝ}

local notation "Ambient" => Dart Edge → Vec3
local notation "ι" => sphereProductInclusion (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {A₀ : StripData (sphereProductForm (Dart Edge))}
  {K : ContinuationData (sphereProductForm (Dart Edge))}
  {lower upper : ChordInterval → Set (Dart Edge → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
  {preInput preOutput : C(ChordInterval, Dart Edge → UnitSphere)}

/-- The same packet's literal centre coefficient controls both actual
raw covariance directions. All constants precede W, the shift and the
supplied field; no recovery choice or boundary conclusion is made. -/
theorem exists_retainedCompact_packetCentre_pointwise_error_bound
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ v δ)
    (hData : selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2 =
      ContinuationData.ofStripData A₀)
    (Acoeff : FixedCoefficients incl F) :
    ∃ r > (0 : ℝ), r < P.reference.tube.radius ∧
      ∃ L > (0 : ℝ), ∃ Braw > (0 : ℝ), ∃ Bcentre > (0 : ℝ),
      ∀ (centre : C(Square, Target))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane
          preInput preOutput Acoeff centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ ξ z →
        ‖ξ z‖ ≤ r → ‖fderiv ℝ ξ z‖ ≤ 1 →
        (sphereProductForm (Dart Edge)).IsNondegenerate →
        (fun q ↦ P.reference.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z]
          stripMap (W.tube.map 0) →
        ∀ (S : Set ℝ), K.ExactOnStripData A₀ S → z.1 ∈ S →
        let zero : Point → Fibre := fun _ ↦ 0
        let M := retainedCompactGramChange W.tube P.reference.tube 0 shift zero ξ
        let N := retainedCompactGramChange P.reference.tube W.tube shift 0 ξ zero
        let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
        let Dstate := retainedCompactPairFirstJet A₀ P.reference.tube shift ξ z
        let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube shift zero z
        let residual : Ambient :=
          mfderiv (sphereProductModel (Dart Edge)) 𝓘(ℝ, Ambient)
            incl (stripMap centre z) (continuationNativeResidual K centre z)
        ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          ‖M z‖ + ‖fderiv ℝ M z‖ ≤ L ∧
          ‖N z‖ + ‖fderiv ℝ N z‖ ≤ L ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (W.tube.ambientShift ι 0) z x)) 0‖ ≤ L ∧
          ‖fderiv ℝ (fun x : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
            (vertical (P.reference.tube.ambientShift ι shift) z x)) (ξ z)‖ ≤ L ∧
          ‖Dstate - Dcentre‖ ≤ Bcentre * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) ∧
          ‖Dpre - (M z).comp (Dcentre.comp (stripFibreJetField N z))‖ ≤
            Braw * ‖residual‖ + L * L * (Bcentre * (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) ∧
          ‖Dcentre - (N z).comp (Dpre.comp (stripFibreJetField M z))‖ ≤
            Braw * ‖residual‖ + Bcentre * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := by
  obtain ⟨rUniform, hrUniform, _, L, hL, hUniform⟩ :=
    exists_retainedCompact_readout_uniform_bounds P.reference Acoeff
  obtain ⟨rRaw, hrRaw, hrRawC, Braw, hBraw, hRaw⟩ :=
    exists_retainedCompact_rawJet_physical_error_bound P.reference Acoeff
  obtain ⟨Bcentre, hBcentre, hCentre⟩ :=
    exists_retainedCompact_packetCentre_bound P hData
  let r := min rUniform (min rRaw (P.reference.tube.radius / 2))
  have hr : 0 < r :=
    lt_min hrUniform (lt_min hrRaw (half_pos P.reference.tube.radius_pos))
  have hrU : r ≤ rUniform := min_le_left _ _
  have hrR : r ≤ rRaw := (min_le_right _ _).trans (min_le_left _ _)
  have hrHalf : r ≤ P.reference.tube.radius / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hrC : r < P.reference.tube.radius := hrR.trans_lt hrRawC
  refine ⟨r, hr, hrC, L, hL, Braw, hBraw, Bcentre, hBcentre,
    fun centre W shift ξ z hz hξ hsmall hDξ hω hGerm S hExact hzS ↦ ?_⟩
  let zero : Point → Fibre := fun _ ↦ 0
  let M := retainedCompactGramChange W.tube P.reference.tube 0 shift zero ξ
  let N := retainedCompactGramChange P.reference.tube W.tube shift 0 ξ zero
  let Dpre := retainedCompactPairFirstJet A₀ W.tube 0 zero z
  let Dstate := retainedCompactPairFirstJet A₀ P.reference.tube shift ξ z
  let Dcentre := retainedCompactPairFirstJet A₀ P.reference.tube shift zero z
  let residual : Ambient :=
    mfderiv (sphereProductModel (Dart Edge)) 𝓘(ℝ, Ambient)
      incl (stripMap centre z) (continuationNativeResidual K centre z)
  obtain ⟨hM, hN, hMsize, hNsize, hReaderPre, hReaderComp⟩ :=
    hUniform centre W shift ξ z hz hξ (hsmall.trans hrU) hDξ
  obtain ⟨hRawForward, hRawReverse⟩ :=
    hRaw centre W shift ξ z hz hξ (hsmall.trans hrR) hDξ
      A₀ hω hGerm S hExact hzS
  have hCentreNorm :
      ‖Dstate - Dcentre‖ ≤ Bcentre * (‖ξ z‖ + ‖fderiv ℝ ξ z‖) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro j
    exact hCentre shift ξ z hz (hsmall.trans hrHalf) j
  have hMnorm : ‖M z‖ ≤ L :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hMsize
  have hJN : ‖stripFibreJetField N z‖ ≤ L :=
    (norm_stripFibreJetField_le N z).trans hNsize
  have hErrors := retained_packetCentre_pointwise_covariance_norm_le
    Dpre Dstate Dcentre (M z) (N z) (stripFibreJetField M z) (stripFibreJetField N z)
    hL.le (by positivity : 0 ≤ Bcentre * (‖ξ z‖ + ‖fderiv ℝ ξ z‖))
    hMnorm hJN hRawForward hRawReverse hCentreNorm
  exact ⟨hM, hN, hMsize, hNsize, hReaderPre, hReaderComp,
    hCentreNorm, hErrors.1, hErrors.2⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
