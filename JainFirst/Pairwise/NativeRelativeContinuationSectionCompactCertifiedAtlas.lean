module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedFredholm
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout
import all JainFirst.NativeInterface.V2.Strips

/-!
# A native local atlas on the original certified compact packet

The original certified-reference producer chooses C once and forms P from
that same C. Its Fredholm result is used for that literal P.linearization.
Both native directions are then derived directly from P and its retained
geometry; no older existential presented chart is substituted.

The only candidate-wide input is the original full-end-jet supplier for
the actual compact family. The four ordinary/cylindrical physical/final
presentations already supply it at their original weight. The joint
neighborhood is chosen before a candidate and its individual decay rate.

The conclusion retains the exact certified C/P equality, Fredholm
properties, recovery and coverage, and an actual parameter-preserving
homeomorphism with the same full physical map. No closed-range,
finite-kernel, chart-equality, coverage or atlas conclusion is assumed.

This is uncompiled research outside the frozen twenty-four-owner scope.
It proves no surjectivity, index, or global uniform energy bound and does
not close the original paper action.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection NativeSelectedContinuationFredholm
  NativeRelativeContinuationMoving
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 15000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private local instance compactCertifiedAtlasStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → EuclideanSpace ℝ (Fin 2))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {δ gapPlus gapMinus : ℝ}

/-- Construct one certified compact packet, both native directions, and
its actual local native homeomorphism, all from the same original data. -/
theorem exists_retainedCompactSectionConstruction_nativeAtlas
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (input : HamiltonianChord A (range j₀) (range j₁))
    (output : HamiltonianChord A (range j₀) (range j₁))
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (hWeightPlus : AdmissibleWeight δ gapPlus)
    (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output gapMinus)
    (hAllEnd : ∀ q : ℝ × HilbertParameters,
      ∀ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
        (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val,
        ContinuationStripFullEndJets v δ) :
    ∃ C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2),
      ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
        P.reference =
          C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout ∧
        Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
        P.linearization.IsFredholm ∧ IsClosed (P.linearization.range : Set _) ∧
        FiniteDimensional ℝ P.linearization.ker ∧
        (∀ b : StripW1p δ P.reference.planes 4, b ∈ P.reference.tube.region →
          ∀ q : ℝ × HilbertParameters, q ∈ compactNeckNeighborhood p₀.1 →
            P.sectionMap (b, q) = 0 →
              b ∈ P.reference.tube.core ∧
                ∃ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
                  (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val,
                  v.map = P.reference.tube.map b) ∧
        (∀ r > (0 : ℝ),
          ∃ O : Set ((ℝ × HilbertParameters) ×
              C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)),
            IsOpen O ∧ (p₀, u.map) ∈ O ∧
            (∀ q ∈ O, q.1 ∈ compactNeckNeighborhood p₀.1) ∧
            ∀ q (v : ContinuationStrip
              (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
              (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val),
              (q, v.map) ∈ O →
              ∃ x ∈ P.reference.tube.region, x ∈ P.reference.tube.core ∧
                ‖P.reference.tube.fullBoundedValue x‖ < r ∧
                P.reference.tube.map x = v.map ∧ P.sectionMap (x, q) = 0) ∧
        ∃ (N : Set (StripW1p δ P.reference.planes 4 × (ℝ × HilbertParameters)))
          (O : Set ((ℝ × HilbertParameters) ×
              C(ChordInterval × ChordInterval, Dart Edge → UnitSphere))),
          IsOpen N ∧ (0, p₀) ∈ N ∧ IsOpen O ∧ (p₀, u.map) ∈ O ∧
          ∃ e : {x : StripW1p δ P.reference.planes 4 × (ℝ × HilbertParameters) //
              x ∈ N ∧ P.sectionMap x = 0} ≃ₜ
            {y : (ℝ × HilbertParameters) ×
                C(ChordInterval × ChordInterval, Dart Edge → UnitSphere) //
              y ∈ O ∧ ∃ v : ContinuationStrip
                (selectedCompactRelativeData Qf Qr bf br y.1.1 y.1.2)
                (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val, v.map = y.2},
            ∀ x, (e x).val = (x.val.2, P.reference.tube.map x.val.1) := by
  classical
  obtain ⟨C, P, hP, ⟨H⟩, hFred, hClosed, hFinite⟩ :=
    exists_retainedCompactSectionConstruction_fredholm
      (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀)
      hj₀ hj₁ input output u hWeightPlus hWeightMinus hSpecPlus hSpecMinus (hAllEnd p₀ u)
  have hRecover : ∀ b : StripW1p δ P.reference.planes 4, b ∈ P.reference.tube.region →
      ∀ q : ℝ × HilbertParameters, q ∈ compactNeckNeighborhood p₀.1 →
        P.sectionMap (b, q) = 0 →
          b ∈ P.reference.tube.core ∧
            ∃ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
              (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val,
              v.map = P.reference.tube.map b := by
    intro b hb q hq hZero
    exact P.native_of_completed_zero H hj₀ hj₁ hWeightPlus.1 (hAllEnd p₀ u)
      input.property.2.2.1 output.property.2.2.1 hb q hq hZero
  have hCoverage := P.exists_joint_native_coverage H
    input.property.2.2.1 output.property.2.2.1 hAllEnd
  refine ⟨C, P, hP, ⟨H⟩, hFred, hClosed, hFinite, hRecover, hCoverage, ?_⟩
  let : CompleteSpace (StripW1p δ P.reference.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨Bop, Fop, hBop, hFop, hBL, hFactor⟩ :=
    P.reference.tube.exists_relativeSection_value_factorization
      P.reference.background P.reference.backgroundDomain P.reference.backgroundDomain_open
      p₀ P.principal P.zeroth P.principal_smooth P.zeroth_smooth
      P.reference.background_mem (|p₀.1| + 2)
  have hBL' : Bop (0, p₀) = P.linearization := by
    simpa only [RetainedCompactSectionConstruction.linearization] using hBL
  have hFactor' : ∀ x : StripW1p δ P.reference.planes 4 × (ℝ × HilbertParameters),
      P.sectionMap x =
        Bop (P.reference.tube.fullBoundedValue x.1, x.2) x.1 +
          Fop (P.reference.tube.fullBoundedValue x.1, x.2) := by
    intro x
    simpa only [RetainedCompactSectionConstruction.sectionMap] using hFactor x
  have hQOpen : IsOpen (compactNeckNeighborhood p₀.1) := by
    change IsOpen (Prod.fst ⁻¹' Ioo (p₀.1 - 1) (p₀.1 + 1))
    exact isOpen_Ioo.preimage continuous_fst
  have hQCenter : p₀ ∈ compactNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (compactNeckNeighborhood_mem_nhds p₀)
  let physicalMap (_ : ℝ × HilbertParameters) (x : StripW1p δ P.reference.planes 4) :
      C(ChordInterval × ChordInterval, Dart Edge → UnitSphere) :=
    P.reference.tube.map x
  have hMap0 : physicalMap p₀ 0 = u.map := P.reference.map_zero
  have hPhysical : ContinuousOn
      (fun x : StripW1p δ P.reference.planes 4 × (ℝ × HilbertParameters) ↦
        (x.2, physicalMap x.2 x.1))
      (P.reference.tube.region ×ˢ compactNeckNeighborhood p₀.1) :=
    continuous_snd.continuousOn.prodMk
      (P.reference.tube.continuousOn_map.comp continuous_fst.continuousOn
        (fun _ hx ↦ hx.1))
  let native (q : (ℝ × HilbertParameters) ×
      C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)) : Prop :=
    ∃ v : ContinuationStrip
      (selectedCompactRelativeData Qf Qr bf br q.1.1 q.1.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val, v.map = q.2
  have hNative : ∀ x ∈ P.reference.tube.region,
      ∀ q ∈ compactNeckNeighborhood p₀.1,
        P.sectionMap (x, q) = 0 → native (q, physicalMap q x) := by
    intro x hx q hq hZero
    exact (hRecover x hx q hq hZero).2
  have hJointCoverage : ∀ r > (0 : ℝ),
      ∃ O : Set ((ℝ × HilbertParameters) ×
          C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)),
        IsOpen O ∧ (p₀, u.map) ∈ O ∧ ∀ y ∈ O, native y →
          ∃ x ∈ P.reference.tube.region, ‖P.reference.tube.fullBoundedValue x‖ < r ∧
            (y.1, physicalMap y.1 x) = y ∧ P.sectionMap (x, y.1) = 0 := by
    intro r hr
    obtain ⟨O, hO, hCenter, _, hCover⟩ := hCoverage r hr
    refine ⟨O, hO, hCenter, ?_⟩
    intro y hy hNativeY
    obtain ⟨v, hv⟩ := hNativeY
    have hvNear : (y.1, v.map) ∈ O := by
      simpa only [hv, Prod.mk.eta] using hy
    obtain ⟨x, hx, _, hValue, hMap, hZero⟩ := hCover y.1 v hvNear
    exact ⟨x, hx, hValue, Prod.ext rfl (hMap.trans hv), hZero⟩
  have hRead : ∃ (r : ℝ)
      (O : Set ((ℝ × HilbertParameters) ×
        C(ChordInterval × ChordInterval, Dart Edge → UnitSphere))),
      0 < r ∧ IsOpen O ∧ (p₀, u.map) ∈ O ∧
      ∃ read : O → ((ℝ × ℝ) →ᵇ (Dart Edge → EuclideanSpace ℝ (Fin 2))),
        Continuous read ∧
        ∀ q x, x ∈ P.reference.tube.region →
          ‖P.reference.tube.fullBoundedValue x‖ < r →
          ∀ hx : (q, physicalMap q x) ∈ O,
            read ⟨(q, physicalMap q x), hx⟩ = P.reference.tube.fullBoundedValue x := by
    obtain ⟨r, Omap, hr, hOmap, hCenter, readMap, hReadMap, hReadback⟩ :=
      H.physicalCompactTube.exists_continuation_continuous_valueReadout
        P.reference.tube H.tube_compact_eq
    let O : Set ((ℝ × HilbertParameters) ×
        C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)) :=
      Prod.snd ⁻¹' Omap
    let toMaps (y : O) : Omap := ⟨y.val.2, y.property⟩
    have hToMaps : Continuous toMaps :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    have hCenter' : (p₀, u.map) ∈ O := by
      change u.map ∈ Omap
      exact hCenter
    refine ⟨r, O, hr, hOmap.preimage continuous_snd, hCenter',
      readMap ∘ toMaps, hReadMap.comp hToMaps, ?_⟩
    intro q x hx hrx hm
    exact hReadback x hx hrx hm
  exact exists_joint_nativeZero_homeomorph_of_value_factorization
    P.linearization P.reference.tube.fullBoundedValue hClosed hFinite
    (P.reference.tube.fullBoundedValue_injective hWeightPlus.1.le).injOn
    P.sectionMap Bop Fop hFactor' p₀
    (ball (0 : (ℝ × ℝ) →ᵇ (Dart Edge → EuclideanSpace ℝ (Fin 2)))
      P.reference.tube.radius ×ˢ (univ : Set (ℝ × HilbertParameters)))
    (isOpen_ball.prod isOpen_univ)
    ⟨mem_ball_self P.reference.tube.radius_pos, mem_univ _⟩
    hBop hFop hBL' P.reference.tube.region P.reference.tube.region_isOpen
    P.reference.tube.zero_mem_region (compactNeckNeighborhood p₀.1)
    hQOpen hQCenter physicalMap u.map hMap0 hPhysical native hNative hJointCoverage hRead

end JainFirst.Pairwise.NativeRelativeContinuationSection
