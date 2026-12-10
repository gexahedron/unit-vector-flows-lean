module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactPresentedCorrespondence
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsPhysicalReadout
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# The native local topology of one original compact relative packet

The original two-direction construction already retains one richer C and
its exact section packet P. Its compact tube supplies a continuous readout
of the same bounded coordinate value. The original relative value
factorization then yields a parameter-preserving local homeomorphism.

The only operator inputs still required are closed range and finite kernel
of P.linearization itself. They occur after the exact P has been retained.
No independently chosen Fredholm operator or finite-dimensional parameter
space is substituted, and no operator certificate is constructed here.

This research source is uncompiled and outside the active manifest.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.SelectedWeight
  NativeCylindricalOriginalEnds NativeCylindricalGraph
  CylindricalGraphBraneAttachment GraphCoefficients.NativeVertexSupport
  NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private local instance compactPresentedAtlasStateNormedSpace
    (index : Type) [Fintype index] (weight : ℝ)
    (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → EuclideanSpace ℝ (Fin 2))) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Presented

variable {Edge : Type} [Fintype Edge]

/-- Keep both native directions and append the local homeomorphism on the
same packet, conditional only on closed range and finite kernel of its
literal retained state linearization. -/
def CompactPresentedAtlas
    (low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    (hLow : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      low.model low.embedding)
    (hHigh : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      high.model high.embedding)
    {A B : StripData (sphereProductForm (Dart Edge))}
    (Qf : CompactContinuationFamily (E := Edge) A B)
    (Qr : CompactContinuationFamily (E := Edge) B A)
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {L₀ L₁ : Set (Dart Edge → UnitSphere)}
    {input output : HamiltonianChord A L₀ L₁}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val) (δ : ℝ) : Prop :=
  low.support = L₀ ∧ high.support = L₁ ∧
  let j₀ := SmoothEmbedding.ofIsSmoothEmbedding low.embedding hLow.isSmoothEmbedding
  let j₁ := SmoothEmbedding.ofIsSmoothEmbedding high.embedding hHigh.isSmoothEmbedding
  ∃ u' : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val,
    u'.map = u.map ∧
      ∃ C : RetainedFixedSphereProductReadout j₀ j₁ u' δ (|p₀.1| + 2),
        ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u' δ,
          P.reference = C.toFixedSphereProductReadout ∧
          Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
          (∀ b : StripW1p δ P.reference.planes 4, b ∈ P.reference.tube.region →
            ∀ q : ℝ × HilbertParameters, q ∈ compactNeckNeighborhood p₀.1 →
              P.sectionMap (b, q) = 0 →
                b ∈ P.reference.tube.core ∧
                  ∃ v : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
                    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val,
                    v.map = P.reference.tube.map b) ∧
          (∀ r > (0 : ℝ),
            ∃ O : Set ((ℝ × HilbertParameters) ×
                C(ChordInterval × ChordInterval, Dart Edge → UnitSphere)),
              IsOpen O ∧ (p₀, u.map) ∈ O ∧
              (∀ q ∈ O, q.1 ∈ compactNeckNeighborhood p₀.1) ∧
              ∀ q (v : ContinuationStrip
                (selectedCompactRelativeData Qf Qr bf br q.1 q.2)
                (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val),
                (q, v.map) ∈ O →
                ∃ x ∈ P.reference.tube.region, x ∈ P.reference.tube.core ∧
                  ‖P.reference.tube.fullBoundedValue x‖ < r ∧
                  P.reference.tube.map x = v.map ∧ P.sectionMap (x, q) = 0) ∧
          (IsClosed (P.linearization.range :
              Set (StripLp (E := Dart Edge → EuclideanSpace ℝ (Fin 2)) 4)) →
            FiniteDimensional ℝ P.linearization.ker →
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
                    (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val, v.map = y.2},
                ∀ x, (e x).val = (x.val.2, P.reference.tube.map x.val.1))

/-- The fixed compact physical readout and the original relative value
factorization apply to the very same packet returned by correspondence. -/
theorem compactPresentedCorrespondence_with_nativeAtlas
    {low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere)}
    [low.model.Boundaryless] [high.model.Boundaryless]
    [IsManifold low.model ∞ low.carrier] [IsManifold high.model ∞ high.carrier]
    {hLow : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      low.model low.embedding}
    {hHigh : (sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate.IsLagrangianEmbedding
      high.model high.embedding}
    {A B : StripData (sphereProductForm (Dart Edge))}
    {Qf : CompactContinuationFamily (E := Edge) A B}
    {Qr : CompactContinuationFamily (E := Edge) B A}
    {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
    {L₀ L₁ : Set (Dart Edge → UnitSphere)}
    {input output : HamiltonianChord A L₀ L₁}
    {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val} {δ : ℝ}
    (hCorrespondence : CompactPresentedCorrespondence
      low high hLow hHigh Qf Qr bf br p₀ u δ)
    (hδ : 0 ≤ δ) :
    CompactPresentedAtlas low high hLow hHigh Qf Qr bf br p₀ u δ := by
  dsimp only [CompactPresentedCorrespondence] at hCorrespondence
  obtain ⟨hLowSupport, hHighSupport, u', hu, C, P, hP, ⟨H⟩,
    hRecover, hCoverage⟩ := hCorrespondence
  dsimp only [CompactPresentedAtlas]
  refine ⟨hLowSupport, hHighSupport, u', hu, C, P, hP, ⟨H⟩,
    hRecover, hCoverage, ?_⟩
  intro hClosed hFinite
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
  have hMap0 : physicalMap p₀ 0 = u.map := P.reference.map_zero.trans hu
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
      (fun _ ↦ L₀) (fun _ ↦ L₁) input.val output.val, v.map = q.2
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
      rw [← hu]
      exact hCenter
    refine ⟨r, O, hr, hOmap.preimage continuous_snd, hCenter',
      readMap ∘ toMaps, hReadMap.comp hToMaps, ?_⟩
    intro q x hx hrx hm
    exact hReadback x hx hrx hm
  exact exists_joint_nativeZero_homeomorph_of_value_factorization
    P.linearization P.reference.tube.fullBoundedValue hClosed hFinite
    (P.reference.tube.fullBoundedValue_injective hδ).injOn
    P.sectionMap Bop Fop hFactor' p₀
    (ball (0 : (ℝ × ℝ) →ᵇ (Dart Edge → EuclideanSpace ℝ (Fin 2)))
      P.reference.tube.radius ×ˢ (univ : Set (ℝ × HilbertParameters)))
    (isOpen_ball.prod isOpen_univ)
    ⟨mem_ball_self P.reference.tube.radius_pos, mem_univ _⟩
    hBop hFop hBL' P.reference.tube.region P.reference.tube.region_isOpen
    P.reference.tube.zero_mem_region (compactNeckNeighborhood p₀.1)
    hQOpen hQCenter physicalMap u.map hMap0 hPhysical native hNative hJointCoverage hRead

end Presented

section OriginalPresentations

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance compactAtlasVertexBoundaryless :
    (graphBranes G φ JainFirst.Floer.V2.Label.vertex).model.Boundaryless :=
  inferInstanceAs (nativeVertexModel V).Boundaryless
local instance compactAtlasVertexManifold :
    IsManifold (graphBranes G φ JainFirst.Floer.V2.Label.vertex).model ∞
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex).carrier :=
  inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))
local instance compactAtlasStageBoundaryless (s : Finset E) :
    (nativeStageBrane s).model.Boundaryless :=
  inferInstanceAs (nativeStageModel s).Boundaryless
local instance compactAtlasStageManifold (s : Finset E) :
    IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s))

/-- The ordinary physical construction supplies the native topology conditional on the exact retained linearization. -/
theorem exists_ordinary_compactPresentedAtlas
    {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (Aord : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ Aord δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (Aord.data s) B)
    (Qr : CompactContinuationFamily (E := E) B (Aord.data s))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : mixedStageChord G (Aord.data s) s}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input.val output.val) :
    CompactPresentedAtlas
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s)
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeStageParam_isLagrangianEmbedding s)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedCorrespondence_with_nativeAtlas
    (exists_ordinary_compactPresentedCorrespondence G φ Aord s hOrd Qf Qr bf br p₀ u) hOrd.1.1.le

local instance compactAtlasFinalVertexBoundaryless
    (A : StripData (sphereProductForm (Dart E))) :
    (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).model.Boundaryless :=
  inferInstanceAs (nativeVertexModel V).Boundaryless
local instance compactAtlasFinalVertexManifold
    (A : StripData (sphereProductForm (Dart E))) :
    IsManifold
      (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).model ∞
      (chordFinalLowerBrane A (graphBranes G φ JainFirst.Floer.V2.Label.vertex)).carrier :=
  inferInstanceAs (IsManifold (nativeVertexModel V) ∞ (V → TrineLevel))

/-- The ordinary final-time construction supplies the native topology conditional on the exact retained linearization. -/
theorem exists_ordinaryFinal_compactPresentedAtlas
    {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (Aord : OrdinaryStageFamily G φ a F aL) (s : Finset E) {δ : ℝ}
    (hOrd : OrdinaryStageAllStagesAdmissible G φ Aord δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E)
      (chordFinalFrameData (Aord.data s) (sphereProductForm_isSymplectic (Dart E))) B)
    (Qr : CompactContinuationFamily (E := E) B
      (chordFinalFrameData (Aord.data s) (sphereProductForm_isSymplectic (Dart E))))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : HamiltonianChord
      (chordFinalFrameData (Aord.data s) (sphereProductForm_isSymplectic (Dart E)))
      (chordFinalLower (Aord.data s) G.vertexConstraint) (edgeStage s)}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ chordFinalLower (Aord.data s) G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val) :
    CompactPresentedAtlas
      (chordFinalLowerBrane (Aord.data s)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
      (nativeStageBrane s)
      (ContinuationWeight.chordFlowForward_lagrangianEmbedding (Aord.data s)
        (sphereProductForm_isSymplectic (Dart E))
        (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
      (nativeStageParam_isLagrangianEmbedding s)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedCorrespondence_with_nativeAtlas
    (exists_ordinaryFinal_compactPresentedCorrespondence G φ Aord s hOrd Qf Qr bf br p₀ u) hOrd.1.1.le

omit [Fintype V] in
local instance compactAtlasTraceBoundaryless
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    (nativeTraceEndStageBrane hR hsmall edge i).model.Boundaryless :=
  inferInstanceAs (nativeStageModel i.1).Boundaryless

omit [Fintype V] in
local instance compactAtlasTraceManifold
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (edge : E) (i : Finset E × Bool) :
    IsManifold (nativeTraceEndStageBrane hR hsmall edge i).model ∞
      (nativeTraceEndStageBrane hR hsmall edge i).carrier :=
  inferInstanceAs (IsManifold (nativeStageModel i.1) ∞ (NativeStageCarrier i.1))

/-- The cylindrical physical construction supplies the native topology conditional on the exact retained linearization. -/
theorem exists_cylindricalPhysical_compactPresentedAtlas
    (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : Dart E → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (originalHeightData hRef upper hUpper a_cyl i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalHeightData hRef upper hUpper a_cyl i))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : nativeTraceEndFamilyChord G hR (Fact.out (p := R < 1 / 8)) edge
      (originalHeightData hRef upper hUpper a_cyl i) i}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    CompactPresentedAtlas
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageParam_isLagrangianEmbedding hR
        (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedCorrespondence_with_nativeAtlas
    (exists_cylindricalPhysical_compactPresentedCorrespondence G φ edge hRef upper hUpper hR a_cyl i hCyl Qf Qr bf br p₀ u) hCyl.1.le

/-- The cylindrical final-time construction supplies the native topology conditional on the exact retained linearization. -/
theorem exists_cylindricalFinal_compactPresentedAtlas
    (edge : E)
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (a_cyl : Dart E → Vec3) (i : Finset E × Bool) {δ : ℝ}
    (hCyl : CylindricalCompactEndsAdmissible G φ edge hRef upper hUpper hR a_cyl δ)
    {B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) (originalFinalData hRef upper hUpper a_cyl i) B)
    (Qr : CompactContinuationFamily (E := E) B (originalFinalData hRef upper hUpper a_cyl i))
    (bf br : HilbertParameters) (p₀ : ℝ × HilbertParameters)
    {input output : HamiltonianChord (originalFinalData hRef upper hUpper a_cyl i)
      (chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support}
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint)
      (fun _ ↦ (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support)
      input.val output.val) :
    CompactPresentedAtlas
      (chordFinalLowerBrane (originalHeightData hRef upper hUpper a_cyl i)
        (graphBranes G φ JainFirst.Floer.V2.Label.vertex))
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i)
      (ContinuationWeight.chordFlowForward_lagrangianEmbedding
        (originalHeightData hRef upper hUpper a_cyl i)
        (sphereProductForm_isSymplectic (Dart E))
        (graphLagrangianObligation G φ JainFirst.Floer.V2.Label.vertex))
      (nativeTraceEndStageParam_isLagrangianEmbedding hR
        (Fact.out (p := R < 1 / 8)) edge i)
      Qf Qr bf br p₀ u δ := by
  exact compactPresentedCorrespondence_with_nativeAtlas
    (exists_cylindricalFinal_compactPresentedCorrespondence G φ edge hRef upper hUpper hR a_cyl i hCyl Qf Qr bf br p₀ u) hCyl.1.le

end OriginalPresentations
end JainFirst.Pairwise.NativeRelativeContinuationSection
