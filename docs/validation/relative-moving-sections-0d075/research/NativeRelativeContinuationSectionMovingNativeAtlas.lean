module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingValueReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeFactor

/-!
# Research draft: native local atlas on the exact retained moving section

Uncompiled and excluded from the active implementation manifest. The original
rate certificates give the original weight and both directions of native zero
correspondence. Joint readback and the existing exact-state value estimate give
the original local homeomorphism. Closed range and finite kernel are required
for this very L; no independently selected Fredholm operator is substituted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Λ" => HilbertParameters
local notation "Parameter" => ℝ × (Λ × Λ)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "Fibre" => ((ℂ × (R² × R²)) × (RD → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge

local instance movingNativeAtlasTraceAtlas :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance movingNativeAtlasTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : Λ)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Datum" => retainedData hQ W p s b
local notation "P₀" => originalHeightData hRef Up hUp a (∅, false)
local notation "K₀" => compactSupport edge (originalMovedLower G hRef Up hUp a)

variable {forward : Bool}
  (Kplus : Family G φ edge hRef Up hUp hR WB s a Datum forward)
  (Kminus : Family G φ edge hRef Up hUp hR WB s a Datum (!forward))
  (bplus bminus : Λ) (p₀ : Parameter)
  {input output : HamiltonianChord Datum
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef Up hUp WB a forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip
    (translatedData Kplus.family Kminus.family bplus bminus p₀.1 p₀.2)
    (lowerTrack G edge hRef Up hUp WB a forward p₀.1)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {δ : ℝ}
  (C : RetainedMovingReferenceReadout hQ W s p b Kplus Kminus bplus bminus p₀ u δ)
  {Ψ : StripW1p δ C.planes 4 × Parameter → StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  {L : StripW1p δ C.planes 4 →L[ℝ] StripLp
    (E := ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (RemainingDart edge → EuclideanSpace ℝ (Fin 2)))) 4}
  (A : RetainedMovingSectionCoefficients hQ W s p b Kplus Kminus bplus bminus p₀ u C Ψ L)

/-- The joint section built with C has a parameter-preserving native local
zero atlas in the original weighted and compact-open topologies. The only
remaining analytic inputs are closed range and finite kernel of its literal
state linearization L, whose construction-time equality A retains. -/
theorem RetainedMovingSectionCoefficients.exists_joint_nativeZero_homeomorph
    (outgoing : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) δ)
    (incoming : EdgeMemberSpectralRateWeight hQ W s
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) δ)
    (hClosed : IsClosed (L.range : Set (StripLp (E := Fibre) 4)))
    (hFinite : FiniteDimensional ℝ L.ker) :
    ∃ (N : Set (StripW1p δ C.planes 4 × Parameter))
      (O : Set (Parameter × C(Square, Target))),
      IsOpen N ∧ (0,p₀) ∈ N ∧ IsOpen O ∧ (p₀,u.map) ∈ O ∧
      ∃ e : {x : StripW1p δ C.planes 4 × Parameter // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {q : Parameter × C(Square, Target) // q ∈ O ∧
          ∃ v : ContinuationStrip
            (translatedData Kplus.family Kminus.family bplus bminus q.1.1 q.1.2)
            (lowerTrack G edge hRef Up hUp WB a forward q.1.1)
            (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
            v.map = q.2},
        ∀ x, (e x).val =
          (x.val.2,(relativeMovingTube WB forward C.tube p₀.1 x.val.2.1).map x.val.1) := by
  have hδ : 0 < δ := by
    cases forward with
    | true =>
      let hprofile : ContDiff ℝ ∞ (WB).outgoingProfile :=
        contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
      let L₀ := lowerBrane G φ edge P₀ hprofile
      have hBase : NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a true chordStart = L₀.support := by
        simpa only [ite_true] using Kplus.lower_negative_collar chordStart (Or.inl rfl)
      let input' : HamiltonianChord Datum L₀.support (upperBrane edge hR s).support :=
        ⟨input.val, hBase ▸ input.property.1, input.property.2.1,
          input.property.2.2.1, input.property.2.2.2⟩
      obtain ⟨_, hWeight, _⟩ := (outgoing p b input').1
      exact hWeight.1
    | false =>
      let hprofile : ContDiff ℝ ∞ (WB).incomingProfile :=
        contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)
      let L₀ := lowerBrane G φ edge P₀ hprofile
      have hBase : NativeCylindricalSelectedComparison.movingLowerTrack
          G edge hRef Up hUp WB a false chordStart = L₀.support := by
        simpa only [Bool.false_eq_true, ite_false] using
          Kplus.lower_negative_collar chordStart (Or.inl rfl)
      let input' : HamiltonianChord Datum L₀.support (upperBrane edge hR s).support :=
        ⟨input.val, hBase ▸ input.property.1, input.property.2.1,
          input.property.2.2.1, input.property.2.2.2⟩
      obtain ⟨_, hWeight, _⟩ := (incoming p b input').1
      exact hWeight.1
  let : CompleteSpace (StripW1p δ C.planes 4) :=
    Submodule.topologicalClosure.completeSpace _
  obtain ⟨B,F,hB,hF,hBL,hFactor⟩ :=
    C.tube.exists_relativeSection_value_factorization C.background C.backgroundDomain
      C.backgroundDomain_open p₀ A.principal A.zeroth A.principal_smooth A.zeroth_smooth
      C.background_mem (|p₀.1| + 3)
  have hBL' : B (0,p₀) = L := hBL.trans A.linearization_eq.symm
  have hFactor' : ∀ x : StripW1p δ C.planes 4 × Parameter,
      Ψ x = B (C.tube.fullBoundedValue x.1,x.2) x.1 +
        F (C.tube.fullBoundedValue x.1,x.2) := by
    intro x
    exact (congrFun A.section_eq x).trans (hFactor x)
  have hQOpen : IsOpen (movingNeckNeighborhood p₀.1) := by
    change IsOpen (Prod.fst ⁻¹' Ioo (p₀.1 - 1) (p₀.1 + 1))
    exact isOpen_Ioo.preimage continuous_fst
  have hQCenter : p₀ ∈ movingNeckNeighborhood p₀.1 :=
    mem_of_mem_nhds (movingNeckNeighborhood_mem_nhds p₀)
  let physicalMap (q : Parameter) (x : StripW1p δ C.planes 4) : C(Square, Target) :=
    (relativeMovingTube WB forward C.tube p₀.1 q.1).map x
  have hMap0 : physicalMap p₀ 0 = u.map := by
    dsimp only [physicalMap]
    rw [relativeMovingTube_map_reference]
    exact C.map_zero
  have hPhysical : ContinuousOn
      (fun x : StripW1p δ C.planes 4 × Parameter ↦ (x.2,physicalMap x.2 x.1))
      (C.tube.region ×ˢ movingNeckNeighborhood p₀.1) :=
    (C.continuousOn_joint_physicalMap WB forward (p₀ := p₀)).mono
      (fun _ hx ↦ ⟨hx.1,mem_univ _⟩)
  let native (q : Parameter × C(Square, Target)) : Prop :=
    ∃ v : ContinuationStrip
      (translatedData Kplus.family Kminus.family bplus bminus q.1.1 q.1.2)
      (lowerTrack G edge hRef Up hUp WB a forward q.1.1)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
      v.map = q.2
  have hNative : ∀ x ∈ C.tube.region, ∀ q ∈ movingNeckNeighborhood p₀.1,
      Ψ (x,q) = 0 → native (q,physicalMap q x) := by
    intro x hx q hq hZero
    exact RetainedMovingSectionCoefficients.native_of_completed_zero
      hQ W s p b Kplus Kminus bplus bminus p₀ u C A outgoing incoming hx q hq hZero
  have hRecover : ∀ r > (0 : ℝ), ∃ O : Set (Parameter × C(Square, Target)),
      IsOpen O ∧ (p₀,u.map) ∈ O ∧ ∀ y ∈ O, native y →
        ∃ x ∈ C.tube.region, ‖C.tube.fullBoundedValue x‖ < r ∧
          (y.1,physicalMap y.1 x) = y ∧ Ψ (x,y.1) = 0 := by
    intro r hr
    obtain ⟨O,hO,hCenter,_,hCoverage⟩ :=
      RetainedMovingSectionCoefficients.exists_joint_native_coverage
        hQ W s p b Kplus Kminus bplus bminus p₀ u C A outgoing incoming r hr
    refine ⟨O,hO,hCenter,?_⟩
    intro y hy hNativeY
    obtain ⟨v,hv⟩ := hNativeY
    have hvNear : (y.1,v.map) ∈ O := by
      simpa only [hv,Prod.mk.eta] using hy
    obtain ⟨x,hx,_,hValue,hMap,hZero⟩ := hCoverage y.1 v hvNear
    exact ⟨x,hx,hValue,Prod.ext rfl (hMap.trans hv),hZero⟩
  exact exists_joint_nativeZero_homeomorph_of_value_factorization
    L C.tube.fullBoundedValue hClosed hFinite
    (C.tube.fullBoundedValue_injective hδ.le).injOn Ψ B F hFactor' p₀
    (ball (0 : Point →ᵇ Fibre) C.tube.radius ×ˢ (univ : Set Parameter))
    (isOpen_ball.prod isOpen_univ) ⟨mem_ball_self C.tube.radius_pos,mem_univ _⟩
    hB hF hBL' C.tube.region C.tube.region_isOpen C.tube.zero_mem_region
    (movingNeckNeighborhood p₀.1) hQOpen hQCenter physicalMap u.map hMap0 hPhysical
    native hNative hRecover
    (C.exists_joint_continuous_valueReadout WB forward (p₀ := p₀))

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
