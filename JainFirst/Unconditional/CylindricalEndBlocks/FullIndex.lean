module

public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers
public import JainFirst.Unconditional.CylindricalEndBlocks.IndexSplit
public import JainFirst.Unconditional.CylindricalEndBlocks.ChartIndex
public import JainFirst.Unconditional.CylindricalEndBlocks.SelfParity
public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductSections
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Companion
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Main
public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberSelectedRigidFiniteness
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreModuli
import all JainFirst.Pairwise.NativeCylindricalGraphEndCounts
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Intrinsic compact-end round index `(A) = (B) = (C)` and unconditional `indexOneQuotient` finiteness

Combines `ChartIndex.lean` (`(A) = (B)` and `(D) = (E)`), `IndexSplit.lean` (`(B) = (C)`), and
`SelfParity.lean` (`input = output` evenness) to define intrinsic, compact-frame-independent,
`b`-independent, and `selection`-independent isolated-end indices `outgoingEndRoundIndex` and
`incomingEndRoundIndex` on `Q.data p (endIndex edge s k)`, prove exact predicate matches
`outgoingFullModuli_indexOneQuotient_iff` and `incomingFullModuli_indexOneQuotient_iff`,
provide explicit non-vacuity (`exists_fredholm_product_companion_at`), and derive unconditional
finiteness `selectedStageRigidFinite_all` for **all** chord pairs `(x, y)` (including `x = y`).
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti
  Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalRetainedDiagonal
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalEndData.Selection
  JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CylindricalRegularity
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.CrossBlock.RetainedMember

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local instance endBlocksFullFactFourInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance endBlocksFullVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩
local instance endBlocksFullSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endBlocksFullProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Square" => ChordInterval × ChordInterval

/-! ## Section 3: `(A) = (B) = (C)` — Intrinsic compact-end index & `indexOneQuotient` -/

section RetainedFullIndex

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
  (sphereProductModel RD))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "iK" => cobordismFixedBoundary_compactProductInclusion RD
local notation "hωF" => sphereProductForm_isSymplectic (Dart E)
local notation "hSmall" => Fact.out (p := R < 1 / 8)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef upper hUpper a (∅, false)
local notation "Moved" => originalMovedLower G hRef upper hUpper a
local notation "C₀" => compactSupport edge Moved
local notation "Rest" s:max => remainingStage edge s
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (Rest s)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "EndC" p:max s:max k:max =>
  HamiltonianChord (Q.data p (endIndex edge s k)) G.vertexConstraint (EndSup (endIndex edge s k))
local notation "kLow" => movedLowerEmbedding G φ edge P₀
local notation "kUp" s:max k:max => compactEndEmbedding edge hR hSmall (endIndex edge s k)
local notation "outLow" =>
  lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
local notation "inLow" =>
  lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))

local instance endBlocksFullTraceChartInst :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance endBlocksFullTraceManifoldInst :
    IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- `range (remainingEmbedding edge s) = remainingStage edge s`. -/
private theorem remaining_range_eq_Rest (s : Finset E) :
    range (remainingEmbedding edge s) = Rest s := by
  simpa only [remainingEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
    remainingParam_range edge s

/-- `compactSupport edge (originalUpper edge s k) = range (compactEndEmbedding ... (endIndex edge s k))`. -/
theorem compactOriginalUpper_eq_range (s : Finset E) (k : Fin 3) :
    compactSupport edge (originalUpper (R := R) edge s k) = range (kUp s k) := by
  rw [← endUpperSupport_eq_originalUpper (R := R) (hR := hR) (edge := edge) s k,
    nativeTraceEndUpperSupport_eq_range hR hSmall edge (endIndex edge s k)]
  ext z
  change (coordinateDiffeomorph edge).symm z ∈
      range (nativeTraceEndStageParam hR hSmall edge (endIndex edge s k)) ↔
    z ∈ range (kUp s k)
  rw [compactEndEmbedding_coe]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change coordinateDiffeomorph edge
        (nativeTraceEndStageParam hR hSmall edge (endIndex edge s k) n) = z
    rw [hn]
    exact (coordinateDiffeomorph edge).apply_symm_apply z
  · rintro ⟨n, rfl⟩
    exact ⟨n, ((coordinateDiffeomorph edge).symm_apply_apply _).symm⟩

/-- Intrinsic compact-end chord attached to a full-dart chord of `Q.data p (endIndex edge s k)`.
Depends only on the isolated end datum `Q.data p (endIndex edge s k)` (independent of `W`, `b`). -/
def endCompactChord (p : HilbertParameters) (s : Finset E) (k : Fin 3)
    (x : EndC p s k) :
    HamiltonianChord (endsCompactData edge (Q.data p) s k) (range kLow) (range (kUp s k)) :=
  Correspondence.chordMono
    (movedLower_range_eq_C₀ (G := G) (φ := φ) (edge := edge) (hRef := hRef)
      (upper := upper) (hUpper := hUpper) (a := a)).symm.subset
    (compactOriginalUpper_eq_range (edge := edge) (hR := hR) s k).subset
    (compactChord edge (chordFinalFrameData (Q.data p (endIndex edge s k)) hωF)
      (fun _ _ ↦ rfl) Moved (originalUpper (R := R) edge s k)
      (Correspondence.chordMono
        (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
        (endUpperSupport_eq_originalUpper s k).subset
        (chordFinalFrameChord (Q.data p (endIndex edge s k)) hωF x)))

/-- Intrinsic compact-end strip attached to a full-dart strip `w` of `Q.data p (endIndex edge s k)`.
Depends only on `Q.data p (endIndex edge s k)` (independent of `W`, `b`, and any selection). -/
def endCompactStrip (p : HilbertParameters) (s : Finset E) (k : Fin 3)
    {x y : EndC p s k} (w : Strip (Q.data p (endIndex edge s k)) x y) :
    Strip (endsCompactData edge (Q.data p) s k)
      (endCompactChord hQ p s k x) (endCompactChord hQ p s k y) :=
  let P := chordFinalFrameData (Q.data p (endIndex edge s k)) hωF
  let hP : ∀ t z, P.hamiltonian (t, z) = 0 := fun _ _ ↦ rfl
  let x₁ := Correspondence.chordMono
    (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
    (endUpperSupport_eq_originalUpper s k).subset
    (chordFinalFrameChord (Q.data p (endIndex edge s k)) hωF x)
  let y₁ := Correspondence.chordMono
    (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
    (endUpperSupport_eq_originalUpper s k).subset
    (chordFinalFrameChord (Q.data p (endIndex edge s k)) hωF y)
  let w₁ : Strip P x₁ y₁ := Correspondence.stripMono
    (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
    (endUpperSupport_eq_originalUpper s k).subset
    (chordFinalFrameStrip hωF w)
  Correspondence.stripMono
    (movedLower_range_eq_C₀ (G := G) (φ := φ) (edge := edge) (hRef := hRef)
      (upper := upper) (hUpper := hUpper) (a := a)).symm.subset
    (compactOriginalUpper_eq_range (edge := edge) (hR := hR) s k).subset
    (compactStrip edge P hP Moved (originalUpper (R := R) edge s k)
      (stripEndpointTransport
        (fullChord_compactChord edge P hP Moved (originalUpper (R := R) edge s k) x₁).symm
        (fullChord_compactChord edge P hP Moved (originalUpper (R := R) edge s k) y₁).symm
        w₁))

theorem endCompactStrip_map (p : HilbertParameters) (s : Finset E) (k : Fin 3)
    {x y : EndC p s k} (w : Strip (Q.data p (endIndex edge s k)) x y) (q : Square) :
    (endCompactStrip hQ p s k w).map q =
      coordinates edge (chordFlow (Q.data p (endIndex edge s k)) q.2.val 1 (w.map q)) := by
  let P := chordFinalFrameData (Q.data p (endIndex edge s k)) hωF
  let hP : ∀ t z, P.hamiltonian (t, z) = 0 := fun _ _ ↦ rfl
  let x₁ := Correspondence.chordMono
    (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
    (endUpperSupport_eq_originalUpper s k).subset
    (chordFinalFrameChord (Q.data p (endIndex edge s k)) hωF x)
  let y₁ := Correspondence.chordMono
    (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
    (endUpperSupport_eq_originalUpper s k).subset
    (chordFinalFrameChord (Q.data p (endIndex edge s k)) hωF y)
  let w₁ : Strip P x₁ y₁ := Correspondence.stripMono
    (member_chordFinalLower_eq hQ p (endIndex edge s k)).subset
    (endUpperSupport_eq_originalUpper s k).subset
    (chordFinalFrameStrip hωF w)
  change coordinates edge
      ((stripEndpointTransport
        (fullChord_compactChord edge P hP Moved (originalUpper (R := R) edge s k) x₁).symm
        (fullChord_compactChord edge P hP Moved (originalUpper (R := R) edge s k) y₁).symm
        w₁).map q) = _
  rw [stripEndpointTransport_map]
  rfl

-- Evaluate the composite before projecting the strip map or passing to the quotient.
private theorem applyThree {X₀ X₁ X₂ X₃ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace X₃] (e : X₀ ≃ₜ X₁) (f : X₁ ≃ₜ X₂)
    (g : X₂ ≃ₜ X₃) (x : X₀) :
    (e.trans (f.trans g)) x = g (f (e x)) := rfl

theorem outgoingFullStripHomeomorph_map_eq_insertMap (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) :
    (outgoingFullStripHomeomorph hQ W p s b w).map =
      NativeCylindricalDiagonal.Fibre.insertMap
        (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
        (endCompactStrip hQ p s 0 w).map := by
  let w₁ : Strip (memberFinalData (Q := Q) p (endIndex edge s 0))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)
        (chordFinalFrameChord (Q.data p (endIndex edge s 0)) hωF x))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)
        (chordFinalFrameChord (Q.data p (endIndex edge s 0)) hωF y)) :=
    stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
      (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameStripHomeomorph hωF w)
  have hfull : outgoingFullStripHomeomorph hQ W p s b w = outgoingFinalStripHomeomorph hQ W p s b w₁ :=
    applyThree (chordFinalFrameStripHomeomorph hωF)
      (stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0))
      (outgoingFinalStripHomeomorph hQ W p s b) w
  refine (congrArg Strip.map hfull).trans
    ((outgoingFinalStripHomeomorph_map hQ W p s b w₁).trans ?_)
  ext q : 1
  change NativeCylindricalDiagonal.Fibre.compactInsertion _ (coordinates edge (w₁.map q)) =
    NativeCylindricalDiagonal.Fibre.compactInsertion _ ((endCompactStrip hQ p s 0 w).map q)
  rw [endCompactStrip_map]
  refine congrArg (NativeCylindricalDiagonal.Fibre.compactInsertion _)
    (congrArg (coordinates edge) ?_)
  exact congrArg (fun m : C(Square, Dart E → UnitSphere) ↦ m q)
    (stripTransport_map rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
      (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameStripHomeomorph hωF w))

theorem incomingFullStripHomeomorph_map_eq_insertMap (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) :
    (incomingFullStripHomeomorph hQ W p s he b i w).map =
      NativeCylindricalDiagonal.Fibre.insertMap
        (cobordismFixedPlanarParam (WB).incomingProfile
          (NativeCylindricalActualEnds.incomingParameter WB i))
        (endCompactStrip hQ p s i.succ w).map := by
  let w₁ : Strip (memberFinalData (Q := Q) p (endIndex edge s i.succ))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)
        (chordFinalFrameChord (Q.data p (endIndex edge s i.succ)) hωF x))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)
        (chordFinalFrameChord (Q.data p (endIndex edge s i.succ)) hωF y)) :=
    stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
      (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameStripHomeomorph hωF w)
  have hfull : incomingFullStripHomeomorph hQ W p s he b i w = incomingFinalStripHomeomorph hQ W p s he b i w₁ :=
    applyThree (chordFinalFrameStripHomeomorph hωF)
      (stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ))
      (incomingFinalStripHomeomorph hQ W p s he b i) w
  refine (congrArg Strip.map hfull).trans
    ((incomingFinalStripHomeomorph_map hQ W p s he b i w₁).trans ?_)
  ext q : 1
  change NativeCylindricalDiagonal.Fibre.compactInsertion _ (coordinates edge (w₁.map q)) =
    NativeCylindricalDiagonal.Fibre.compactInsertion _ ((endCompactStrip hQ p s i.succ w).map q)
  rw [endCompactStrip_map]
  refine congrArg (NativeCylindricalDiagonal.Fibre.compactInsertion _)
    (congrArg (coordinates edge) ?_)
  exact congrArg (fun m : C(Square, Dart E → UnitSphere) ↦ m q)
    (stripTransport_map rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
      (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameStripHomeomorph hωF w))

/-- Intrinsic certified compact round-frame index predicate for a compact-end strip `v` of
`endsCompactData edge (Q.data p) s k` over a constant planar fibre `c : ℂ`. Uses **only** the
compact end datum `endsCompactData edge (Q.data p) s k` (no `retainedData`, no parameter `b`,
no section selection `selection`). -/
def CompactEndRoundIndex (p : HilbertParameters) (s : Finset E) (k : Fin 3) (c : ℂ)
    {x y : HamiltonianChord (endsCompactData edge (Q.data p) s k) (range kLow) (range (kUp s k))}
    (v : Strip (endsCompactData edge (Q.data p) s k) x y) (n : ℤ) : Prop :=
  ∃ (K : CobordismFixedBoundaryAmbientFrame iK v.map)
    (h₀ : ∀ r, v.map (r, chordStart) ∈ range kLow)
    (h₁ : ∀ r, v.map (r, chordFinish) ∈ range (kUp s k))
    (Tc : CobordismFixedBoundaryCompactTube iK kLow (kUp s k) v.map K.matrix)
    (Dc : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s k) Tc 0
      (cobordismFixedBoundaryTracePlanes kLow (kUp s k) v.map K.frame h₀ h₁)),
    (∃ (F : CobordismFixedBoundaryAmbientFrame iM
        (NativeCylindricalDiagonal.Fibre.insertMap c v.map)),
      (∀ q z, F.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1), (K.frame q (z.1.2, z.2)).2)) ∧
      (∀ q z, F.matrix q z =
        ((z.1.1, (K.matrix q (z.1.2, z.2)).1), (K.matrix q (z.1.2, z.2)).2)) ∧
      Nonempty (MixedStageCobordismRelativeNativeRoundProfile RD F)) ∧
    Dc.linearization.IsFredholm ∧
    Dc.linearization.index = n

/-- Helper: `projC (insertMap c v) = v` definitionally. -/
private theorem compactCentre_insertMap (c : ℂ)
    (v : C(Square, (UnitSphere × UnitSphere) × (RD → UnitSphere))) :
    cobordismFixedBoundary_compactCentre RD (NativeCylindricalDiagonal.Fibre.insertMap c v) = v :=
  rfl

/-- Helper: `retainedFamily hQ W p s` carries the exact `ProductNearFibre` over every crossing `k`. -/
private theorem retained_productNearFibre (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) (k : Fin 3) :
    ProductNearFibre RD (retainedData hQ W p s b) (endsCompactData edge (Q.data p) s k)
      (selectedEndNeighborhood WB k) :=
  Correspondence.family_productNearFibre edge hR WB _ (endsCompactData edge (Q.data p) s)
    (retainedEndFamily (hQ := hQ) (W := W) p s) b k

/-- Generic same-fibre round-index existence and equality with `levelIndex` for any retained
profile (`k = 0` outgoing, or `k = i.succ` incoming when `edge ∉ s`). -/
private theorem retained_levelIndex_compactRoundIndex_core
    (p : HilbertParameters) (s : Finset E) (k : Fin 3) (hk : k = 1 → edge ∉ s)
    (b : HilbertParameters) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (y₀ m : ℝ) (hm : HasDerivAt profile m y₀) (hneg : m < 0)
    (hpt : cobordismFixedPlanarParam profile y₀ = nativeCylindricalSelectedEndPoint WB k)
    (hFinite : Finite (HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)))
    (hTrans : ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge P₀ hprofile x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod IV) IM (lowerEmbedding G φ edge P₀ hprofile) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IM
          (upperEmbedding edge hR s) y).range)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output)
    {vx vy : HamiltonianChord (endsCompactData edge (Q.data p) s k) (range kLow) (range (kUp s k))}
    (v : Strip (endsCompactData edge (Q.data p) s k) vx vy)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam profile y₀)
      v.map) :
    (∃ n : ℤ, CompactEndRoundIndex p s k (cobordismFixedPlanarParam profile y₀) v n) ∧
    ∀ {r η : ℝ}
      (sel : MixedStageCobordismRelativeUniformFamilySelection RD
        (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s)
        (retainedData hQ W p s b) r η)
      (n : ℤ),
      CompactEndRoundIndex p s k (cobordismFixedPlanarParam profile y₀) v n →
      levelIndex RD (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s) sel u = n := by
  have hZero : ∀ t z, (retainedData hQ W p s b).hamiltonian (t, z) = 0 :=
    retainedData_hamiltonian_zero hQ W s p b
  have hQzero : ∀ t z, (endsCompactData edge (Q.data p) s k).hamiltonian (t, z) = 0 :=
    fun _ _ ↦ rfl
  have hL₀ := lowerEmbedding_isLagrangian G φ edge P₀ hprofile
  have hL₁ := upperEmbedding_isLagrangian edge hR s
  have hK₁ : (SmoothTwoForm.IsNondegenerate.prod
      (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
        isSymplectic_sphereAreaForm.isNondegenerate)
      (sphereProductForm_isSymplectic RD).isNondegenerate).IsLagrangianEmbedding
      (nativeStageModel (endIndex edge s k).1) (kUp s k) := by
    simpa only [compactEndEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
      compactEndParam_isLagrangian edge hR hSmall (endIndex edge s k)
  have hZ := selectedEndNeighborhood_isOpen WB k
  have hcZ : cobordismFixedPlanarParam profile y₀ ∈ selectedEndNeighborhood WB k := by
    rw [hpt]; exact selectedEndPoint_mem_neighborhood WB k
  have hSplit := retained_productNearFibre hQ W p s b k
  have hUp : UpperOverCrossing RD (upperEmbedding edge hR s) (kUp s k)
      (cobordismFixedPlanarParam profile y₀) := by
    rw [hpt]; exact Correspondence.upperOverCrossing edge hR WB s k hk
  have h0m : (0 : ℝ) < -Real.arctan m := by
    have : Real.arctan m < 0 := by
      simpa only [Real.arctan_zero] using Real.arctan_strictMono hneg
    linarith
  have hvC : v.map = cobordismFixedBoundary_compactCentre RD u.map := by
    rw [huv]; rfl
  constructor
  · -- Existence via `exists_mixedStageCobordismRelativeUniformProductLabelSections` + companion at `0`
    obtain ⟨r, -, η, -, -, hFam⟩ :=
      exists_mixedStageCobordismRelativeUniformProductLabelSections RD
        (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s)
        hL₀ hL₁ hZero hFinite (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm))
    obtain ⟨PFam, K, hFK, hMK⟩ := hFam u
    obtain ⟨hc₀, hc₁, Tc, Dc, -, -, -⟩ :=
      Compact.exists_compactCompanion RD u (endsCompactData edge (Q.data p) s k) hQzero
        kLow (kUp s k) v hvC PFam.frame K hMK PFam.tube PFam.reference 0 le_rfl
    have hEq := sameFibre_section_index_eq RD hZero hQzero hprofile y₀ m hm hneg hZ hcZ hSplit
      kLow (upperEmbedding edge hR s) (kUp s k) hL₁ hK₁ hUp
      (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s)
      u v huv PFam.frame K hFK hMK PFam.tube Tc le_rfl h0m _ _ hc₀ hc₁ PFam.reference Dc
    have hDcFred : Dc.linearization.IsFredholm := hEq.1.mp PFam.referenceFredholm
    have hPack : ∀ (um : C(Square, CobordismFixedBoundaryAmbient (RD → UnitSphere)))
        (hum : um = NativeCylindricalDiagonal.Fibre.insertMap
          (cobordismFixedPlanarParam profile y₀) v.map)
        (F' : CobordismFixedBoundaryAmbientFrame iM um)
        (PF' : MixedStageCobordismRelativeNativeRoundProfile RD F')
        (K' : CobordismFixedBoundaryAmbientFrame iK (cobordismFixedBoundary_compactCentre RD um))
        (hFK' : ∀ q x, F'.frame q x = ((x.1.1, (K'.frame q (x.1.2, x.2)).1),
          (K'.frame q (x.1.2, x.2)).2))
        (hMK' : ∀ q x, F'.matrix q x = ((x.1.1, (K'.matrix q (x.1.2, x.2)).1),
          (K'.matrix q (x.1.2, x.2)).2))
        (hc₀' : ∀ r, cobordismFixedBoundary_compactCentre RD um (r, chordStart) ∈ range kLow)
        (hc₁' : ∀ r, cobordismFixedBoundary_compactCentre RD um (r, chordFinish) ∈ range (kUp s k))
        (Tc' : CobordismFixedBoundaryCompactTube iK kLow (kUp s k)
          (cobordismFixedBoundary_compactCentre RD um) K'.matrix)
        (Dc' : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s k) Tc' 0
          (cobordismFixedBoundaryTracePlanes kLow (kUp s k)
            (cobordismFixedBoundary_compactCentre RD um) K'.frame hc₀' hc₁')),
        Dc'.linearization.IsFredholm →
          CompactEndRoundIndex p s k (cobordismFixedPlanarParam profile y₀) v
            Dc'.linearization.index := by
      rintro _ rfl F' PF' K' hFK' hMK' hc₀' hc₁' Tc' Dc' hFred'
      exact ⟨K', hc₀', hc₁', Tc', Dc', ⟨F', hFK', hMK', ⟨PF'⟩⟩, hFred', rfl⟩
    exact ⟨Dc.linearization.index,
      hPack u.map huv PFam.frame PFam.profile K hFK hMK hc₀ hc₁ Tc Dc hDcFred⟩
  · -- Equality with `levelIndex sel u` for EVERY selection and EVERY witness `(K, Tc, Dc, F, PF)`
    intro r η sel n hIdx
    obtain ⟨K, hc₀, hc₁, Tc, Dc, ⟨F, hFK, hMK, ⟨PF⟩⟩, -, hDn⟩ := hIdx
    obtain ⟨B, hB⟩ := Compact.features_bound_of_section Dc
    -- Lift `F` along `huv.symm` to a frame on `u.map`
    have hLift : ∀ (u' : C(Square, CobordismFixedBoundaryAmbient (RD → UnitSphere)))
        (hu' : u' = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam profile y₀)
          v.map),
        ∃ (Fu : CobordismFixedBoundaryAmbientFrame iM u'),
          (∀ q z, Fu.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1),
            (K.frame q (z.1.2, z.2)).2)) ∧
          (∀ q z, Fu.matrix q z = ((z.1.1, (K.matrix q (z.1.2, z.2)).1),
            (K.matrix q (z.1.2, z.2)).2)) ∧
          Nonempty (MixedStageCobordismRelativeNativeRoundProfile RD Fu) := by
      rintro _ rfl
      exact ⟨F, hFK, hMK, ⟨PF⟩⟩
    obtain ⟨Fu, hFuK, hMuK, ⟨PFu⟩⟩ := hLift u.map huv
    obtain ⟨B', hBu⟩ := fullFeatures_bound_of_compact RD (cobordismFixedPlanarParam profile y₀)
      v.map v.smooth u.map huv Fu K hMuK hB
    have hU₀ : ∀ s', u.map (s', chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprofile) :=
      fun s' ↦ (lowerEmbedding_range G φ edge P₀ hprofile).symm ▸ u.atLower s'
    have hU₁ : ∀ s', u.map (s', chordFinish) ∈ range (upperEmbedding edge hR s) :=
      fun s' ↦ (upperEmbedding_range edge hR s).symm ▸ u.atUpper s'
    obtain ⟨Tu⟩ := exists_cobordismFixedBoundary_compactNativeTube iM
      (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s) u.map
      Fu.matrix Fu.frame Fu.matrix_eq hU₀ hU₁
    obtain ⟨Cu⟩ := exists_cobordismFixedBoundary_actualSpatialSection u hZero Fu Tu hU₀ hU₁
      B' hBu 0 le_rfl
    -- Step (A) = (B): `levelIndex sel u = Cu.linearization.index`
    obtain ⟨CSec, hCSec₀, hCSec₁⟩ := exists_nativeSections G φ edge hR P₀ hprofile s
    have hPL : range kLow = C₀ := movedLower_range_eq_C₀
    have hQL : range (remainingEmbedding edge s) = Rest s := remaining_range_eq_Rest s
    have hAB : levelIndex RD (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s) sel u =
        Cu.linearization.index := by
      -- Transport `CSec` along `hPL`, `hQL`
      have key : ∀ (P' : Set ((UnitSphere × UnitSphere) × (RD → UnitSphere)))
          (Q' : Set (RD → UnitSphere)) (hP' : range kLow = P')
          (hQ' : range (remainingEmbedding edge s) = Q')
          (hj₀' : range (lowerEmbedding G φ edge P₀ hprofile) =
            cobordismFixedBoundaryLower profile P')
          (hj₁' : range (upperEmbedding edge hR s) = cobordismFixedBoundaryUpper hR Q')
          (sel' : MixedStageCobordismRelativeUniformFamilySelection RD
            (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s) hj₀' hj₁'
            (retainedData hQ W p s b) r η)
          {i' o' : HamiltonianChord (retainedData hQ W p s b)
            (cobordismFixedBoundaryLower profile P') (cobordismFixedBoundaryUpper hR Q')}
          (u' : Strip (retainedData hQ W p s b) i' o')
          (Fu' : CobordismFixedBoundaryAmbientFrame iM u'.map)
          (hU₀' : ∀ s', u'.map (s', chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprofile))
          (hU₁' : ∀ s', u'.map (s', chordFinish) ∈ range (upperEmbedding edge hR s))
          {Tu' : CobordismFixedBoundaryCompactTube iM (lowerEmbedding G φ edge P₀ hprofile)
            (upperEmbedding edge hR s) u'.map Fu'.matrix}
          (Cu' : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) Tu' 0
            (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprofile)
              (upperEmbedding edge hR s) u'.map Fu'.frame hU₀' hU₁'))
          (PFu' : MixedStageCobordismRelativeNativeRoundProfile RD Fu'),
          levelIndex RD (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
            hj₀' hj₁' sel' u' = Cu'.linearization.index := by
        rintro _ _ rfl rfl hj₀' hj₁' sel' i' o' u' Fu' hU₀' hU₁' Tu' Cu' PFu'
        exact levelIndex_eq_zeroWeight_section_index RD
          (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
          hR profile (range kLow) (range (remainingEmbedding edge s)) hj₀' hj₁'
          CSec hCSec₀ hCSec₁ hZero hL₀ hL₁ (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm))
          sel' u' Fu' hU₀' hU₁' Cu' PFu'
      exact key C₀ (Rest s) hPL hQL (lowerEmbedding_range G φ edge P₀ hprofile)
        (upperEmbedding_range edge hR s) sel u Fu hU₀ hU₁ Cu PFu
    -- Step (B) = (C): `Cu.linearization.index = Dc.linearization.index`
    have hCuFred : Cu.linearization.IsFredholm := by
      -- Since `PFu` is a `NativeRoundProfile`, zero-weight round comparison gives `IsFredholm`
      let g (d : Bool) := if d then input else output
      have hMid (d : Bool) : u.map (ite (d = true) chordFinish chordStart, stripTransportMidpoint) =
          (g d).val chordStart := by
        cases d
        · exact (u.atOutput _).trans
            (Native.Gluing.chord_constant_of_zeroHamiltonian _ hZero output _)
        · exact (u.atInput _).trans
            (Native.Gluing.chord_constant_of_zeroHamiltonian _ hZero input _)
      have hp₀Ex (d : Bool) : ∃ x, lowerEmbedding G φ edge P₀ hprofile x = (g d).val chordStart :=
        Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq
          (lowerEmbedding G φ edge P₀ hprofile : _ → _)
          (lowerEmbedding_range G φ edge P₀ hprofile) (g d).property.1)
      have hp₁Ex (d : Bool) : ∃ y, upperEmbedding edge hR s y = (g d).val chordStart := by
        obtain ⟨y, hy⟩ := Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq
          (upperEmbedding edge hR s : _ → _)
          (upperEmbedding_range edge hR s) (g d).property.2.1)
        exact ⟨y, hy.trans (Native.Gluing.chord_constant_of_zeroHamiltonian _ hZero (g d)
          chordFinish)⟩
      choose p₀ hp₀ using hp₀Ex
      choose p₁ hp₁ using hp₁Ex
      exact (mixedStageCobordismRelativeActualZeroWeightIndex_eq_round RD
        (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s) u hZero Fu PFu
        (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
          (sphereProductForm_isSymplectic RD)).isNondegenerate
        hL₀ hL₁ hU₀ hU₁ Cu p₀ p₁ (fun d ↦ (hp₀ d).trans (hMid d).symm)
        (fun d ↦ (hp₁ d).trans (hMid d).symm)
        (fun d ↦ (hTrans (p₀ d) (p₁ d) ((hp₀ d).trans (hp₁ d).symm)).disjoint)).1
    have hBC : ∀ (vc : C(Square, (UnitSphere × UnitSphere) × (RD → UnitSphere)))
        (hvc : vc = cobordismFixedBoundary_compactCentre RD u.map)
        (Kc : CobordismFixedBoundaryAmbientFrame iK vc)
        (hF' : ∀ q z, Fu.frame q z = ((z.1.1, (Kc.frame q (z.1.2, z.2)).1),
          (Kc.frame q (z.1.2, z.2)).2))
        (hM' : ∀ q z, Fu.matrix q z = ((z.1.1, (Kc.matrix q (z.1.2, z.2)).1),
          (Kc.matrix q (z.1.2, z.2)).2))
        (hc₀' : ∀ r, vc (r, chordStart) ∈ range kLow)
        (hc₁' : ∀ r, vc (r, chordFinish) ∈ range (kUp s k))
        (Tc' : CobordismFixedBoundaryCompactTube iK kLow (kUp s k) vc Kc.matrix)
        (Dc' : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s k) Tc' 0
          (cobordismFixedBoundaryTracePlanes kLow (kUp s k) vc Kc.frame hc₀' hc₁')),
        Cu.linearization.index = Dc'.linearization.index := by
      rintro _ rfl Kc hF' hM' hc₀' hc₁' Tc' Dc'
      exact (sameFibre_section_index_eq RD hZero hQzero hprofile y₀ m hm hneg hZ hcZ hSplit
        kLow (upperEmbedding edge hR s) (kUp s k) hL₁ hK₁ hUp
        (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s)
        u v huv Fu Kc hF' hM' Tu Tc' le_rfl h0m hU₀ hU₁ hc₀' hc₁' Cu Dc').2.2 hCuFred
    rw [hAB, hBC v.map hvC K hFuK hMuK hc₀ hc₁ Tc Dc, hDn]

/-- Existence and selection/parameter equality of `CompactEndRoundIndex` on every outgoing strip. -/
theorem outgoing_compactEndRoundIndex_spec (p : HilbertParameters) (s : Finset E)
    {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) :
    (∃ n : ℤ, CompactEndRoundIndex p s 0
      (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
      (endCompactStrip hQ p s 0 w) n) ∧
    ∀ (b : HilbertParameters) {r η : ℝ}
      (sel : MixedStageCobordismRelativeUniformFamilySelection RD outLow (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
      (n : ℤ),
      CompactEndRoundIndex p s 0
        (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
        (endCompactStrip hQ p s 0 w) n →
      levelIndex RD outLow (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
        (upperEmbedding_range edge hR s) sel (outgoingFullStripHomeomorph hQ W p s b w) = n := by
  have hcore (b : HilbertParameters) :=
    retained_levelIndex_compactRoundIndex_core hQ W p s 0 (fun h ↦ absurd h (by decide)) b
      (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
      (WB).outgoingCrossing (deriv (WB).outgoingProfile (WB).outgoingCrossing)
      ((NativeCylindricalDiagonal.outgoingProfile_differentiable WB) _).hasDerivAt
      (WB).crossing_derivatives_neg.1 rfl
      ((outgoingFullChordEquiv hQ W p s b).finite_iff.mp
        (member_endChords_finite hQ p (endIndex edge s 0)))
      (fun a' b' hab ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s a' b' hab)
      (outgoingFullStripHomeomorph hQ W p s b w) (endCompactStrip hQ p s 0 w)
      (outgoingFullStripHomeomorph_map_eq_insertMap hQ W p s b w)
  exact ⟨(hcore 0).1, fun b _ _ sel n hn ↦ (hcore b).2 sel n hn⟩

/-- Intrinsic compact-end round index of an outgoing isolated-end strip `w` of
`Q.data p (insert edge s, true)`. Independent of `b`, `selection`, `(r, η)`, and the choice of
certified compact round frame `K`, tube `Tc`, and zero-weight compact section `Dc`. -/
def outgoingEndRoundIndex (p : HilbertParameters) (s : Finset E)
    {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) : ℤ :=
  (outgoing_compactEndRoundIndex_spec hQ W p s w).1.choose

/-- `outgoingEndRoundIndex` satisfies `CompactEndRoundIndex`. -/
theorem outgoingEndRoundIndex_isCompactRoundIndex (p : HilbertParameters) (s : Finset E)
    {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) :
    CompactEndRoundIndex p s 0
      (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
      (endCompactStrip hQ p s 0 w) (outgoingEndRoundIndex hQ W p s w) :=
  (outgoing_compactEndRoundIndex_spec hQ W p s w).1.choose_spec

/-- Uniqueness / frame-independence: every certified compact round-frame index of
`endCompactStrip hQ p s 0 w` equals `outgoingEndRoundIndex hQ W p s w`. -/
theorem outgoingEndRoundIndex_unique (p : HilbertParameters) (s : Finset E)
    {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) {n : ℤ}
    (hn : CompactEndRoundIndex p s 0
      (cobordismFixedPlanarParam (WB).outgoingProfile (WB).outgoingCrossing)
      (endCompactStrip hQ p s 0 w) n) :
    n = outgoingEndRoundIndex hQ W p s w := by
  obtain ⟨r, -, η, -, -, hFam⟩ :=
    exists_mixedStageCobordismRelativeUniformProductLabelSections RD
      outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s)
      (lowerEmbedding_isLagrangian G φ edge P₀ _)
      (upperEmbedding_isLagrangian edge hR s)
      (retainedData_hamiltonian_zero hQ W s p 0)
      ((outgoingFullChordEquiv hQ W p s 0).finite_iff.mp
        (member_endChords_finite hQ p (endIndex edge s 0)))
      (fun _ x' y' hx hy ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s x' y' (hx.trans hy.symm))
  let sel : MixedStageCobordismRelativeUniformFamilySelection RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s 0) r η :=
    fun {_ _} u ↦ (hFam u).choose
  have h1 := (outgoing_compactEndRoundIndex_spec hQ W p s w).2 0 sel n hn
  have h2 := (outgoing_compactEndRoundIndex_spec hQ W p s w).2 0 sel _
    (outgoingEndRoundIndex_isCompactRoundIndex hQ W p s w)
  exact h1.symm.trans h2

/-- **`(A) = (B) = (C)` (outgoing):** for EVERY parameter `b`, EVERY window `(r, η)`, EVERY
selection `sel`, and EVERY strip `w` of `Q.data p (insert edge s, true)`, the cylindrical
`levelIndex` of `outgoingFullStripHomeomorph w` equals the intrinsic `outgoingEndRoundIndex w`. -/
theorem outgoing_levelIndex_eq_endRoundIndex (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) :
    levelIndex RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel (outgoingFullStripHomeomorph hQ W p s b w) =
      outgoingEndRoundIndex hQ W p s w :=
  (outgoing_compactEndRoundIndex_spec hQ W p s w).2 b sel _
    (outgoingEndRoundIndex_isCompactRoundIndex hQ W p s w)

/-- The intrinsic index-one translation quotient on the outgoing isolated end
`Q.data p (insert edge s, true)` (independent of `b` and `selection`). -/
def outgoingEndIndexOneQuotient (p : HilbertParameters) (s : Finset E)
    (x y : EndC p s 0) : Set (StripModuli x y) :=
  {q | ∃ (w : Strip (Q.data p (endIndex edge s 0)) x y) (hw : w.Nonstationary),
    outgoingEndRoundIndex hQ W p s w = 1 ∧
      stripPoint (Q.data p (endIndex edge s 0)) x y ⟨w, hw⟩ = q}

private theorem compactInsertion_injective (c : ℂ) :
    Injective (NativeCylindricalDiagonal.Fibre.compactInsertion
      (N := RD → UnitSphere) c) := by
  intro a b h
  have h1 : a.1 = b.1 := congrArg (fun z ↦ z.1.2) h
  have h2 : a.2 = b.2 := congrArg (fun z ↦ z.2) h
  exact Prod.ext h1 h2

theorem outgoingFullStripHomeomorph_nonstationary_iff (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y) :
    (outgoingFullStripHomeomorph hQ W p s b w).Nonstationary ↔ w.Nonstationary := by
  unfold Strip.Nonstationary
  refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ exists_congr fun t ↦ not_congr ?_
  rw [outgoingFullStripHomeomorph_map_eq_insertMap]
  change NativeCylindricalDiagonal.Fibre.compactInsertion _ ((endCompactStrip hQ p s 0 w).map _) =
      NativeCylindricalDiagonal.Fibre.compactInsertion _ ((endCompactStrip hQ p s 0 w).map _) ↔ _
  rw [(compactInsertion_injective (edge := edge) _).eq_iff,
    endCompactStrip_map, endCompactStrip_map, (injective_coordinates edge).eq_iff]
  exact (chordFlow_injective (Q.data p (endIndex edge s 0)) (hωF).isNondegenerate t.val 1).eq_iff

theorem outgoingFullModuliHomeomorph_stripPoint (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) {x y : EndC p s 0} (w : Strip (Q.data p (endIndex edge s 0)) x y)
    (hw : w.Nonstationary) :
    outgoingFullModuliHomeomorph hQ W p s b
        (stripPoint (Q.data p (endIndex edge s 0)) x y ⟨w, hw⟩) =
      stripPoint (retainedData hQ W p s b)
        (outgoingFullChordEquiv hQ W p s b x) (outgoingFullChordEquiv hQ W p s b y)
        ⟨outgoingFullStripHomeomorph hQ W p s b w,
          (outgoingFullStripHomeomorph_nonstationary_iff hQ W p s b w).mpr hw⟩ := by
  have hw₁ : (stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
      (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameStrip hωF w)).Nonstationary := by
    obtain ⟨s₁, s₂, t, hne⟩ := (chordFinalFrameStrip_nonstationary_iff hωF w).mpr hw
    refine ⟨s₁, s₂, t, fun heq ↦ hne ?_⟩
    have hm := stripTransport_map rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
      (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameStrip hωF w)
    rw [hm] at heq
    exact heq
  let w₁ : {u : Strip (memberFinalData (Q := Q) p (endIndex edge s 0))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)
        (chordFinalFrameChord (Q.data p (endIndex edge s 0)) hωF x))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)
        (chordFinalFrameChord (Q.data p (endIndex edge s 0)) hωF y)) // u.Nonstationary} :=
    ⟨stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
      (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameStrip hωF w), hw₁⟩
  have hstep1 :
      moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0)
        (chordFinalFrameModuliHomeomorph hωF
          (Quotient.mk (stripTranslation x y) ⟨w, hw⟩)) =
        Quotient.mk (stripTranslation _ _) w₁ :=
    (congrArg (moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0))
      (chordFinalFrameModuliHomeomorph_mk hωF ⟨w, hw⟩)).trans
      (moduliTransport_mk rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0) (chordFinalFrameStrip hωF w)
        ((chordFinalFrameStrip_nonstationary_iff hωF w).mpr hw))
  have hfull : outgoingFullStripHomeomorph hQ W p s b w = outgoingFinalStripHomeomorph hQ W p s b w₁.val :=
    applyThree (chordFinalFrameStripHomeomorph hωF)
      (stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s 0))
        (endUpperSupport_eq_originalUpper s 0))
      (outgoingFinalStripHomeomorph hQ W p s b) w
  have hns := (outgoingFullStripHomeomorph_nonstationary_iff hQ W p s b w).mpr hw
  rw [hfull] at hns
  have hstep2 :
      outgoingFinalModuliHomeomorph hQ W p s b (Quotient.mk (stripTranslation _ _) w₁) =
        Quotient.mk (stripTranslation _ _)
          ⟨outgoingFinalStripHomeomorph hQ W p s b w₁.val,
            hns⟩ := by
    dsimp only [outgoingFinalModuliHomeomorph, Homeomorph.trans_apply]
    rw [moduliEndpointTransport_mk, NativeCylindricalGraph.moduliHomeomorph_symm_mk,
      moduliTransport_mk]
    exact rfl
  refine ((congrArg (outgoingFinalModuliHomeomorph hQ W p s b) hstep1).trans hstep2).trans ?_
  apply congrArg (Quotient.mk _)
  exact Subtype.ext hfull.symm

/-- **Exact outgoing `indexOneQuotient` predicate match (discharges `hP` with zero hypotheses):**
a moduli class `q` lies in the intrinsic outgoing end index-one quotient iff its image under
`outgoingFullModuliHomeomorph` lies in the cylindrical `indexOneQuotient` of `sel`. -/
theorem outgoingFullModuli_indexOneQuotient_iff (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    {x y : EndC p s 0} (q : StripModuli x y) :
    q ∈ outgoingEndIndexOneQuotient hQ W p s x y ↔
      outgoingFullModuliHomeomorph hQ W p s b q ∈
        indexOneQuotient RD outLow (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
          (upperEmbedding_range edge hR s) sel
          (outgoingFullChordEquiv hQ W p s b x) (outgoingFullChordEquiv hQ W p s b y) := by
  constructor
  · rintro ⟨w, hw, hidx, rfl⟩
    refine ⟨outgoingFullStripHomeomorph hQ W p s b w,
      (outgoingFullStripHomeomorph_nonstationary_iff hQ W p s b w).mpr hw, ?_, ?_⟩
    · rw [outgoing_levelIndex_eq_endRoundIndex, hidx]
    · exact (outgoingFullModuliHomeomorph_stripPoint hQ W p s b w hw).symm
  · rintro ⟨u, hu, hidx, hq⟩
    let w := (outgoingFullStripHomeomorph hQ W p s b).symm u
    have hwu : outgoingFullStripHomeomorph hQ W p s b w = u :=
      (outgoingFullStripHomeomorph hQ W p s b).apply_symm_apply u
    have hw : w.Nonstationary :=
      (outgoingFullStripHomeomorph_nonstationary_iff hQ W p s b w).mp (hwu.symm ▸ hu)
    refine ⟨w, hw, ?_, ?_⟩
    · rw [← outgoing_levelIndex_eq_endRoundIndex hQ W p s b sel w, hwu, hidx]
    · apply (outgoingFullModuliHomeomorph hQ W p s b).injective
      rw [outgoingFullModuliHomeomorph_stripPoint hQ W p s b w hw, ← hq]
      congr 1
      exact Subtype.ext hwu

/-- Existence and selection/parameter equality of `CompactEndRoundIndex` on every incoming
diagonal strip (`i = 0`: torus `(s, false)`; `i = 1`: antidiagonal `(insert edge s, false)`,
for every proper stage `edge ∉ s`, including `s = ∅`). -/
theorem incoming_compactEndRoundIndex_spec (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) :
    (∃ n : ℤ, CompactEndRoundIndex p s i.succ
      (cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i))
      (endCompactStrip hQ p s i.succ w) n) ∧
    ∀ (b : HilbertParameters) {r η : ℝ}
      (sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
      (n : ℤ),
      CompactEndRoundIndex p s i.succ
        (cobordismFixedPlanarParam (WB).incomingProfile
          (NativeCylindricalActualEnds.incomingParameter WB i))
        (endCompactStrip hQ p s i.succ w) n →
      levelIndex RD inLow (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
        (upperEmbedding_range edge hR s) sel
        (incomingFullStripHomeomorph hQ W p s he b i w) = n := by
  have hneg : deriv (WB).incomingProfile
      (NativeCylindricalActualEnds.incomingParameter WB i) < 0 := by
    fin_cases i
    · exact (WB).crossing_derivatives_neg.2.1
    · exact (WB).crossing_derivatives_neg.2.2
  have hpt : cobordismFixedPlanarParam (WB).incomingProfile
      (NativeCylindricalActualEnds.incomingParameter WB i) =
      nativeCylindricalSelectedEndPoint WB i.succ := by
    fin_cases i <;> rfl
  have hFinSum : Finite (HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
        (edgeStage (insert edge s)) ⊕
      HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)) := by
    have _ : Finite (HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
        (edgeStage (insert edge s))) := member_endChords_finite hQ p (insert edge s, false)
    have _ : Finite (HamiltonianChord (Q.data p (s, false)) G.vertexConstraint
        (edgeStage s)) := member_endChords_finite hQ p (s, false)
    infer_instance
  have hcore (b : HilbertParameters) :=
    retained_levelIndex_compactRoundIndex_core hQ W p s i.succ (fun _ ↦ he) b
      (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
      (NativeCylindricalActualEnds.incomingParameter WB i)
      (deriv (WB).incomingProfile (NativeCylindricalActualEnds.incomingParameter WB i))
      ((NativeCylindricalDiagonal.incomingProfile_differentiable WB) _).hasDerivAt
      hneg hpt
      ((incomingChordSumEquiv hQ W p s he b).finite_iff.mp hFinSum)
      (fun a' b' hab ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s he a' b' hab)
      (incomingFullStripHomeomorph hQ W p s he b i w) (endCompactStrip hQ p s i.succ w)
      (incomingFullStripHomeomorph_map_eq_insertMap hQ W p s he b i w)
  exact ⟨(hcore 0).1, fun b _ _ sel n hn ↦ (hcore b).2 sel n hn⟩

/-- Intrinsic compact-end round index of an incoming isolated-end strip `w` of
`Q.data p (endIndex edge s i.succ)` (`i = 0` torus `(s, false)`, `i = 1` antidiagonal
`(insert edge s, false)`). Independent of `b`, `selection`, `(r, η)`, and compact round frame. -/
def incomingEndRoundIndex (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) : ℤ :=
  (incoming_compactEndRoundIndex_spec hQ W p s he i w).1.choose

/-- `incomingEndRoundIndex` satisfies `CompactEndRoundIndex`. -/
theorem incomingEndRoundIndex_isCompactRoundIndex (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) :
    CompactEndRoundIndex p s i.succ
      (cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i))
      (endCompactStrip hQ p s i.succ w) (incomingEndRoundIndex hQ W p s he i w) :=
  (incoming_compactEndRoundIndex_spec hQ W p s he i w).1.choose_spec

/-- Uniqueness / frame-independence for `incomingEndRoundIndex`. -/
theorem incomingEndRoundIndex_unique (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) {n : ℤ}
    (hn : CompactEndRoundIndex p s i.succ
      (cobordismFixedPlanarParam (WB).incomingProfile
        (NativeCylindricalActualEnds.incomingParameter WB i))
      (endCompactStrip hQ p s i.succ w) n) :
    n = incomingEndRoundIndex hQ W p s he i w := by
  have hFinSum : Finite (HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
        (edgeStage (insert edge s)) ⊕
      HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)) := by
    have _ : Finite (HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
        (edgeStage (insert edge s))) := member_endChords_finite hQ p (insert edge s, false)
    have _ : Finite (HamiltonianChord (Q.data p (s, false)) G.vertexConstraint
        (edgeStage s)) := member_endChords_finite hQ p (s, false)
    infer_instance
  obtain ⟨r, -, η, -, -, hFam⟩ :=
    exists_mixedStageCobordismRelativeUniformProductLabelSections RD
      inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s)
      (lowerEmbedding_isLagrangian G φ edge P₀ _)
      (upperEmbedding_isLagrangian edge hR s)
      (retainedData_hamiltonian_zero hQ W s p 0)
      ((incomingChordSumEquiv hQ W p s he 0).finite_iff.mp hFinSum)
      (fun _ x' y' hx hy ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
        (retained_seed_endpoints hQ) s he x' y' (hx.trans hy.symm))
  let sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s 0) r η :=
    fun {_ _} u ↦ (hFam u).choose
  have h1 := (incoming_compactEndRoundIndex_spec hQ W p s he i w).2 0 sel n hn
  have h2 := (incoming_compactEndRoundIndex_spec hQ W p s he i w).2 0 sel _
    (incomingEndRoundIndex_isCompactRoundIndex hQ W p s he i w)
  exact h1.symm.trans h2

/-- **`(A) = (B) = (C)` (incoming):** for EVERY `edge ∉ s`, `i : Fin 2`, parameter `b`, window
`(r, η)`, selection `sel`, and strip `w` of `Q.data p (endIndex edge s i.succ)`, the cylindrical
`levelIndex` of `incomingFullStripHomeomorph i w` equals `incomingEndRoundIndex i w`. -/
theorem incoming_levelIndex_eq_endRoundIndex (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) :
    levelIndex RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel (incomingFullStripHomeomorph hQ W p s he b i w) =
      incomingEndRoundIndex hQ W p s he i w :=
  (incoming_compactEndRoundIndex_spec hQ W p s he i w).2 b sel _
    (incomingEndRoundIndex_isCompactRoundIndex hQ W p s he i w)

/-- Intrinsic index-one translation quotient on the incoming isolated end
`Q.data p (endIndex edge s i.succ)` (independent of `b` and `selection`). -/
def incomingEndIndexOneQuotient (p : HilbertParameters) (s : Finset E) (he : edge ∉ s)
    (i : Fin 2) (x y : EndC p s i.succ) : Set (StripModuli x y) :=
  {q | ∃ (w : Strip (Q.data p (endIndex edge s i.succ)) x y) (hw : w.Nonstationary),
    incomingEndRoundIndex hQ W p s he i w = 1 ∧
      stripPoint (Q.data p (endIndex edge s i.succ)) x y ⟨w, hw⟩ = q}

theorem incomingFullStripHomeomorph_nonstationary_iff (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y) :
    (incomingFullStripHomeomorph hQ W p s he b i w).Nonstationary ↔ w.Nonstationary := by
  unfold Strip.Nonstationary
  refine exists_congr fun s₁ ↦ exists_congr fun s₂ ↦ exists_congr fun t ↦ not_congr ?_
  rw [incomingFullStripHomeomorph_map_eq_insertMap]
  change NativeCylindricalDiagonal.Fibre.compactInsertion _
      ((endCompactStrip hQ p s i.succ w).map _) =
    NativeCylindricalDiagonal.Fibre.compactInsertion _
      ((endCompactStrip hQ p s i.succ w).map _) ↔ _
  rw [(compactInsertion_injective (edge := edge) _).eq_iff,
    endCompactStrip_map, endCompactStrip_map, (injective_coordinates edge).eq_iff]
  exact (chordFlow_injective (Q.data p (endIndex edge s i.succ)) (hωF).isNondegenerate t.val 1).eq_iff

theorem incomingFullModuliHomeomorph_stripPoint (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {x y : EndC p s i.succ} (w : Strip (Q.data p (endIndex edge s i.succ)) x y)
    (hw : w.Nonstationary) :
    incomingFullModuliHomeomorph hQ W p s he b i
        (stripPoint (Q.data p (endIndex edge s i.succ)) x y ⟨w, hw⟩) =
      stripPoint (retainedData hQ W p s b)
        (incomingFullChord hQ W p s he b i x) (incomingFullChord hQ W p s he b i y)
        ⟨incomingFullStripHomeomorph hQ W p s he b i w,
          (incomingFullStripHomeomorph_nonstationary_iff hQ W p s he b i w).mpr hw⟩ := by
  have hw₁ : (stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
      (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameStrip hωF w)).Nonstationary := by
    obtain ⟨s₁, s₂, t, hne⟩ := (chordFinalFrameStrip_nonstationary_iff hωF w).mpr hw
    refine ⟨s₁, s₂, t, fun heq ↦ hne ?_⟩
    have hm := stripTransport_map rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
      (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameStrip hωF w)
    rw [hm] at heq
    exact heq
  let w₁ : {u : Strip (memberFinalData (Q := Q) p (endIndex edge s i.succ))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)
        (chordFinalFrameChord (Q.data p (endIndex edge s i.succ)) hωF x))
      (chordTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)
        (chordFinalFrameChord (Q.data p (endIndex edge s i.succ)) hωF y)) // u.Nonstationary} :=
    ⟨stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
      (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameStrip hωF w), hw₁⟩
  have hstep1 :
      moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ)
        (chordFinalFrameModuliHomeomorph hωF
          (Quotient.mk (stripTranslation x y) ⟨w, hw⟩)) =
        Quotient.mk (stripTranslation _ _) w₁ :=
    (congrArg (moduliTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ))
      (chordFinalFrameModuliHomeomorph_mk hωF ⟨w, hw⟩)).trans
      (moduliTransport_mk rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ) (chordFinalFrameStrip hωF w)
        ((chordFinalFrameStrip_nonstationary_iff hωF w).mpr hw))
  have hfull : incomingFullStripHomeomorph hQ W p s he b i w = incomingFinalStripHomeomorph hQ W p s he b i w₁.val :=
    applyThree (chordFinalFrameStripHomeomorph hωF)
      (stripTransport rfl (member_chordFinalLower_eq hQ p (endIndex edge s i.succ))
        (endUpperSupport_eq_originalUpper s i.succ))
      (incomingFinalStripHomeomorph hQ W p s he b i) w
  have hns := (incomingFullStripHomeomorph_nonstationary_iff hQ W p s he b i w).mpr hw
  rw [hfull] at hns
  have hstep2 :
      incomingFinalModuliHomeomorph hQ W p s he b i (Quotient.mk (stripTranslation _ _) w₁) =
        Quotient.mk (stripTranslation _ _)
          ⟨incomingFinalStripHomeomorph hQ W p s he b i w₁.val,
            hns⟩ := by
    dsimp only [incomingFinalModuliHomeomorph, Homeomorph.trans_apply]
    rw [moduliEndpointTransport_mk, NativeCylindricalGraph.moduliHomeomorph_symm_mk,
      moduliTransport_mk]
    exact rfl
  refine ((congrArg (incomingFinalModuliHomeomorph hQ W p s he b i) hstep1).trans hstep2).trans ?_
  apply congrArg (Quotient.mk _)
  exact Subtype.ext hfull.symm

/-- **Exact incoming `indexOneQuotient` predicate match (discharges `hP` with zero hypotheses):**
for `i = 0` (torus `(s, false)`) and `i = 1` (antidiagonal `(insert edge s, false)`), `edge ∉ s`. -/
theorem incomingFullModuli_indexOneQuotient_iff (p : HilbertParameters) (s : Finset E)
    (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    {x y : EndC p s i.succ} (q : StripModuli x y) :
    q ∈ incomingEndIndexOneQuotient hQ W p s he i x y ↔
      incomingFullModuliHomeomorph hQ W p s he b i q ∈
        indexOneQuotient RD inLow (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
          (upperEmbedding_range edge hR s) sel
          (incomingFullChord hQ W p s he b i x) (incomingFullChord hQ W p s he b i y) := by
  constructor
  · rintro ⟨w, hw, hidx, rfl⟩
    refine ⟨incomingFullStripHomeomorph hQ W p s he b i w,
      (incomingFullStripHomeomorph_nonstationary_iff hQ W p s he b i w).mpr hw, ?_, ?_⟩
    · rw [incoming_levelIndex_eq_endRoundIndex, hidx]
    · exact (incomingFullModuliHomeomorph_stripPoint hQ W p s he b i w hw).symm
  · rintro ⟨u, hu, hidx, hq⟩
    let w := (incomingFullStripHomeomorph hQ W p s he b i).symm u
    have hwu : incomingFullStripHomeomorph hQ W p s he b i w = u :=
      (incomingFullStripHomeomorph hQ W p s he b i).apply_symm_apply u
    have hw : w.Nonstationary :=
      (incomingFullStripHomeomorph_nonstationary_iff hQ W p s he b i w).mp (hwu.symm ▸ hu)
    refine ⟨w, hw, ?_, ?_⟩
    · rw [← incoming_levelIndex_eq_endRoundIndex hQ W p s he b i sel w, hwu, hidx]
    · apply (incomingFullModuliHomeomorph hQ W p s he b i).injective
      rw [incomingFullModuliHomeomorph_stripPoint hQ W p s he b i w hw, ← hq]
      congr 1
      exact Subtype.ext hwu

/-- **Non-vacuity helper (F4a):** given `ProductFrameFredholmAt` at weight `δ ≥ 0` on a
same-fibre strip `u = insertMap c v`, constructs an explicit Fredholm `(F, K, T, Tc, C, Dc)`
witness pair matching `sameFibre_section_index_eq`. -/
theorem exists_fredholm_product_companion_at
    (p : HilbertParameters) (s : Finset E) (k : Fin 3) (b : HilbertParameters)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    {δ : ℝ} (hδ : 0 ≤ δ) (c : ℂ)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output)
    {vx vy : HamiltonianChord (endsCompactData edge (Q.data p) s k) (range kLow) (range (kUp s k))}
    (v : Strip (endsCompactData edge (Q.data p) s k) vx vy)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap c v.map)
    (hFred : ProductFrameFredholmAt RD (retainedData hQ W p s b)
      (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s) u δ) :
    ∃ (F : CobordismFixedBoundaryAmbientFrame iM u.map)
      (K : CobordismFixedBoundaryAmbientFrame iK (cobordismFixedBoundary_compactCentre RD u.map))
      (_ : ∀ q z, F.frame q z = ((z.1.1, (K.frame q (z.1.2, z.2)).1),
          (K.frame q (z.1.2, z.2)).2))
      (_ : ∀ q z, F.matrix q z = ((z.1.1, (K.matrix q (z.1.2, z.2)).1),
          (K.matrix q (z.1.2, z.2)).2))
      (T : CobordismFixedBoundaryCompactTube iM
          (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s) u.map F.matrix)
      (Tc : CobordismFixedBoundaryCompactTube iK kLow (kUp s k)
          (cobordismFixedBoundary_compactCentre RD u.map) K.matrix)
      (h₀ : ∀ r, u.map (r, chordStart) ∈ range (lowerEmbedding G φ edge P₀ hprofile))
      (h₁ : ∀ r, u.map (r, chordFinish) ∈ range (upperEmbedding edge hR s))
      (hc₀ : ∀ r, cobordismFixedBoundary_compactCentre RD u.map (r, chordStart) ∈ range kLow)
      (hc₁ : ∀ r, cobordismFixedBoundary_compactCentre RD u.map (r, chordFinish) ∈ range (kUp s k))
      (C : CobordismFixedBoundarySpatialSectionData (retainedData hQ W p s b) T δ
          (cobordismFixedBoundaryTracePlanes (lowerEmbedding G φ edge P₀ hprofile)
            (upperEmbedding edge hR s) u.map F.frame h₀ h₁))
      (_ : CobordismFixedBoundarySpatialSectionData (endsCompactData edge (Q.data p) s k) Tc δ
          (cobordismFixedBoundaryTracePlanes kLow (kUp s k)
            (cobordismFixedBoundary_compactCentre RD u.map) K.frame hc₀ hc₁)),
      C.linearization.IsFredholm := by
  have hA := retainedData_hamiltonian_zero hQ W s p b
  have hQzero : ∀ t z, (endsCompactData edge (Q.data p) s k).hamiltonian (t, z) = 0 :=
    fun _ _ ↦ rfl
  obtain ⟨r, hr, hJets, hSec⟩ := hFred
  have hFace : ∀ (d : Bool) (t : ChordInterval),
      u.map (ite (d = true) chordFinish chordStart, t) =
        u.map (ite (d = true) chordFinish chordStart, stripTransportMidpoint) := by
    intro d t
    cases d
    · exact ((u.atOutput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian _ hA output t)).trans
        ((u.atOutput _).trans
          (Native.Gluing.chord_constant_of_zeroHamiltonian _ hA output _)).symm
    · exact ((u.atInput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian _ hA input t)).trans
        ((u.atInput _).trans
          (Native.Gluing.chord_constant_of_zeroHamiltonian _ hA input _)).symm
  obtain ⟨F, -, hProf, -, hCommon, K, hFK, hMK⟩ :=
    exists_mixedStageCobordismRelativeCertifiedRoundProductFrame RD u.map u.smooth
      (fun d ↦ u.map (ite (d = true) chordFinish chordStart, stripTransportMidpoint))
      hFace hr hJets
  obtain ⟨T, C, -, -, -, hCF⟩ := hSec F hCommon hProf
  have hvC : v.map = cobordismFixedBoundary_compactCentre RD u.map := by rw [huv]; rfl
  obtain ⟨hc₀, hc₁, Tc, Dc, -, -, -⟩ :=
    Compact.exists_compactCompanion RD u (endsCompactData edge (Q.data p) s k) hQzero
      kLow (kUp s k) v hvC F K hMK T C δ hδ
  exact ⟨F, K, hFK, hMK, T, Tc, _, _, hc₀, hc₁, C, Dc, hCF⟩

/-- Outgoing end `indexOneQuotient` finiteness from ambient `indexOneQuotient` finiteness. -/
theorem outgoingEndIndexOneQuotient_finite_of_ambient
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    {x y : EndC p s 0}
    (hFin : (indexOneQuotient RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel
      (outgoingFullChordEquiv hQ W p s b x) (outgoingFullChordEquiv hQ W p s b y)).Finite) :
    (outgoingEndIndexOneQuotient hQ W p s x y).Finite := by
  have hpre : outgoingEndIndexOneQuotient hQ W p s x y =
      (outgoingFullModuliHomeomorph hQ W p s b) ⁻¹'
        indexOneQuotient RD outLow (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
          (upperEmbedding_range edge hR s) sel
          (outgoingFullChordEquiv hQ W p s b x) (outgoingFullChordEquiv hQ W p s b y) := by
    ext q; exact outgoingFullModuli_indexOneQuotient_iff hQ W p s b sel q
  rw [hpre]
  exact hFin.preimage (outgoingFullModuliHomeomorph hQ W p s b).injective.injOn

/-- Incoming end `indexOneQuotient` finiteness from ambient `indexOneQuotient` finiteness. -/
theorem incomingEndIndexOneQuotient_finite_of_ambient
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2)
    {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    {x y : EndC p s i.succ}
    (hFin : (indexOneQuotient RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel
      (incomingFullChord hQ W p s he b i x) (incomingFullChord hQ W p s he b i y)).Finite) :
    (incomingEndIndexOneQuotient hQ W p s he i x y).Finite := by
  have hpre : incomingEndIndexOneQuotient hQ W p s he i x y =
      (incomingFullModuliHomeomorph hQ W p s he b i) ⁻¹'
        indexOneQuotient RD inLow (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
          (upperEmbedding_range edge hR s) sel
          (incomingFullChord hQ W p s he b i x) (incomingFullChord hQ W p s he b i y) := by
    ext q; exact incomingFullModuli_indexOneQuotient_iff hQ W p s he b i sel q
  rw [hpre]
  exact hFin.preimage (incomingFullModuliHomeomorph hQ W p s he b i).injective.injOn

end RetainedFullIndex

section SelectedAllFinite

local instance endBlocksFullSelTraceChartInst {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance endBlocksFullSelTraceManifoldInst {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- Unconditional finiteness of `indexOneQuotient` for **ALL** ordered chord pairs `(input, output)`
(including `input = output`) on a `SelectedStageRigidFinite` member, together with unconditional
finiteness of the intrinsic isolated-end `outgoingEndIndexOneQuotient` and
`incomingEndIndexOneQuotient`. -/
theorem selectedStageRigidFinite_all
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (T : NativeCylindricalTestWindow hR)
    {p : HilbertParameters} {δ : ℝ}
    (S : RetainedSelectionWindows hQ T p δ) (s : Finset E) (b : HilbertParameters)
    (hRF : SelectedStageRigidFinite hQ T S s b) :
    let WB := NativeCylindricalAdmissible.bufferedWindow T
    let P₀ := originalHeightData (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false)
    let Lower := compactSupport edge (originalMovedLower G
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a)
    let outLow := lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile WB.H (WB.C + 1))
    let inLow := lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile WB.H (-WB.C - 2))
    (∀ input output : HamiltonianChord (retainedData hQ T p s b)
        (cobordismFixedBoundaryLower WB.outgoingProfile Lower)
        (cobordismFixedBoundaryUpper hR (remainingStage edge s)),
      (indexOneQuotient (RemainingDart edge) outLow (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
        (S.outSelect s b) input output).Finite) ∧
    (∀ x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
        (nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)),
      (outgoingEndIndexOneQuotient hQ T p s x y).Finite) ∧
    ∀ hs : edge ∉ s,
      (∀ input output : HamiltonianChord (retainedData hQ T p s b)
          (cobordismFixedBoundaryLower WB.incomingProfile Lower)
          (cobordismFixedBoundaryUpper hR (remainingStage edge s)),
        (indexOneQuotient (RemainingDart edge) inLow (upperEmbedding edge hR s)
          (lowerEmbedding_range G φ edge P₀ _) (upperEmbedding_range edge hR s)
          (S.inSelect s hs b) input output).Finite) ∧
      ∀ (i : Fin 2) (x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
          (nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge
            (endIndex edge s i.succ))),
        (incomingEndIndexOneQuotient hQ T p s hs i x y).Finite := by
  have hOut : ∀ input output,
      (indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge (originalHeightData
          (Native.Slice.Block.productStructure_compatible (Dart E))
          (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false))
          (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow T).H
            ((NativeCylindricalAdmissible.bufferedWindow T).C + 1)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge _ _) (upperEmbedding_range edge hR s)
        (S.outSelect s b) input output).Finite := by
    intro input output
    by_cases h : input = output
    · subst h
      rw [retainedData_outgoing_indexOneQuotient_self_eq_empty hQ T p s b (S.outSelect s b) input]
      exact finite_empty
    · exact hRF.1 h
  refine ⟨hOut, fun x y ↦ outgoingEndIndexOneQuotient_finite_of_ambient hQ T p s b
      (S.outSelect s b) (hOut _ _), fun hs ↦ ?_⟩
  have hIn : ∀ input output,
      (indexOneQuotient (RemainingDart edge)
        (lowerEmbedding G φ edge (originalHeightData
          (Native.Slice.Block.productStructure_compatible (Dart E))
          (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a (∅, false))
          (contDiff_cylindricalTestProfile (NativeCylindricalAdmissible.bufferedWindow T).H
            (-(NativeCylindricalAdmissible.bufferedWindow T).C - 2)))
        (upperEmbedding edge hR s)
        (lowerEmbedding_range G φ edge _ _) (upperEmbedding_range edge hR s)
        (S.inSelect s hs b) input output).Finite := by
    intro input output
    by_cases h : input = output
    · subst h
      rw [retainedData_incoming_indexOneQuotient_self_eq_empty hQ T p s hs b
        (S.inSelect s hs b) input]
      exact finite_empty
    · exact hRF.2 hs h
  exact ⟨hIn, fun i x y ↦ incomingEndIndexOneQuotient_finite_of_ambient hQ T p s hs b i
    (S.inSelect s hs b) (hIn _ _)⟩

end SelectedAllFinite

end JainFirst.Unconditional.CylindricalEndBlocks
