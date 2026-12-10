module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction
public import JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows
import all JainFirst.Unconditional.ContinuationLevelClass.NativeForestNearestRows

/-! Retain the nearest-parent certificate of the original forest constructor,
and the actual upward path from a represented chart to its direct child.
The original maps, frozen payloads, and common clock are unchanged. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

section Geometry

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}

section Construction

variable (P : PhysicalAffinePacking u δ N)

/-- Package the actual marked physical objects once the original affine
neck equalities have been verified. The unique nearest ancestor is read
from the actual scales; geometry and classes remain those of P. -/
theorem exists_matched_native_forest_with_nearest_rows
    {ρ : Type} (roots : ρ → NativeBubbleRootDatum form)
    (root : Fin N → ρ)
    (body : (i : Fin N) → NativeFrozenBubblePayload (roots (root i)).datum (roots (root i)).site
      (roots (root i)).lower (roots (root i)).upper)
    (hDomain : ∀ i, P.domain i = (body i).affineDomain)
    (hCurve : ∀ i, EqOn (P.map i) (body i).affineMap (P.domain i))
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      (body i).attachmentValue = (roots (root i)).filledValue)
    (hNeck : ∀ i j z, immediateNativeAncestor P i j → z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) →
      z ∈ P.domain j ∧ root i = root j ∧ (body i).attachmentValue = P.map j z) :
    ∃ F : MatchedNativeBubbleForest P roots,
      F.root = root ∧ HEq F.bubble body ∧ NativeForestNearestRows F := by
  classical
  have hpar (i : Fin N) : ∃ s : Option (Fin N × ℂ),
      (s = none → ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∧
      (∀ j z, s = some (j,z) → immediateNativeAncestor P i j ∧ z ∈ P.attachment j ∧
        Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z)) := by
    rcases native_parent_site_or_root P i with h | ⟨j,z,hj,hz,hlim⟩
    · exact ⟨none,fun _ ↦ h,(fun _ _ e ↦ by cases e)⟩
    · refine ⟨some (j,z),(fun e ↦ by cases e),?_⟩
      intro j' z' e
      have ee : (j,z) = (j',z') := Option.some.inj e
      have ej : j = j' := congrArg (Prod.fst : Fin N × ℂ → Fin N) ee
      have ez : z = z' := congrArg (Prod.snd : Fin N × ℂ → ℂ) ee
      rw [← ej, ← ez]
      exact ⟨hj,hz,hlim⟩
  choose parent hnone hsome using hpar
  let F : MatchedNativeBubbleForest P roots := {
    root := root
    bubble := body
    domain_exact := hDomain
    curve_exact := hCurve
    parent := parent
    parent_site := by
      intro i j z h
      obtain ⟨hj,hz,hlim⟩ := hsome i j z h
      obtain ⟨hd,hr,_⟩ := hNeck i j z hj hz hlim
      exact ⟨hz,hd,hr,hlim,hj.1.choose_spec.2.2⟩
    parent_match := by
      intro i j z h
      obtain ⟨hj,hz,hlim⟩ := hsome i j z h
      exact (hNeck i j z hj hz hlim).2.2
    root_match := fun i h ↦ hRoot i (hnone i h) }
  exact ⟨F,rfl,HEq.rfl,⟨hnone,fun i j z h ↦ (hsome i j z h).1⟩⟩


end Construction

section Paths

variable {ρ : Type} {P : PhysicalAffinePacking u δ N}
  {roots : ρ → NativeBubbleRootDatum form}

/-- Any geometrically represented internal puncture is the literal marked
attachment of at least one direct child. Ascending through a smaller
intermediate chart does not move the parent coordinate. -/
theorem NativeForestNearestRows.exists_direct_child_path_at_represented_puncture
    {F : MatchedNativeBubbleForest P roots} (h : NativeForestNearestRows F)
    (p : Fin N) {q : ℂ} (hq : q ∈ P.attachment p) (k : Fin N)
    (hAt : Tendsto (fun n ↦ (P.center k n-P.center p n)/(P.scale p n:ℂ)) atTop (𝓝 q))
    (hSmall : Tendsto (fun n ↦ P.scale k n/P.scale p n) atTop (𝓝 0)) :
    ∃ j, F.parent j = some (p,q) ∧
      Relation.ReflTransGen (Function.swap F.IsParent) k j := by
  revert hAt hSmall
  induction k using F.parent_wellFounded.induction with
  | h k ih =>
    intro hAt hSmall
    have hAnc : NativeAffineParent P.center P.scale P.attachment k p := ⟨q,hq,hAt,hSmall⟩
    cases hp : F.parent k with
    | none => exact (h.no_ancestor k hp ⟨p,hAnc⟩).elim
    | some v =>
      obtain ⟨j,z⟩ := v
      have hSite := F.parent_site hp
      by_cases hj : j = p
      · subst j
        have hz : z = q := tendsto_nhds_unique hSite.2.2.2.1 hAt
        exact ⟨k,hz ▸ hp,.refl⟩
      · obtain ⟨q',_,hUp,hRatio⟩ := (h.nearest k j z hp).2 p hAnc (fun hpj : p = j ↦ hj hpj.symm)
        have hAt' := original_relative_centre_via_smaller_chart (P.scale_nonzero j)
          (P.scale_nonzero p) hSite.2.2.2.1 hRatio hUp
        have hh : q' = q := tendsto_nhds_unique hAt' hAt
        obtain ⟨j',hParent,hPath⟩ := ih j ⟨z,hp⟩ (hh ▸ hUp) hRatio
        exact ⟨j',hParent,Relation.ReflTransGen.head ⟨z,hp⟩ hPath⟩

end Paths

end Geometry

section ActualProducer

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ₀ δ : ℝ} {N₀ N L : ℕ}
  {D' : ι → ContinuationData form} {p : ι → ℝ × ℝ} {lo hi K : ι → Set M}
  {P₀ : PhysicalAffinePacking u δ₀ N₀} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K P₀}

/-- Turn verified physical mark equalities into the exact attached forest
of the actual anchored packing. In particular, original neck matching
need not separately prove a source-domain or root-label identity. -/
theorem exists_matched_forest_with_nearest_rows_of_anchored_native_marks
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (hAnch : FrozenPayloadPackingNativeAnchors level a R)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (filled : ι → M)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      (Q.terminal i).payload.attachmentValue = filled (Q.root i))
    (hNeck : ∀ i j z, immediateNativeAncestor P i j → z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) →
      (Q.terminal i).payload.attachmentValue = P.map j z) :
    let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
    ∃ F : MatchedNativeBubbleForest P roots, F.root = Q.root ∧
      HEq F.bubble (fun i ↦ (Q.terminal i).payload) ∧ NativeForestNearestRows F := by
  let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
  apply exists_matched_native_forest_with_nearest_rows P roots Q.root
    (fun i ↦ (Q.terminal i).payload) (fun i ↦ (Q.terminal i).domain)
    (fun i ↦ (Q.terminal i).readback.symm) hRoot
  intro i j z hj hz hlim
  have hs := hj.1.choose_spec.2.2
  exact ⟨P.ancestor_attachment_in_domain (hAnch.fence j) hs hlim,
    (hAnch.root_eq_of_relative hOrder hUnique hlim hs).symm,
    hNeck i j z hj hz hlim⟩


/-- Direct mark equalities proved by the four physically distinct
no-neck arguments assemble the actual rescaled curves and jets on the
given common original subsequence, with no change to the original sites. -/
theorem exists_original_rescalings_with_nearest_rows_of_actual_neck_marks
    (Q : FrozenPayloadPackingTrimmed D' p lo hi K P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L} {a : Fin L → ℕ → ℝ}
    (actual : FrozenPayloadPackingActualMaps level a R)
    (hSeed : Surjective Q₀.root)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ a j n - a i n) atTop atTop)
    (hUnique : Injective (fun x ↦ (level x,p x)))
    (filled : ι → M)
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      (Q.terminal i).payload.attachmentValue = filled (Q.root i))
    (hPlane : ∀ i j z, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = none → (actual.shapes.shape j).edge = none →
      (Q.terminal i).payload.attachmentValue = P.map j z)
    (hBoundary : ∀ i j z top, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = some top → (actual.shapes.shape j).edge = some top →
      z.im = 0 → (Q.terminal i).payload.attachmentValue = P.map j z)
    (hInteriorInDisc : ∀ i j z top, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = none → (actual.shapes.shape j).edge = some top →
      0 < z.im → (Q.terminal i).payload.attachmentValue = P.map j z)
    (hClearance : ∀ i j z top, PhysicalNearestNeck P i j z →
      (actual.shapes.shape i).edge = none → (actual.shapes.shape j).edge = some top →
      z.im = 0 → (Q.terminal i).payload.attachmentValue = P.map j z) :
    let roots : ι → NativeBubbleRootDatum form := fun i ↦ ⟨D' i,p i,lo i,hi i,filled i⟩
    ∃ T : OriginalRescaledMatchedBubbleTrees P roots,
      T.forest.root = Q.root ∧ HEq T.forest.bubble (fun i ↦ (Q.terminal i).payload) ∧
      P.subsequence = P₀.subsequence ∘ R.select ∧ NativeForestNearestRows T.forest := by
  let shape := actual.shapes
  have hNeck (i j : Fin N) (z : ℂ) (hj : immediateNativeAncestor P i j) (hz : z ∈ P.attachment j)
      (hlim : Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z)) :
      (Q.terminal i).payload.attachmentValue = P.map j z := by
    obtain ⟨z₀,_,hlim₀,hscale⟩ := hj.1
    have heq : z₀ = z := tendsto_nhds_unique hlim₀ hlim
    subst z₀
    have hzD := P.ancestor_attachment_in_domain (shape.anchors.fence j) hscale hlim
    have hNear : PhysicalNearestNeck P i j z := ⟨hj,hz,hzD,hlim⟩
    rcases native_physical_attachment_cases (shape.shape i) (shape.shape j)
        (P.scale_nonzero j) (shape.anchors.anchor j).2 hj.1 hzD hlim with
      ⟨hiE,hjE⟩ | ⟨top,hiE,hjE,hzE⟩ | ⟨top,hiE,hjE,hzI⟩ | ⟨top,hiE,hjE,hzE⟩
    · exact hPlane i j z hNear hiE hjE
    · exact hBoundary i j z top hNear hiE hjE hzE
    · exact hInteriorInDisc i j z top hNear hiE hjE hzI
    · exact hClearance i j z top hNear hiE hjE hzE
  obtain ⟨F,hF,hMaps,hNearest⟩ := exists_matched_forest_with_nearest_rows_of_anchored_native_marks Q R shape.anchors
    hOrder hUnique filled hRoot hNeck
  obtain ⟨T,hT,hSeq⟩ := exists_original_rescaled_matched_bubble_trees Q R actual hSeed filled hF
  exact ⟨T,by rw [hT]; exact hF,by rw [hT]; exact hMaps,hSeq,by rw [hT]; exact hNearest⟩


end ActualProducer

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Ends" => (fun _ : Bool ↦ Aret)
local notation "SignedLower" => (fun plus : Bool ↦ Lret (if plus then chordFinish else chordStart))
local notation "Upper" => (fun _ : Bool ↦ Uret)
local notation "Carrier" => (fun _ : Bool ↦ Bret)

variable {K : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}

/-- Apply the original affine forest assembler directly to the given
exact moving/cylindrical mark results. The actual centered levels,
seed tags, and raw physical chart derivatives are retained. -/
theorem exists_cylindrical_bubble_all_site_extraction_with_nearest_rows
    (A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ)
    (P : CylindricalBubbleAllSitePacking hQ W s p b A)
    (hRoot : ∀ i, (¬∃ j, NativeAffineParent P.packing.center P.packing.scale P.packing.attachment i j) →
      (P.payload.terminal i).payload.attachmentValue = (A.roots (P.payload.root i)).filledValue)
    (hPlane : ∀ i j z, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = none → (P.actual.shapes.shape j).edge = none →
      (P.payload.terminal i).payload.attachmentValue = P.packing.map j z)
    (hBoundary : ∀ i j z top, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = some top → (P.actual.shapes.shape j).edge = some top →
      z.im = 0 → (P.payload.terminal i).payload.attachmentValue = P.packing.map j z)
    (hInteriorInDisc : ∀ i j z top, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = none → (P.actual.shapes.shape j).edge = some top →
      0 < z.im → (P.payload.terminal i).payload.attachmentValue = P.packing.map j z)
    (hClearance : ∀ i j z top, PhysicalNearestNeck P.packing i j z →
      (P.actual.shapes.shape i).edge = none → (P.actual.shapes.shape j).edge = some top →
      z.im = 0 → (P.payload.terminal i).payload.attachmentValue = P.packing.map j z) :
    ∃ B : CylindricalBubbleAllSiteExtraction hQ W s p b A,
      B.chosen = P ∧ NativeForestNearestRows B.trees.forest := by
  obtain ⟨hSeed,hOrder,hUnique⟩ := P.site_premises
  obtain ⟨T,hT,hM,_,hNearest⟩ := exists_original_rescalings_with_nearest_rows_of_actual_neck_marks P.payload P.retains P.actual
    hSeed hOrder hUnique (fun j ↦ A.filledLevel j.1 j.2.val)
    hRoot hPlane hBoundary hInteriorInDisc hClearance
  exact ⟨⟨P,T,hT,hM,P.sequence_exact⟩,rfl,hNearest⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_matched_native_forest_with_nearest_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_matched_native_forest_with_nearest_rows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_direct_child_path_at_represented_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeForestNearestRows.exists_direct_child_path_at_represented_puncture

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_with_nearest_rows_of_anchored_native_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_matched_forest_with_nearest_rows_of_anchored_native_marks

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_original_rescalings_with_nearest_rows_of_actual_neck_marks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_original_rescalings_with_nearest_rows_of_actual_neck_marks

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_extraction_with_nearest_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_bubble_all_site_extraction_with_nearest_rows
