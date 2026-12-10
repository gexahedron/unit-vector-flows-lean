module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalPlaneAttachmentFill
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorActualForestSphericalLeaf
import all JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback
import all JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
import all JainFirst.StableExtraction3PlaneRescaling

/-! Cut an actual graph leaf's literal sphere from the original selected
continuation strip. The same nearest-source forest rules out represented
children, so original value convergence holds across every finite stored
exception. The cut retains that forest's fixed-pair node class. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles StripCompactness StableExtraction
  ContinuationCentralEquationPassage ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "IR" => 𝓘(ℝ,R2)
local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {input output : C(ChordInterval,M)}

local notation "IG" => ModelWithCorners.prod IR I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Actual nearest-source graph leaves admit spherical class excision
on their unchanged original clock, even when their stored attachment
set contains additional harmless exceptions. Only value convergence
is filled; no empty-exception jet statement is assumed. -/
theorem fixed_matched_forest_original_sphere_graph_leaf_excision
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi : Set M} {K' : ι → Set M}
    {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p (fun _ ↦ lo) (fun _ ↦ hi) K' P₀}
    (gap : FrozenPayloadRootGap D' p (fun _ ↦ lo) (fun _ ↦ hi) K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p (fun _ ↦ lo) (fun _ ↦ hi) K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi else lo))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {Eret Vchart : Type} [NormedAddCommGroup Eret] [NormedSpace ℝ Eret]
    [NormedAddCommGroup Vchart] [NormedSpace ℝ Vchart]
    (ret : SquareNeighborhoodRetracts M Eret lo hi)
    {filled : ι → M}
    (T : OriginalRescaledMatchedBubbleTrees P (fun j ↦ ⟨D' j,p j,lo,hi,filled j⟩))
    (hNearest : NativeForestNearestRows T.forest)
    (hLeaf : ∀ child : Fin N, ∀ site : ℂ, T.forest.parent child ≠ some (parent,site))
    (s : HolomorphicSphere ((D' (T.forest.root parent)).complexStructure.freezeSmooth
      (p (T.forest.root parent))))
    (hn : ∃ x y, s.val x ≠ s.val y) (ha : 0 < s.area form)
    (hSame : T.forest.bubble parent =
      NativeFrozenBubblePayload.sphere (D := D' (T.forest.root parent))
        (p := p (T.forest.root parent)) (lower := lo) (upper := hi) s hn ha)
    (ψ : OpenPartialHomeomorph M Vchart) (hp : s.val OnePoint.infty ∈ ψ.source)
    (Rmin : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Rcut > max Rmin 0, ∀ᶠ n in atTop, ∃ w : C(Sq,M), ∃ hw₀ : ∀ t, w (t,0) ∈ lo,
      ∃ hw₁ : ∀ t, w (t,1) ∈ hi,
      (∀ t : CI, w (0,t) = (u (P.subsequence n)).map (0,t) ∧
        w (1,t) = (u (P.subsequence n)).map (1,t)) ∧
      (∀ z : R2, z ∈ closedStrip →
        Rcut * |P.scale parent n| ≤ interiorPhysicalRadius (P.center parent n).re (P.center parent n).im z →
        signedStripPhysicalMap w z = signedStripPhysicalMap (u (P.subsequence n)).map z) ∧
      (∀ z : R2, z ∈ closedStrip →
        interiorPhysicalRadius (P.center parent n).re (P.center parent n).im z ≤ Rcut * |P.scale parent n| →
        dist (signedStripPhysicalMap w z) (s.val OnePoint.infty) < ε) ∧
      (u (P.subsequence n)).polygonClass =
        signedSquareClass (stripLabels lo hi) false true w hw₀ hw₁ +
          T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) parent := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hDomain : P.domain parent = (univ : Set ℂ) := by
    simpa only [hSame,NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact parent
  have hEdge : (hActual.shapes.shape parent).edge = none := by
    cases hE : (hActual.shapes.shape parent).edge with
    | none => rfl
    | some top =>
      have hHalf : P.domain parent = boundaryHalfPlane := by
        simpa only [hE,compactRootDomain] using (hActual.shapes.shape parent).domain_eq
      have hBad : (-Complex.I : ℂ) ∈ boundaryHalfPlane := by
        rw [← hHalf,hDomain]
        exact mem_univ _
      norm_num [boundaryHalfPlane] at hBad
  have hClear : NativePlaneClearance (P.center parent) (P.scale parent) :=
    (hActual.shapes.shape parent).planeClearance hEdge
  have hRead := frozen_actual_plane_graph_leaf_values_locally_uniform
    hf gap Q R hMax hActual parent G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB
    hEdge T.forest hNearest hLeaf
  rw [hDomain] at hRead
  let S : C(OnePoint ℂ,M) := ⟨s.val,s.property.1.continuous⟩
  have hExact : EqOn (P.map parent) (fun z : ℂ ↦ S z) univ := by
    intro z hz
    have hzP : z ∈ P.domain parent := by rwa [hDomain]
    have hz' := (T.forest.curve_exact parent) hzP
    rw [hSame] at hz'
    simpa only [NativeFrozenBubblePayload.affineMap,S,ContinuousMap.coe_mk] using hz'
  have hVals := (hRead.congr_right hExact).congr
    (G := fun n z ↦ signedStripPhysicalMap (u (P.subsequence n)).map
      (L (P.center parent n+(P.scale parent n:ℂ)*z))) (by
    intro n z _
    change stripMap (u (P.subsequence n)).map
      (L (planeRescale (P.center parent n) (P.scale parent n) z)) =
        stripMap (u (P.subsequence n)).map (L (P.center parent n+(P.scale parent n:ℂ)*z))
    rw [planeRescale,Complex.real_smul])
  obtain ⟨Rcut,hRcut,hCut⟩ :=
    signed_square_native_single_sphere_leaf_excision ret (fun n ↦ (u (P.subsequence n)).map)
      (fun n ↦ (u (P.subsequence n)).atLower) (fun n ↦ (u (P.subsequence n)).atUpper)
      (P.center parent) (P.scale parent) (P.scale_nonzero parent) hClear S hVals ψ hp Rmin hε
  have hNode : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) parent =
      (T.forest.bubble parent).frozenLabelledClass := rfl
  have hClass : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) parent =
      PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi)
        (ContinuousMap.singularHomologyMap ℤ 2 S equatorRiemannSphereClass) := by
    rw [hNode,hSame]
    exact nativeFrozenSphereLabelledClass_eq_literal_absolute (lo := lo) (hi := hi) s hn ha
  refine ⟨Rcut,hRcut,?_⟩
  filter_upwards [hCut] with n hnCut
  obtain ⟨w,hw₀,hw₁,hEnds,hExterior,hNear,hEq⟩ := hnCut
  exact ⟨w,hw₀,hw₁,hEnds,hExterior,hNear,
    (continuation_polygonClass_eq_signedSquareClass (u (P.subsequence n))).trans
      (hEq.trans (congrArg (fun z ↦ signedSquareClass (stripLabels lo hi) false true w hw₀ hw₁ + z)
        hClass.symm))⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_sphere_graph_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_original_sphere_graph_leaf_excision
