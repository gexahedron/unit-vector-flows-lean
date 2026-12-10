module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalBoundaryAttachmentFill
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam

/-! Exact fixed-pair excision for actual graph leaves.
The full-domain original value convergence is derived from maximality and
retained nearest-parent rows, even when the stored finite attachment list
is nonempty. The existing continuous disc surgery and its integral class
identity are reused on the same maps, chart and positively oriented node. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction
  ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M F H' B Wret V W ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H' B]
  [NormedAddCommGroup Wret] [NormedSpace ℝ Wret]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output}
  {data : ι → ContinuationData form} {site : ι → R2} {filled : ι → M} {K' : ι → Set M}

local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Excise the actual lower graph leaf after deriving whole-domain
original convergence from maximality and the retained nearest rows.
No emptiness assumption on the stored attachment set is required. -/
theorem fixed_matched_forest_actual_lower_graph_leaf_excision
    (hf : form.IsSymplectic)
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed data site (fun _ ↦ lo) (fun _ ↦ hi) K' P₀}
    (gap : FrozenPayloadRootGap data site (fun _ ↦ lo) (fun _ ↦ hi) K')
    {P : PhysicalAffinePacking u gap.η N}
    (Q : FrozenPayloadPackingTrimmed data site (fun _ ↦ lo) (fun _ ↦ hi) K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed lo)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : lo = range j)
    (T : OriginalRescaledMatchedBubbleTrees P (fun z ↦ ⟨data z,site z,lo,hi,filled z⟩))
    (i : Fin N)
    (hNearest : NativeForestNearestRows T.forest)
    (hLeaf : ∀ child : Fin N, ∀ z : ℂ, T.forest.parent child ≠ some (i,z))
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : site (Q.root i) ∈ closedStrip) (hK : IsCompact (K' (Q.root i)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root i)) ∘ R.select) n) closedStrip (K' (Q.root i)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (data (Q.root i)) G u P.subsequence
      (a (level (Q.root i)) ∘ R.select) (closedBall (site (Q.root i)) 1) (K' (Q.root i)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root i)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root i)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root i)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (site (Q.root i)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (site (Q.root i)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root i)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (data (Q.root i)) G (L (LInv (site (Q.root i))))
      (K' (Q.root i)) top (if top then range j₁ else range j₀) (if top then hi else lo))
    {Benergy : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ Benergy)
    (d : HolomorphicDisc I lo ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 0)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc false hp d hn ha)
    (hEdge : (hActual.shapes.shape i).edge = some false)
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R),
      ∀ᶠ n in atTop, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i n).re-(P.scale i n)*R)
        let b := stripParameter ((P.center i n).re+(P.scale i n)*R)
        let m := chordParameter ((P.scale i n)*R)
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (P.center i n).re (P.scale i n) z) =
            (u (P.subsequence n)).map (lowerSeamSquareRead (P.center i n).re (P.scale i n) z)) ∧
        (∀ t, k (0,t) = (u (P.subsequence n)).map (0,t) ∧
          k (1,t) = (u (P.subsequence n)).map (1,t)) ∧
        (∀ x, k (x,1) = (u (P.subsequence n)).map (x,1)) ∧
        (u (P.subsequence n)).polygonClass =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i ∧
        (∀ z : Sq, dist (g z) ((u (P.subsequence n)).map z) < κ) ∧
        (∀ z ∈ lowerRectangleExterior l b m,
          dist (k z) ((u (P.subsequence n)).map z) < κ) := by
  have hFull := frozen_actual_boundary_graph_leaf_values_locally_uniform
    hf gap Q R hMax hActual i G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB
    false hEdge T.forest hNearest hLeaf
  have hLiteral : NativeLiteralEdge (P.center i) false :=
    (hActual.shapes.shape i).literalEdge false hEdge
  have hSign : ∀ᶠ n in atTop, 0 < P.scale i n := by
    simpa only [Bool.false_eq_true,ite_false] using
      (hActual.shapes.shape i).signedEdge false hEdge
  have hScale : Tendsto (P.scale i) atTop (𝓝 0) :=
    (hActual.shapes.anchors.anchor i).2
  have hS : P.domain i = boundaryHalfPlane := by
    simpa only [hSame, NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hV : TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center i) (P.scale i))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    have H := hFull
    rw [hS] at H
    apply H.congr_right
    intro z hz
    have Hc := T.forest.curve_exact i (hS.symm ▸ hz)
    simpa only [hSame,NativeFrozenBubblePayload.affineMap] using Hc
  have hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ (u (P.subsequence n)).map (lowerSeamSquareRead (P.center i n).re (P.scale i n) z))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    apply hV.congr_inseparable
    filter_upwards [hLiteral] with n he z _hz
    apply Inseparable.of_eq
    have hChart : planeRescale (P.center i n) (P.scale i n) z =
        boundaryAffine false (P.center i n).re (P.scale i n) z := by
      apply Complex.ext <;>
        simp [planeRescale,Complex.real_smul,boundaryAffine,he]
    unfold nativeOriginalPhysicalAffineMap
    rw [hChart]
    rfl
  obtain ⟨r,hr,hRmin,R,hrR,hExc⟩ := signed_square_lower_disc_class_excision
    ret hClosed hj hL (fun n ↦ (u (P.subsequence n)).map)
    (fun n ↦ (u (P.subsequence n)).atLower) (fun n ↦ (u (P.subsequence n)).atUpper)
    d.val (fun n ↦ (P.center i n).re) (P.scale i) hSign hScale hConv Rmin hκ
  have hNode : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i =
      lowerNativeDiscLabelClass lo hi d.val.relClass := by
    change (T.forest.bubble i).frozenLabelledClass = _
    rw [hSame]
    rfl
  refine ⟨r,hr,hRmin,R,hrR,?_⟩
  filter_upwards [hExc] with n hE
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,hClass,hNear,hExterior⟩ := hE
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,?_,hNear,hExterior⟩
  rw [continuation_polygonClass_eq_signedSquareClass, hNode]
  have H := sub_eq_iff_eq_add.mp hClass
  simpa only [add_comm] using H

/-- Excise the actual upper graph leaf after deriving whole-domain
original convergence from maximality and the retained nearest rows.
No emptiness assumption on the stored attachment set is required. -/
theorem fixed_matched_forest_actual_upper_graph_leaf_excision
    (hf : form.IsSymplectic)
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed data site (fun _ ↦ lo) (fun _ ↦ hi) K' P₀}
    (gap : FrozenPayloadRootGap data site (fun _ ↦ lo) (fun _ ↦ hi) K')
    {P : PhysicalAffinePacking u gap.η N}
    (Q : FrozenPayloadPackingTrimmed data site (fun _ ↦ lo) (fun _ ↦ hi) K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed hi)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : hi = range j)
    (T : OriginalRescaledMatchedBubbleTrees P (fun z ↦ ⟨data z,site z,lo,hi,filled z⟩))
    (i : Fin N)
    (hNearest : NativeForestNearestRows T.forest)
    (hLeaf : ∀ child : Fin N, ∀ z : ℂ, T.forest.parent child ≠ some (i,z))
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion IG 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : site (Q.root i) ∈ closedStrip) (hK : IsCompact (K' (Q.root i)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root i)) ∘ R.select) n) closedStrip (K' (Q.root i)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (data (Q.root i)) G u P.subsequence
      (a (level (Q.root i)) ∘ R.select) (closedBall (site (Q.root i)) 1) (K' (Q.root i)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root i)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root i)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root i)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (site (Q.root i)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (site (Q.root i)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root i)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (data (Q.root i)) G (L (LInv (site (Q.root i))))
      (K' (Q.root i)) top (if top then range j₁ else range j₀) (if top then hi else lo))
    {Benergy : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ Benergy)
    (d : HolomorphicDisc I hi ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 1)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc true hp d hn ha)
    (hEdge : (hActual.shapes.shape i).edge = some true)
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R),
      ∀ᶠ n in atTop, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i n).re-(-P.scale i n)*R)
        let b := stripParameter ((P.center i n).re+(-P.scale i n)*R)
        let m := chordParameter (1-(-P.scale i n)*R)
        (∀ z ∈ Icc l b ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (upperSeamSquareRead (P.center i n).re (-P.scale i n) z) =
            (u (P.subsequence n)).map (upperSeamSquareRead (P.center i n).re (-P.scale i n) z)) ∧
        (∀ t, k (0,t) = (u (P.subsequence n)).map (0,t) ∧
          k (1,t) = (u (P.subsequence n)).map (1,t)) ∧
        (∀ x, k (x,0) = (u (P.subsequence n)).map (x,0)) ∧
        (u (P.subsequence n)).polygonClass =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i ∧
        (∀ z : Sq, dist (g z) ((u (P.subsequence n)).map z) < κ) ∧
        (∀ z ∈ upperRectangleExterior l b m,
          dist (k z) ((u (P.subsequence n)).map z) < κ) := by
  have hFull := frozen_actual_boundary_graph_leaf_values_locally_uniform
    hf gap Q R hMax hActual i G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB
    true hEdge T.forest hNearest hLeaf
  have hLiteral : NativeLiteralEdge (P.center i) true :=
    (hActual.shapes.shape i).literalEdge true hEdge
  have hSign : ∀ᶠ n in atTop, P.scale i n < 0 := by
    simpa only [ite_true] using
      (hActual.shapes.shape i).signedEdge true hEdge
  have hScale : Tendsto (P.scale i) atTop (𝓝 0) :=
    (hActual.shapes.anchors.anchor i).2
  have hS : P.domain i = boundaryHalfPlane := by
    simpa only [hSame, NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hV : TendstoLocallyUniformlyOn
      (nativeOriginalPhysicalAffineMap u P.subsequence (P.center i) (P.scale i))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    have H := hFull
    rw [hS] at H
    apply H.congr_right
    intro z hz
    have Hc := T.forest.curve_exact i (hS.symm ▸ hz)
    simpa only [hSame,NativeFrozenBubblePayload.affineMap] using Hc
  have hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ (u (P.subsequence n)).map (upperSeamSquareRead (P.center i n).re (-P.scale i n) z))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    apply hV.congr_inseparable
    filter_upwards [hLiteral] with n he z _hz
    apply Inseparable.of_eq
    have hChart : planeRescale (P.center i n) (P.scale i n) z =
        boundaryAffine true (P.center i n).re (-P.scale i n) z := by
      apply Complex.ext <;>
        simp [planeRescale,Complex.real_smul,boundaryAffine,he]
    unfold nativeOriginalPhysicalAffineMap
    rw [hChart]
    rfl
  have hPositive : ∀ᶠ n in atTop, 0 < -P.scale i n := hSign.mono fun _ h ↦ neg_pos.mpr h
  have hZero : Tendsto (fun n ↦ -P.scale i n) atTop (𝓝 0) := by
    simpa only [neg_zero] using hScale.neg
  obtain ⟨r,hr,hRmin,R,hrR,hExc⟩ := signed_square_upper_disc_class_excision
    ret hClosed hj hL (fun n ↦ (u (P.subsequence n)).map)
    (fun n ↦ (u (P.subsequence n)).atLower) (fun n ↦ (u (P.subsequence n)).atUpper)
    d.val (fun n ↦ (P.center i n).re) (fun n ↦ -P.scale i n) hPositive hZero hConv Rmin hκ
  have hNode : T.fixedPairNodeClass (lo := lo) (hi := hi) (fun _ ↦ rfl) (fun _ ↦ rfl) i =
      upperNativeDiscLabelClass lo hi d.val.relClass := by
    change (T.forest.bubble i).frozenLabelledClass = _
    rw [hSame]
    rfl
  refine ⟨r,hr,hRmin,R,hrR,?_⟩
  filter_upwards [hExc] with n hE
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,hClass,hNear,hExterior⟩ := hE
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,?_,hNear,hExterior⟩
  rw [continuation_polygonClass_eq_signedSquareClass, hNode]
  have H := sub_eq_iff_eq_add.mp hClass
  simpa only [add_comm] using H

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_actual_lower_graph_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_actual_lower_graph_leaf_excision

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_actual_upper_graph_leaf_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.fixed_matched_forest_actual_upper_graph_leaf_excision
