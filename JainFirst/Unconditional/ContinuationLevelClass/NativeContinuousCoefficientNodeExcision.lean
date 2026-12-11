module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeBoundaryDiscLeaf
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalFrozenCoefficientLabels
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorActualForestSphericalLeaf
import all JainFirst.Unconditional.ContinuationBubbles.ContinuationBubblePaperClassData
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import all JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
import all JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam
import all JainFirst.StableExtraction3PlaneRescaling

/-! Excise original frozen nodes in common coefficient labels.

The node, its frozen payload, its physical signed chart and its integral
class pushed into the common coefficient labels all belong to the same original forest. The square may
already have had descendants cut out. Whole-node value convergence is
supplied by the preceding restoration step; no differential equation,
maximality statement, or graph-leaf predicate is imposed on that square.

Every head retains the full cut geometry, both complete end paths, and
the exterior and cap control required by a finite postorder construction.
A supplied strict clock only reindexes the original centers and scales;
it never changes the original node or chooses a replacement class. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M Wret ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Wret] [NormedSpace ℝ Wret]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {loRoot hiRoot : ι → Set M} {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {data : ι → ContinuationData form} {site : ι → R2}
  {filled : ι → M} {K' : ι → Set M}
  {δ₀ δ : ℝ} {NSeed N L₀ : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ NSeed} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P₀}
  {Q : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}

section Boundary

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {F H' B : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H' B]

/-- Excise an original lower disc node from a restored continuous
square. Internal nodes are allowed; the entire original affine domain,
the literal lower edge and its signed scale are retained. -/
theorem coefficient_matched_forest_continuous_lower_node_excision
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed lo)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : lo = range j)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (i : Fin N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (w : ℕ → C(Sq,M))
    (hw₀ : ∀ n x, w n (x,0) ∈ lo) (hw₁ : ∀ n x, w n (x,1) ∈ hi)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i))
    (d : HolomorphicDisc I (loRoot (T.forest.root i))
      ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 0)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc false hp d hn ha)
    (hEdge : (actual.shapes.shape i).edge = some false)
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R),
      ∀ᶠ n in atTop, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i (σ n)).re-(P.scale i (σ n))*R)
        let b := stripParameter ((P.center i (σ n)).re+(P.scale i (σ n))*R)
        let m := chordParameter ((P.scale i (σ n))*R)
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (lowerSeamSquareRead (P.center i (σ n)).re (P.scale i (σ n)) z) =
            w n (lowerSeamSquareRead (P.center i (σ n)).re (P.scale i (σ n)) z)) ∧
        (∀ t, k (0,t) = w n (0,t) ∧
          k (1,t) = w n (1,t)) ∧
        (∀ x, k (x,1) = w n (x,1)) ∧
        signedSquareClass (stripLabels lo hi) false true (w n) (hw₀ n) (hw₁ n) =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.coefficientNodeClass hLo hHi i ∧
        (∀ z : Sq, dist (g z) (w n z) < κ) ∧
        (∀ z ∈ lowerRectangleExterior l b m,
          dist (k z) (w n z) < κ) := by
  have hLiteral : NativeLiteralEdge (P.center i ∘ σ) false :=
    hσ.tendsto_atTop.eventually ((actual.shapes.shape i).literalEdge false hEdge)
  have hSign : ∀ᶠ n in atTop, 0 < P.scale i (σ n) := by
    simpa only [Bool.false_eq_true,ite_false] using
      hσ.tendsto_atTop.eventually ((actual.shapes.shape i).signedEdge false hEdge)
  have hScale : Tendsto (P.scale i ∘ σ) atTop (𝓝 0) :=
    (actual.shapes.anchors.anchor i).2.comp hσ.tendsto_atTop
  have hS : P.domain i = boundaryHalfPlane := by
    simpa only [hSame,NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hV : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    have H := hRead
    rw [hS] at H
    apply H.congr_right
    intro z hz
    have Hc := T.forest.curve_exact i (hS.symm ▸ hz)
    simpa only [hSame,NativeFrozenBubblePayload.affineMap] using Hc
  have hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ w n (lowerSeamSquareRead (P.center i (σ n)).re (P.scale i (σ n)) z))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    apply hV.congr_inseparable
    filter_upwards [hLiteral] with n he z _hz
    apply Inseparable.of_eq
    change (P.center i (σ n)).im = 0 at he
    have hChart : planeRescale (P.center i (σ n)) (P.scale i (σ n)) z =
        boundaryAffine false (P.center i (σ n)).re (P.scale i (σ n)) z := by
      apply Complex.ext <;>
        simp [planeRescale,Complex.real_smul,boundaryAffine,he]
    change stripMap (w n) (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)) =
      w n (lowerSeamSquareRead (P.center i (σ n)).re (P.scale i (σ n)) z)
    rw [hChart]
    rfl
  obtain ⟨r,hr,hRmin,Rcut,hrR,hExc⟩ := signed_square_lower_disc_class_excision
    ret hClosed hj hL w hw₀ hw₁
      (d.val.coefficientBoundary (hLo (T.forest.root i)))
      (fun n ↦ (P.center i (σ n)).re)
    (P.scale i ∘ σ) hSign hScale hConv Rmin hκ
  have hNode : T.coefficientNodeClass hLo hHi i =
      lowerNativeDiscLabelClass lo hi
        (d.val.coefficientBoundary (hLo (T.forest.root i))).relClass := by
    change ((T.forest.bubble i).coefficientLabels
      (hLo (T.forest.root i)) (hHi (T.forest.root i))).frozenLabelledClass = _
    rw [hSame]
    rfl
  refine ⟨r,hr,hRmin,Rcut,hrR,?_⟩
  filter_upwards [hExc] with n hE
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,hClass,hNear,hExterior⟩ := hE
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,?_,hNear,hExterior⟩
  rw [hNode]
  have H := sub_eq_iff_eq_add.mp hClass
  simpa only [add_comm] using H

/-- Excise the same original upper disc node with its positive
complex orientation. The signed upper coordinate and both full end
paths of the continuous square are preserved. -/
theorem coefficient_matched_forest_continuous_upper_node_excision
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed hi)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : hi = range j)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (i : Fin N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (w : ℕ → C(Sq,M))
    (hw₀ : ∀ n x, w n (x,0) ∈ lo) (hw₁ : ∀ n x, w n (x,1) ∈ hi)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i))
    (d : HolomorphicDisc I (hiRoot (T.forest.root i))
      ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 1)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc true hp d hn ha)
    (hEdge : (actual.shapes.shape i).edge = some true)
    (Rmin : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (r : ℝ) (_hr : 0 < r) (_hRmin : Rmin ≤ r) (R : ℝ) (_hrR : r < R),
      ∀ᶠ n in atTop, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i (σ n)).re-(-P.scale i (σ n))*R)
        let b := stripParameter ((P.center i (σ n)).re+(-P.scale i (σ n))*R)
        let m := chordParameter (1-(-P.scale i (σ n))*R)
        (∀ z ∈ Icc l b ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r →
          g (upperSeamSquareRead (P.center i (σ n)).re (-P.scale i (σ n)) z) =
            w n (upperSeamSquareRead (P.center i (σ n)).re (-P.scale i (σ n)) z)) ∧
        (∀ t, k (0,t) = w n (0,t) ∧
          k (1,t) = w n (1,t)) ∧
        (∀ x, k (x,0) = w n (x,0)) ∧
        signedSquareClass (stripLabels lo hi) false true (w n) (hw₀ n) (hw₁ n) =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.coefficientNodeClass hLo hHi i ∧
        (∀ z : Sq, dist (g z) (w n z) < κ) ∧
        (∀ z ∈ upperRectangleExterior l b m,
          dist (k z) (w n z) < κ) := by
  have hLiteral : NativeLiteralEdge (P.center i ∘ σ) true :=
    hσ.tendsto_atTop.eventually ((actual.shapes.shape i).literalEdge true hEdge)
  have hSign : ∀ᶠ n in atTop, P.scale i (σ n) < 0 := by
    simpa only [ite_true] using
      hσ.tendsto_atTop.eventually ((actual.shapes.shape i).signedEdge true hEdge)
  have hScale : Tendsto (P.scale i ∘ σ) atTop (𝓝 0) :=
    (actual.shapes.anchors.anchor i).2.comp hσ.tendsto_atTop
  have hS : P.domain i = boundaryHalfPlane := by
    simpa only [hSame,NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hV : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    have H := hRead
    rw [hS] at H
    apply H.congr_right
    intro z hz
    have Hc := T.forest.curve_exact i (hS.symm ▸ hz)
    simpa only [hSame,NativeFrozenBubblePayload.affineMap] using Hc
  have hConv : TendstoLocallyUniformlyOn
      (fun n z ↦ w n (upperSeamSquareRead (P.center i (σ n)).re (-P.scale i (σ n)) z))
      (fun z ↦ d.val ((z-Complex.I)/(z+Complex.I))) atTop boundaryHalfPlane := by
    apply hV.congr_inseparable
    filter_upwards [hLiteral] with n he z _hz
    apply Inseparable.of_eq
    change (P.center i (σ n)).im = 1 at he
    have hChart : planeRescale (P.center i (σ n)) (P.scale i (σ n)) z =
        boundaryAffine true (P.center i (σ n)).re (-P.scale i (σ n)) z := by
      apply Complex.ext <;>
        simp [planeRescale,Complex.real_smul,boundaryAffine,he]
    change stripMap (w n) (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)) =
      w n (upperSeamSquareRead (P.center i (σ n)).re (-P.scale i (σ n)) z)
    rw [hChart]
    rfl
  have hPositive : ∀ᶠ n in atTop, 0 < -P.scale i (σ n) := hSign.mono fun _ h ↦ neg_pos.mpr h
  have hZero : Tendsto (fun n ↦ -P.scale i (σ n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,neg_zero] using hScale.neg
  obtain ⟨r,hr,hRmin,Rcut,hrR,hExc⟩ := signed_square_upper_disc_class_excision
    ret hClosed hj hL w hw₀ hw₁
      (d.val.coefficientBoundary (hHi (T.forest.root i)))
      (fun n ↦ (P.center i (σ n)).re)
    (fun n ↦ -P.scale i (σ n)) hPositive hZero hConv Rmin hκ
  have hNode : T.coefficientNodeClass hLo hHi i =
      upperNativeDiscLabelClass lo hi
        (d.val.coefficientBoundary (hHi (T.forest.root i))).relClass := by
    change ((T.forest.bubble i).coefficientLabels
      (hLo (T.forest.root i)) (hHi (T.forest.root i))).frozenLabelledClass = _
    rw [hSame]
    rfl
  refine ⟨r,hr,hRmin,Rcut,hrR,?_⟩
  filter_upwards [hExc] with n hE
  obtain ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,hClass,hNear,hExterior⟩ := hE
  refine ⟨g,k,hk₀,hk₁,hI,hO,hCore,hEnds,hOpposite,?_,hNear,hExterior⟩
  rw [hNode]
  have H := sub_eq_iff_eq_add.mp hClass
  simpa only [add_comm] using H

end Boundary

section Sphere

variable [FiniteDimensional ℝ E]
  {Vchart : Type} [NormedAddCommGroup Vchart] [NormedSpace ℝ Vchart]

/-- Excise the original spherical node from an arbitrary restored
continuous square. Its full physical circular exterior is unchanged,
its cap is uniformly near the literal sphere mark, and its original
integral coefficient node class is subtracted. -/
theorem coefficient_matched_forest_continuous_sphere_node_excision
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (i : Fin N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (w : ℕ → C(Sq,M))
    (hw₀ : ∀ n x, w n (x,0) ∈ lo) (hw₁ : ∀ n x, w n (x,1) ∈ hi)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (w n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i))
    (s : HolomorphicSphere ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hn : ∃ x y, s.val x ≠ s.val y) (ha : 0 < s.area form)
    (hSame : T.forest.bubble i =
      NativeFrozenBubblePayload.sphere (D := data (T.forest.root i))
        (p := site (T.forest.root i))
        (lower := loRoot (T.forest.root i)) (upper := hiRoot (T.forest.root i)) s hn ha)
    (ψ : OpenPartialHomeomorph M Vchart) (hp : s.val OnePoint.infty ∈ ψ.source)
    (Rmin : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Rcut > max Rmin 0, ∀ᶠ n in atTop, ∃ k : C(Sq,M),
      ∃ hk₀ : ∀ x, k (x,0) ∈ lo, ∃ hk₁ : ∀ x, k (x,1) ∈ hi,
      (∀ t : CI, k (0,t) = w n (0,t) ∧ k (1,t) = w n (1,t)) ∧
      (∀ z : R2, z ∈ closedStrip →
        Rcut * |P.scale i (σ n)| ≤
          interiorPhysicalRadius (P.center i (σ n)).re (P.center i (σ n)).im z →
        signedStripPhysicalMap k z = signedStripPhysicalMap (w n) z) ∧
      (∀ z : R2, z ∈ closedStrip →
        interiorPhysicalRadius (P.center i (σ n)).re (P.center i (σ n)).im z ≤
          Rcut * |P.scale i (σ n)| →
        dist (signedStripPhysicalMap k z) (s.val OnePoint.infty) < ε) ∧
      signedSquareClass (stripLabels lo hi) false true (w n) (hw₀ n) (hw₁ n) =
        signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
          T.coefficientNodeClass hLo hHi i := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hDomain : P.domain i = (univ : Set ℂ) := by
    simpa only [hSame,NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
  have hEdge : (actual.shapes.shape i).edge = none := by
    cases hE : (actual.shapes.shape i).edge with
    | none => rfl
    | some top =>
      have hHalf : P.domain i = boundaryHalfPlane := by
        simpa only [hE,compactRootDomain] using (actual.shapes.shape i).domain_eq
      have hBad : (-Complex.I : ℂ) ∈ boundaryHalfPlane := by
        rw [← hHalf,hDomain]
        exact mem_univ _
      norm_num [boundaryHalfPlane] at hBad
  have hClear : NativePlaneClearance (P.center i ∘ σ) (P.scale i ∘ σ) :=
    ((actual.shapes.shape i).refine hσ).planeClearance hEdge
  let S : C(OnePoint ℂ,M) := ⟨s.val,s.property.1.continuous⟩
  have hExact : EqOn (P.map i) (fun z : ℂ ↦ S z) univ := by
    intro z hz
    have hzP : z ∈ P.domain i := by rwa [hDomain]
    have hz' := (T.forest.curve_exact i) hzP
    rw [hSame] at hz'
    simpa only [NativeFrozenBubblePayload.affineMap,S,ContinuousMap.coe_mk] using hz'
  have H := hRead
  rw [hDomain] at H
  have hVals := (H.congr_right hExact).congr
    (G := fun n z ↦ signedStripPhysicalMap (w n)
      (L (P.center i (σ n)+(P.scale i (σ n):ℂ)*z))) (by
    intro n z _
    change stripMap (w n)
      (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)) =
        stripMap (w n) (L (P.center i (σ n)+(P.scale i (σ n):ℂ)*z))
    rw [planeRescale,Complex.real_smul])
  obtain ⟨Rcut,hRcut,hCut⟩ :=
    signed_square_native_single_sphere_leaf_excision ret w hw₀ hw₁
      (P.center i ∘ σ) (P.scale i ∘ σ)
      (hσ.tendsto_atTop.eventually (P.scale_nonzero i)) hClear S hVals ψ hp Rmin hε
  have hNode : T.coefficientNodeClass hLo hHi i =
      ((T.forest.bubble i).coefficientLabels
        (hLo (T.forest.root i)) (hHi (T.forest.root i))).frozenLabelledClass := rfl
  have hClass : T.coefficientNodeClass hLo hHi i =
      PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi)
        (ContinuousMap.singularHomologyMap ℤ 2 S equatorRiemannSphereClass) := by
    rw [hNode,hSame]
    exact nativeFrozenSphereLabelledClass_eq_literal_absolute (lo := lo) (hi := hi) s hn ha
  refine ⟨Rcut,hRcut,?_⟩
  filter_upwards [hCut] with n hnCut
  obtain ⟨k,hk₀,hk₁,hEnds,hExterior,hNear,hEq⟩ := hnCut
  exact ⟨k,hk₀,hk₁,hEnds,hExterior,hNear,
    hEq.trans (congrArg
      (fun z ↦ signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ + z) hClass.symm)⟩

end Sphere

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_lower_node_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_lower_node_excision

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_upper_node_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_upper_node_excision

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_sphere_node_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_sphere_node_excision
