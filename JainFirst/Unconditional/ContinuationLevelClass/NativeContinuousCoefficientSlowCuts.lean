module

public import JainFirst.Unconditional.ContinuationLevelClass.NativeContinuousCoefficientNodeExcision
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCutDiagonalAllCharts
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestNearestRefinement
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Actual continuous node cuts with growing radii and vanishing errors.

Each eventual cut certificate is supplied by the original coefficient
node excision theorem. A common strict diagonal makes the physical cut
small relative to the original parent and every incomparable original
chart. The original forest, its literal coefficient pushforward class,
the full end paths and the full circle or rectangle are retained.
This is forward conservation in the common coefficient labels; no
injectivity or recovery of an original collared class is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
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

private theorem original_node_cut_diagonal_on_supplied_clock
    (actual : FrozenPayloadPackingActualMaps level a R)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hNearest : NativeForestNearestRows T.forest)
    (i : Fin N) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (radius : ℕ → ℝ) (certificate : ℕ → ℕ → Prop)
    (hCertificate : ∀ k,∀ᶠ n in atTop,certificate k n) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧ (∀ k,certificate k (τ k)) ∧
      Tendsto (fun k ↦ radius k*|P.scale i (σ (τ k))|) atTop (𝓝 0) ∧
      (∀ parent q,T.forest.parent i = some (parent,q) →
        Tendsto (fun k ↦ radius k*|P.scale i (σ (τ k))|/|P.scale parent (σ (τ k))|)
          atTop (𝓝 0)) ∧
      (∀ other,i ≠ other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) i other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) other i →
        Tendsto (fun k ↦ radius k*
          max |P.scale i (σ (τ k))| |P.scale other (σ (τ k))|/
            dist (P.center i (σ (τ k))) (P.center other (σ (τ k))))
          atTop (𝓝 0)) := by
  obtain ⟨Fσ,_hRoot,_hBubble,hParents,hRows⟩ :=
    hNearest.exists_original_refinement σ hσ
  have hScale : Tendsto ((P.refineOriginal σ hσ).scale i) atTop (𝓝 0) :=
    (actual.shapes.anchors.anchor i).2.comp hσ.tendsto_atTop
  obtain ⟨τ,hτ,hCert,hPhysical,hParent,hDistant⟩ :=
    Fσ.exists_original_cut_diagonal_with_distant_chart_control
      hRows i hScale radius certificate hCertificate
  have hIsParent : Fσ.IsParent = T.forest.IsParent := by
    funext parent child
    apply propext
    change (∃ q,Fσ.parent child = some (parent,q)) ↔
      (∃ q,T.forest.parent child = some (parent,q))
    rw [hParents]
  refine ⟨τ,hτ,hCert,hPhysical,?_,?_⟩
  · intro parent q hp
    apply hParent parent q
    rwa [hParents]
  · intro other hNe hNoIO hNoOI
    exact hDistant other hNe
      (by simpa only [hIsParent] using hNoIO)
      (by simpa only [hIsParent] using hNoOI)

section Boundary

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {F H' B : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H' B]

/-- Select actual lower-node cuts whose full protected cores and rectangles grow
in the original affine chart. The physical, parent-relative and distant-chart
weighted widths vanish along one strict refinement; the error is exactly
`1 / (n + 1)`. Both full end paths and the coefficient class identity hold
at every selected index. -/
theorem coefficient_matched_forest_continuous_lower_node_slow_cuts
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed lo)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : lo = range j)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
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
    (Rmin : ℝ) :
    ∃ (τ : ℕ → ℕ) (r radius : ℕ → ℝ),StrictMono τ ∧
      (∀ n,0 < r n) ∧ (∀ n,Rmin ≤ r n) ∧
      (∀ n,r n < radius n) ∧
      Tendsto r atTop atTop ∧ Tendsto radius atTop atTop ∧
      Tendsto (fun n ↦ radius n*|P.scale i (σ (τ n))|) atTop (𝓝 0) ∧
      (∀ parent q,T.forest.parent i = some (parent,q) →
        Tendsto (fun n ↦ radius n*|P.scale i (σ (τ n))|/|P.scale parent (σ (τ n))|)
          atTop (𝓝 0)) ∧
      (∀ other,i ≠ other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) i other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) other i →
        Tendsto (fun n ↦ radius n*
          max |P.scale i (σ (τ n))| |P.scale other (σ (τ n))|/
            dist (P.center i (σ (τ n))) (P.center other (σ (τ n))))
          atTop (𝓝 0)) ∧
      ∀ n, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i (σ (τ n))).re-(P.scale i (σ (τ n)))*(radius n))
        let b := stripParameter ((P.center i (σ (τ n))).re+(P.scale i (σ (τ n)))*(radius n))
        let m := chordParameter ((P.scale i (σ (τ n)))*(radius n))
        (∀ z ∈ Icc l b ×ˢ Iic m, k z = d.val 1) ∧
        (∀ z ∈ lowerRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r n →
          g (lowerSeamSquareRead (P.center i (σ (τ n))).re (P.scale i (σ (τ n))) z) =
            w (τ n) (lowerSeamSquareRead (P.center i (σ (τ n))).re (P.scale i (σ (τ n))) z)) ∧
        (∀ t, k (0,t) = w (τ n) (0,t) ∧
          k (1,t) = w (τ n) (1,t)) ∧
        (∀ x, k (x,1) = w (τ n) (x,1)) ∧
        signedSquareClass (stripLabels lo hi) false true (w (τ n)) (hw₀ (τ n)) (hw₁ (τ n)) =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.coefficientNodeClass hLo hHi i ∧
        (∀ z : Sq, dist (g z) (w (τ n) z) < 1/((n:ℝ)+1)) ∧
        (∀ z ∈ lowerRectangleExterior l b m,
          dist (k z) (w (τ n) z) < 1/((n:ℝ)+1)) := by
  classical
  have hExist := fun n : ℕ ↦
    coefficient_matched_forest_continuous_lower_node_excision
      actual ret hClosed hj hL T hLo hHi i σ hσ w hw₀ hw₁ hRead
      d hp hn ha hSame hEdge (max Rmin ((n:ℝ)+1))
      (κ := 1/((n:ℝ)+1)) (by positivity)
  choose r hr hMin radius hrR hCuts using hExist
  obtain ⟨τ,hτ,hCut,hPhysical,hParent,hDistant⟩ :=
    original_node_cut_diagonal_on_supplied_clock
      actual T hNearest i σ hσ radius _ hCuts
  have hrTop : Tendsto r atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
        ((le_max_right Rmin ((n:ℝ)+1)).trans (hMin n)))
      tendsto_natCast_atTop_atTop
  have hRadiusTop : Tendsto radius atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ (hrR n).le) hrTop
  exact ⟨τ,r,radius,hτ,hr,
    fun n ↦ (le_max_left Rmin ((n:ℝ)+1)).trans (hMin n),
    hrR,hrTop,hRadiusTop,hPhysical,hParent,hDistant,hCut⟩

/-- The signed upper-node version, with the same positive disc orientation,
full end paths and original coefficient class. -/
theorem coefficient_matched_forest_continuous_upper_node_slow_cuts
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed hi)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : hi = range j)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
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
    (Rmin : ℝ) :
    ∃ (τ : ℕ → ℕ) (r radius : ℕ → ℝ),StrictMono τ ∧
      (∀ n,0 < r n) ∧ (∀ n,Rmin ≤ r n) ∧
      (∀ n,r n < radius n) ∧
      Tendsto r atTop atTop ∧ Tendsto radius atTop atTop ∧
      Tendsto (fun n ↦ radius n*|P.scale i (σ (τ n))|) atTop (𝓝 0) ∧
      (∀ parent q,T.forest.parent i = some (parent,q) →
        Tendsto (fun n ↦ radius n*|P.scale i (σ (τ n))|/|P.scale parent (σ (τ n))|)
          atTop (𝓝 0)) ∧
      (∀ other,i ≠ other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) i other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) other i →
        Tendsto (fun n ↦ radius n*
          max |P.scale i (σ (τ n))| |P.scale other (σ (τ n))|/
            dist (P.center i (σ (τ n))) (P.center other (σ (τ n))))
          atTop (𝓝 0)) ∧
      ∀ n, ∃ (g k : C(Sq,M))
        (hk₀ : ∀ x, k (x,0) ∈ lo) (hk₁ : ∀ x, k (x,1) ∈ hi),
        let l := stripParameter ((P.center i (σ (τ n))).re-(-P.scale i (σ (τ n)))*(radius n))
        let b := stripParameter ((P.center i (σ (τ n))).re+(-P.scale i (σ (τ n)))*(radius n))
        let m := chordParameter (1-(-P.scale i (σ (τ n)))*(radius n))
        (∀ z ∈ Icc l b ×ˢ Ici m, k z = d.val 1) ∧
        (∀ z ∈ upperRectangleExterior l b m, k z = g z) ∧
        (∀ z ∈ boundaryHalfPlane, ‖z‖ ≤ r n →
          g (upperSeamSquareRead (P.center i (σ (τ n))).re (-P.scale i (σ (τ n))) z) =
            w (τ n) (upperSeamSquareRead (P.center i (σ (τ n))).re (-P.scale i (σ (τ n))) z)) ∧
        (∀ t, k (0,t) = w (τ n) (0,t) ∧
          k (1,t) = w (τ n) (1,t)) ∧
        (∀ x, k (x,0) = w (τ n) (x,0)) ∧
        signedSquareClass (stripLabels lo hi) false true (w (τ n)) (hw₀ (τ n)) (hw₁ (τ n)) =
          signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
            T.coefficientNodeClass hLo hHi i ∧
        (∀ z : Sq, dist (g z) (w (τ n) z) < 1/((n:ℝ)+1)) ∧
        (∀ z ∈ upperRectangleExterior l b m,
          dist (k z) (w (τ n) z) < 1/((n:ℝ)+1)) := by
  classical
  have hExist := fun n : ℕ ↦
    coefficient_matched_forest_continuous_upper_node_excision
      actual ret hClosed hj hL T hLo hHi i σ hσ w hw₀ hw₁ hRead
      d hp hn ha hSame hEdge (max Rmin ((n:ℝ)+1))
      (κ := 1/((n:ℝ)+1)) (by positivity)
  choose r hr hMin radius hrR hCuts using hExist
  obtain ⟨τ,hτ,hCut,hPhysical,hParent,hDistant⟩ :=
    original_node_cut_diagonal_on_supplied_clock
      actual T hNearest i σ hσ radius _ hCuts
  have hrTop : Tendsto r atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
        ((le_max_right Rmin ((n:ℝ)+1)).trans (hMin n)))
      tendsto_natCast_atTop_atTop
  have hRadiusTop : Tendsto radius atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦ (hrR n).le) hrTop
  exact ⟨τ,r,radius,hτ,hr,
    fun n ↦ (le_max_left Rmin ((n:ℝ)+1)).trans (hMin n),
    hrR,hrTop,hRadiusTop,hPhysical,hParent,hDistant,hCut⟩

end Boundary

section Sphere

variable [FiniteDimensional ℝ E]
  {Vchart : Type} [NormedAddCommGroup Vchart] [NormedSpace ℝ Vchart]

/-- Select actual spherical cuts with growing original-chart radii, vanishing
physical and relative widths, and cap error `1 / (n + 1)`. The full circular
exterior and both complete end paths are unchanged. -/
theorem coefficient_matched_forest_continuous_sphere_node_slow_cuts
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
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
    (Rmin : ℝ) :
    ∃ (τ : ℕ → ℕ) (radius : ℕ → ℝ),StrictMono τ ∧
      (∀ n,max Rmin 0 < radius n) ∧ Tendsto radius atTop atTop ∧
      Tendsto (fun n ↦ radius n*|P.scale i (σ (τ n))|) atTop (𝓝 0) ∧
      (∀ parent q,T.forest.parent i = some (parent,q) →
        Tendsto (fun n ↦ radius n*|P.scale i (σ (τ n))|/|P.scale parent (σ (τ n))|)
          atTop (𝓝 0)) ∧
      (∀ other,i ≠ other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) i other →
        ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) other i →
        Tendsto (fun n ↦ radius n*
          max |P.scale i (σ (τ n))| |P.scale other (σ (τ n))|/
            dist (P.center i (σ (τ n))) (P.center other (σ (τ n))))
          atTop (𝓝 0)) ∧
      ∀ n, ∃ k : C(Sq,M),
      ∃ hk₀ : ∀ x, k (x,0) ∈ lo, ∃ hk₁ : ∀ x, k (x,1) ∈ hi,
      (∀ t : CI, k (0,t) = w (τ n) (0,t) ∧ k (1,t) = w (τ n) (1,t)) ∧
      (∀ z : R2, z ∈ closedStrip →
        radius n * |P.scale i (σ (τ n))| ≤
          interiorPhysicalRadius (P.center i (σ (τ n))).re (P.center i (σ (τ n))).im z →
        signedStripPhysicalMap k z = signedStripPhysicalMap (w (τ n)) z) ∧
      (∀ z : R2, z ∈ closedStrip →
        interiorPhysicalRadius (P.center i (σ (τ n))).re (P.center i (σ (τ n))).im z ≤
          radius n * |P.scale i (σ (τ n))| →
        dist (signedStripPhysicalMap k z) (s.val OnePoint.infty) < 1/((n:ℝ)+1)) ∧
      signedSquareClass (stripLabels lo hi) false true (w (τ n)) (hw₀ (τ n)) (hw₁ (τ n)) =
        signedSquareClass (stripLabels lo hi) false true k hk₀ hk₁ +
          T.coefficientNodeClass hLo hHi i := by
  classical
  have hExist := fun n : ℕ ↦
    coefficient_matched_forest_continuous_sphere_node_excision
      actual ret T hLo hHi i σ hσ w hw₀ hw₁ hRead s hn ha hSame ψ hp
      (max Rmin ((n:ℝ)+1)) (ε := 1/((n:ℝ)+1)) (by positivity)
  choose radius hMin hCuts using hExist
  obtain ⟨τ,hτ,hCut,hPhysical,hParent,hDistant⟩ :=
    original_node_cut_diagonal_on_supplied_clock
      actual T hNearest i σ hσ radius _ hCuts
  have hRadiusTop : Tendsto radius atTop atTop :=
    Filter.tendsto_atTop_mono (fun n ↦
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)).trans
        ((le_max_right Rmin ((n:ℝ)+1)).trans
          ((le_max_left (max Rmin ((n:ℝ)+1)) 0).trans (hMin n).le)))
      tendsto_natCast_atTop_atTop
  exact ⟨τ,radius,hτ,
    fun n ↦ (max_le_max (le_max_left Rmin ((n:ℝ)+1)) le_rfl).trans_lt (hMin n),
    hRadiusTop,hPhysical,hParent,hDistant,hCut⟩

end Sphere

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_lower_node_slow_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_lower_node_slow_cuts

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_upper_node_slow_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_upper_node_slow_cuts

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_sphere_node_slow_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_matched_forest_continuous_sphere_node_slow_cuts
