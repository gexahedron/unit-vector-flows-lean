module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientCutStateGeometry
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring


/-! The actual single-node update of a completed coefficient cut state.
The next cut is constructed by the original continuous node primitives.
Absorption and separation follow from the original forest and slow
schedules. Errors add on the retained frontier and the full exterior.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology BigOperators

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

private theorem original_node_schedule_geometry
    (actual : FrozenPayloadPackingActualMaps level a R)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (node : Fin N)
    (radius : ℕ → ℝ) (hRadius : ∀ n,0 ≤ radius n)
    (hSmall : Tendsto (fun n ↦ radius n*|P.scale node (σ n)|) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      (∀ z ∈ originalNodeFullPhysicalCut (actual.shapes.shape node).edge
        (P.center node (σ n)) (radius n*|P.scale node (σ n)|),
          dist z (P.center node (σ n)) ≤ (2*radius n)*|P.scale node (σ n)|) ∧
      (∀ z : ℂ,z.im ∈ Icc (0:ℝ) 1 →
        dist z (P.center node (σ n)) ≤ radius n*|P.scale node (σ n)| →
        z ∈ originalNodeFullPhysicalCut (actual.shapes.shape node).edge
          (P.center node (σ n)) (radius n*|P.scale node (σ n)|)) := by
  have hLiteral : ∀ᶠ n in atTop,
      match (actual.shapes.shape node).edge with
      | none => True
      | some false => (P.center node (σ n)).im = 0
      | some true => (P.center node (σ n)).im = 1 := by
    cases hEdge : (actual.shapes.shape node).edge with
    | none => exact Eventually.of_forall fun _ ↦ True.intro
    | some top =>
      have h := hσ.tendsto_atTop.eventually ((actual.shapes.shape node).literalEdge top hEdge)
      cases top with
      | false =>
        filter_upwards [h] with n hn
        have hZero : (P.center node (σ n)).im = 0 := hn
        simpa only [hEdge] using hZero
      | true =>
        filter_upwards [h] with n hn
        have hOne : (P.center node (σ n)).im = 1 := hn
        simpa only [hEdge] using hOne
  filter_upwards [hLiteral,
    hSmall.eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
    with n hLit hSize
  have hWidth : radius n*|P.scale node (σ n)| ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hRadius n) (abs_nonneg _),hSize.le⟩
  constructor
  · intro z hz
    simpa only [mul_assoc] using
      originalNodeFullPhysicalCut_support (actual.shapes.shape node).edge
        (P.center node (σ n)) (radius n*|P.scale node (σ n)|) hWidth hLit hz
  · intro z hStrip hBall
    exact originalNodeFullPhysicalCut_contains_ball (actual.shapes.shape node).edge
      (P.center node (σ n)) (radius n*|P.scale node (σ n)|) hWidth hLit hStrip hBall

private theorem coefficient_state_insert_of_constructed_cut
    (actual : FrozenPayloadPackingActualMaps level a R)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r,loRoot r ⊆ lo) (hHi : ∀ r,hiRoot r ⊆ hi)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi)
    (hNearest : NativeForestNearestRows T.forest)
    {done : Finset (Fin N)} {σ : ℕ → ℕ}
    (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)
    (node : Fin N) (hNode : node ∉ done)
    (hReady : ∀ child,T.forest.IsParent node child → child ∈ done)
    (radius : ℕ → ℝ) (hRadius : ∀ n,0 ≤ radius n)
    (hRadiusTop : Tendsto radius atTop atTop)
    (hPhysical : Tendsto (fun n ↦ radius n*|P.scale node (σ n)|) atTop (𝓝 0))
    (hParent : ∀ parent q,T.forest.parent node = some (parent,q) →
      Tendsto (fun n ↦ radius n*|P.scale node (σ n)|/|P.scale parent (σ n)|)
        atTop (𝓝 0))
    (hDistant : ∀ other,node ≠ other →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) node other →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) other node →
      Tendsto (fun n ↦ radius n*
        max |P.scale node (σ n)| |P.scale other (σ n)|/
          dist (P.center node (σ n)) (P.center other (σ n))) atTop (𝓝 0))
    (v : ℕ → C(Sq,M))
    (hv₀ : ∀ n x,v n (x,0) ∈ lo) (hv₁ : ∀ n x,v n (x,1) ∈ hi)
    (κ : ℕ → ℝ) (hκ : ∀ n,0 ≤ κ n) (hκZero : Tendsto κ atTop (𝓝 0))
    (hCap : ∀ᶠ n in atTop,∀ z ∈
      originalNodeFullPhysicalCut (actual.shapes.shape node).edge
        (P.center node (σ n)) (radius n*|P.scale node (σ n)|),
        dist (signedStripPhysicalMap (v n) (L z))
          (T.forest.bubble node).attachmentValue ≤ κ n)
    (hExterior : ∀ᶠ n in atTop,∀ z : ℂ,L z ∈ Floer.closedStrip →
      z ∉ originalNodeFullPhysicalCut (actual.shapes.shape node).edge
        (P.center node (σ n)) (radius n*|P.scale node (σ n)|) →
      dist (signedStripPhysicalMap (v n) (L z))
        (signedStripPhysicalMap (S.square n) (L z)) ≤ κ n)
    (hEnds : ∀ n t,v n (0,t) = S.square n (0,t) ∧ v n (1,t) = S.square n (1,t))
    (hClass : ∀ n,signedSquareClass (stripLabels lo hi) false true
        (S.square n) (S.lower_mem n) (S.upper_mem n) =
      signedSquareClass (stripLabels lo hi) false true (v n) (hv₀ n) (hv₁ n) +
        T.coefficientNodeClass hLo hHi node) :
    Nonempty (CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
      (insert node done) σ) := by
  classical
  let front : Set (Fin N) :=
    {j | j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done}
  let frontNew : Set (Fin N) :=
    {j | j ∈ insert node done ∧
      ∀ parent,T.forest.IsParent parent j → parent ∉ insert node done}
  let oldCut := originalForestPhysicalCut actual σ S.radius
  let newCut (n : ℕ) := originalNodeFullPhysicalCut (actual.shapes.shape node).edge
    (P.center node (σ n)) (radius n*|P.scale node (σ n)|)
  let newRadius (j : Fin N) (n : ℕ) := if j = node then radius n else S.radius j n
  have hFrontEq : frontNew = insert node (front \ {j | T.forest.IsParent node j}) :=
    T.forest.insert_node_frontier done node hNode S.processed_closed
  have hNewCases {j : Fin N} (hj : j ∈ frontNew) :
      j = node ∨ (j ∈ front ∧ ¬ T.forest.IsParent node j) := by
    rw [hFrontEq] at hj
    exact hj
  have hNodeFront : node ∈ frontNew := by
    rw [hFrontEq]
    exact Or.inl rfl
  have hRetainedFront {j : Fin N} (hj : j ∈ front)
      (hNot : ¬ T.forest.IsParent node j) : j ∈ frontNew := by
    rw [hFrontEq]
    exact Or.inr ⟨hj,hNot⟩
  have hOldNe {j : Fin N} (hj : j ∈ front) : j ≠ node :=
    fun h ↦ hNode (h ▸ hj.1)
  have hCutNode (n : ℕ) :
      originalForestPhysicalCut actual σ newRadius node n = newCut n := by
    simp only [originalForestPhysicalCut,newRadius,ite_true,newCut]
  have hCutOld {j : Fin N} (hj : j ≠ node) (n : ℕ) :
      originalForestPhysicalCut actual σ newRadius j n = oldCut j n := by
    simp only [originalForestPhysicalCut,newRadius,ite_eq_right hj,oldCut]
  have hNodeGeometry := original_node_schedule_geometry
    actual σ S.clock_strict node radius hRadius hPhysical
  have hChildFront (child : Fin N) (hp : T.forest.IsParent node child) :
      child ∈ front :=
    T.forest.ready_child_mem_processed_frontier done node hNode hReady hp
  have hChildWidth : ∀ child,T.forest.IsParent node child →
      Tendsto (fun n ↦ (2*S.radius child n)*|P.scale child (σ n)|/
        |P.scale node (σ n)|) atTop (𝓝 0) := by
    intro child hp
    obtain ⟨q,hq⟩ := hp
    have h := (S.parent_small child (hChildFront child ⟨q,hq⟩) node q hq).const_mul 2
    simpa only [mul_zero,mul_assoc,mul_div_assoc] using h
  have hChildSupport : ∀ child,T.forest.IsParent node child →
      ∀ᶠ n in atTop,∀ z ∈ oldCut child n,
        dist z (P.center child (σ n)) ≤ (2*S.radius child n)*|P.scale child (σ n)| := by
    intro child hp
    exact S.support.mono fun _ hn z hz ↦ hn child (hChildFront child hp) z hz
  have hBallAbsorb := original_child_cuts_eventually_in_growing_parent_ball
    T node σ S.clock_strict radius hRadiusTop (fun child n ↦ 2*S.radius child n)
    hChildWidth oldCut hChildSupport
  have hAbsorb : ∀ᶠ n in atTop,∀ child,T.forest.IsParent node child →
      oldCut child n ⊆ newCut n := by
    filter_upwards [hBallAbsorb,hNodeGeometry] with n hBalls hGeom child hp z hz
    exact hGeom.2 z hz.1 (hBalls child hp z hz).le
  have hOldDistant : ∀ j,j ∈ front → ¬ T.forest.IsParent node j →
      Tendsto (fun n ↦ (2*S.radius j n)*
        max |P.scale j (σ n)| |P.scale node (σ n)|/
          dist (P.center j (σ n)) (P.center node (σ n))) atTop (𝓝 0) := by
    intro j hj hNot
    rcases T.forest.processed_frontier_at_ready_node_cases
      done node hNode S.processed_closed hReady hj with hp | ⟨hNe,hForward,hBack⟩
    · exact (hNot hp).elim
    · simpa only [mul_zero,mul_assoc,mul_div_assoc] using
        (S.incomparable_small j hj node hNe hForward hBack).const_mul 2
  have hNewDistant : ∀ j,node ≠ j →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) node j →
      ¬ Relation.ReflTransGen (Function.swap T.forest.IsParent) j node →
      Tendsto (fun n ↦ (2*radius n)*
        max |P.scale node (σ n)| |P.scale j (σ n)|/
          dist (P.center node (σ n)) (P.center j (σ n))) atTop (𝓝 0) := by
    intro j hNe hForward hBack
    simpa only [mul_zero,mul_assoc,mul_div_assoc] using
      (hDistant j hNe hForward hBack).const_mul 2
  have hSeparation := original_ready_growing_parent_cut_disjoint_from_other_frontier_cuts
    T hNearest done node hNode S.processed_closed hReady σ S.clock_strict
    (fun j n ↦ 2*S.radius j n) hOldDistant (fun n ↦ 2*radius n) hNewDistant
    newCut oldCut (hNodeGeometry.mono fun _ h ↦ h.1) S.support
  refine ⟨{
    clock_strict := S.clock_strict
    processed_closed := T.forest.insert_ready_preserves_processed_children
      done node S.processed_closed hReady
    square := v
    lower_mem := hv₀
    upper_mem := hv₁
    radius := newRadius
    radius_nonneg := ?_
    radius_grows := ?_
    physical_small := ?_
    parent_small := ?_
    incomparable_small := ?_
    error := fun n ↦ S.error n+κ n
    error_nonneg := fun n ↦ add_nonneg (S.error_nonneg n) (hκ n)
    error_zero := by simpa only [add_zero] using S.error_zero.add hκZero
    caps := ?_
    exterior := ?_
    disjoint := ?_
    ends := fun n t ↦
      ⟨(hEnds n t).1.trans (S.ends n t).1,(hEnds n t).2.trans (S.ends n t).2⟩
    class_eq := ?_ }⟩
  · intro j n
    by_cases hj : j = node
    · simpa only [newRadius,ite_eq_left hj] using hRadius n
    · simpa only [newRadius,ite_eq_right hj] using S.radius_nonneg j n
  · intro j hj
    rcases hNewCases hj with rfl | ⟨hOld,_hNot⟩
    · simpa only [newRadius,ite_true] using hRadiusTop
    · simpa only [newRadius,ite_eq_right (hOldNe hOld)] using S.radius_grows j hOld
  · intro j hj
    rcases hNewCases hj with rfl | ⟨hOld,_hNot⟩
    · simpa only [newRadius,ite_true] using hPhysical
    · simpa only [newRadius,ite_eq_right (hOldNe hOld)] using S.physical_small j hOld
  · intro j hj parent q hp
    rcases hNewCases hj with rfl | ⟨hOld,_hNot⟩
    · simpa only [newRadius,ite_true] using hParent parent q hp
    · simpa only [newRadius,ite_eq_right (hOldNe hOld)] using S.parent_small j hOld parent q hp
  · intro j hj other hNe hForward hBack
    rcases hNewCases hj with rfl | ⟨hOld,_hNot⟩
    · simpa only [newRadius,ite_true] using hDistant other hNe hForward hBack
    · simpa only [newRadius,ite_eq_right (hOldNe hOld)] using
        S.incomparable_small j hOld other hNe hForward hBack
  · filter_upwards [S.caps,hCap,hExterior,hSeparation]
      with n hOldCap hNewCap hNewExt hSep j hj z hz
    rcases hNewCases hj with rfl | ⟨hOld,hNot⟩
    · rw [hCutNode] at hz
      exact (hNewCap z hz).trans (le_add_of_nonneg_left (S.error_nonneg n))
    · rw [hCutOld (hOldNe hOld)] at hz
      have hStrip : L z ∈ Floer.closedStrip := originalNodeFullPhysicalCut_mem_strip hz
      have hOut : z ∉ newCut n :=
        fun hNew ↦ Set.disjoint_left.1 (hSep j hOld hNot) hNew hz
      calc
        dist (signedStripPhysicalMap (v n) (L z)) (T.forest.bubble j).attachmentValue ≤
            dist (signedStripPhysicalMap (v n) (L z))
              (signedStripPhysicalMap (S.square n) (L z)) +
            dist (signedStripPhysicalMap (S.square n) (L z))
              (T.forest.bubble j).attachmentValue := dist_triangle _ _ _
        _ ≤ κ n+S.error n := add_le_add (hNewExt z hStrip hOut) (hOldCap j hOld z hz)
        _ = S.error n+κ n := add_comm _ _
  · filter_upwards [S.exterior,hExterior,hAbsorb] with n hOldExt hNewExt hAbs z hStrip hNo
    have hOut : z ∉ newCut n := by
      intro hz
      apply hNo node hNodeFront
      rwa [hCutNode]
    have hNoOld : ∀ j,j ∈ front → z ∉ oldCut j n := by
      intro j hj hz
      by_cases hChild : T.forest.IsParent node j
      · exact hOut (hAbs j hChild hz)
      · apply hNo j (hRetainedFront hj hChild)
        rwa [hCutOld (hOldNe hj)]
    calc
      dist (signedStripPhysicalMap (v n) (L z))
          (stripMap (u (P.subsequence (σ n))).map (L z)) ≤
        dist (signedStripPhysicalMap (v n) (L z))
          (signedStripPhysicalMap (S.square n) (L z)) +
        dist (signedStripPhysicalMap (S.square n) (L z))
          (stripMap (u (P.subsequence (σ n))).map (L z)) := dist_triangle _ _ _
      _ ≤ κ n+S.error n := add_le_add (hNewExt z hStrip hOut) (hOldExt z hStrip hNoOld)
      _ = S.error n+κ n := add_comm _ _
  · filter_upwards [S.disjoint,hSeparation] with n hOldDisjoint hSep i hi j hj hij
    rcases hNewCases hi with rfl | ⟨hiOld,hiNot⟩
    · rcases hNewCases hj with rfl | ⟨hjOld,hjNot⟩
      · exact (hij rfl).elim
      · simpa only [hCutNode,hCutOld (hOldNe hjOld)] using hSep j hjOld hjNot
    · rcases hNewCases hj with rfl | ⟨hjOld,_hjNot⟩
      · simpa only [hCutNode,hCutOld (hOldNe hiOld)] using (hSep i hiOld hiNot).symm
      · simpa only [hCutOld (hOldNe hiOld),hCutOld (hOldNe hjOld)] using
          hOldDisjoint hiOld hjOld hij
  · intro n
    rw [S.class_eq n,hClass n,Finset.sum_insert hNode]
    abel

section Boundary

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {F H' B : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H' B]

/-- Construct the actual lower-disc update, including the new full cut,
all retained frontier caps, both end paths and the exact coefficient sum.
The whole-parent readback is the output of actual ready-parent restoration. -/
theorem coefficient_state_lower_node_update
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed lo)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : lo = range j)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi)
    {done : Finset (Fin N)} {σ : ℕ → ℕ}
    (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)
    (i : Fin N) (hNotDone : i ∉ done)
    (hReady : ∀ child,T.forest.IsParent i child → child ∈ done)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (S.square n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i))
    (d : HolomorphicDisc I (loRoot (T.forest.root i))
      ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 0)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc false hp d hn ha)
    (hEdge : (actual.shapes.shape i).edge = some false) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧
      Nonempty (CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
        (insert i done) (σ ∘ τ)) := by
  classical
  obtain ⟨τ,_r,radius,hτ,hr,_hMin,hrR,_hrTop,hRadiusTop,hPhysical,hParent,hDistant,hCuts⟩ :=
    coefficient_matched_forest_continuous_lower_node_slow_cuts
      actual ret hClosed hj hL T hLo hHi hNearest i σ S.clock_strict
      S.square S.lower_mem S.upper_mem hRead d hp hn ha hSame hEdge 0
  choose _g v hv₀ hv₁ hCut using hCuts
  have hSign : ∀ᶠ n in atTop,0 < P.scale i (σ (τ n)) := by
    simpa only [Function.comp_def,Bool.false_eq_true,ite_false] using
      (S.clock_strict.comp hτ).tendsto_atTop.eventually
        ((actual.shapes.shape i).signedEdge false hEdge)
  have hMark : (T.forest.bubble i).attachmentValue = d.val 1 := by
    rw [hSame]
    rfl
  refine ⟨τ,hτ,?_⟩
  refine coefficient_state_insert_of_constructed_cut
    actual T hLo hHi hOriginalLo hOriginalHi hNearest (S.refine τ hτ)
    i hNotDone hReady radius (fun n ↦ ((hr n).trans (hrR n)).le)
    hRadiusTop hPhysical hParent hDistant v hv₀ hv₁
    (fun n ↦ 1/((n:ℝ)+1)) (by intro n; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_ ?_ ?_
  · filter_upwards [hSign] with n hsn z hz
    obtain ⟨hInside,_hOutside,_hCore,_hEnds,_hOpposite,_hClass,_hNear,_hExterior⟩ := hCut n
    have hValue : signedStripPhysicalMap (v n) (L z) = d.val 1 := by
      apply hInside (stripParameter z.re,chordParameter z.im)
      simpa only [Function.comp_apply,hEdge,abs_of_pos hsn,mul_comm] using hz.2
    rw [hMark,hValue,dist_self]
    positivity
  · filter_upwards [hSign] with n hsn z hStrip hz
    obtain ⟨_hInside,_hOutside,_hCore,_hEnds,_hOpposite,_hClass,_hNear,hExterior⟩ := hCut n
    have hOutside : z ∉ originalNodeFullPhysicalCut (some false)
        (P.center i (σ (τ n))) (radius n*|P.scale i (σ (τ n))|) := by
      simpa only [Function.comp_apply,hEdge] using hz
    have hOut := originalNodeFullPhysicalCut_exterior (some false)
      (P.center i (σ (τ n))) z (radius n*|P.scale i (σ (τ n))|) hStrip hOutside
    exact (hExterior (stripParameter z.re,chordParameter z.im)
      (by simpa only [abs_of_pos hsn,mul_comm] using hOut)).le
  · intro n t
    obtain ⟨_hInside,_hOutside,_hCore,hEnds,_hOpposite,_hClass,_hNear,_hExterior⟩ := hCut n
    exact hEnds t
  · intro n
    obtain ⟨_hInside,_hOutside,_hCore,_hEnds,_hOpposite,hClass,_hNear,_hExterior⟩ := hCut n
    exact hClass

/-- Construct the corresponding signed upper-disc update with the same
original parent and positively oriented disc coefficient class. -/
theorem coefficient_state_upper_node_update
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi) (hClosed : IsClosed hi)
    {j : B → M} (hj : Manifold.IsSmoothEmbedding I' I ∞ j) (hL : hi = range j)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi)
    {done : Finset (Fin N)} {σ : ℕ → ℕ}
    (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)
    (i : Fin N) (hNotDone : i ∉ done)
    (hReady : ∀ child,T.forest.IsParent i child → child ∈ done)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (S.square n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i))
    (d : HolomorphicDisc I (hiRoot (T.forest.root i))
      ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hp : (site (T.forest.root i)).2 = 1)
    (hn : d.val.Nonconstant) (ha : 0 < d.val.area form)
    (hSame : T.forest.bubble i = NativeFrozenBubblePayload.disc true hp d hn ha)
    (hEdge : (actual.shapes.shape i).edge = some true) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧
      Nonempty (CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
        (insert i done) (σ ∘ τ)) := by
  classical
  obtain ⟨τ,_r,radius,hτ,hr,_hMin,hrR,_hrTop,hRadiusTop,hPhysical,hParent,hDistant,hCuts⟩ :=
    coefficient_matched_forest_continuous_upper_node_slow_cuts
      actual ret hClosed hj hL T hLo hHi hNearest i σ S.clock_strict
      S.square S.lower_mem S.upper_mem hRead d hp hn ha hSame hEdge 0
  choose _g v hv₀ hv₁ hCut using hCuts
  have hSign : ∀ᶠ n in atTop,P.scale i (σ (τ n)) < 0 := by
    simpa only [Function.comp_def,ite_true] using
      (S.clock_strict.comp hτ).tendsto_atTop.eventually
        ((actual.shapes.shape i).signedEdge true hEdge)
  have hMark : (T.forest.bubble i).attachmentValue = d.val 1 := by
    rw [hSame]
    rfl
  refine ⟨τ,hτ,?_⟩
  refine coefficient_state_insert_of_constructed_cut
    actual T hLo hHi hOriginalLo hOriginalHi hNearest (S.refine τ hτ)
    i hNotDone hReady radius (fun n ↦ ((hr n).trans (hrR n)).le)
    hRadiusTop hPhysical hParent hDistant v hv₀ hv₁
    (fun n ↦ 1/((n:ℝ)+1)) (by intro n; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_ ?_ ?_
  · filter_upwards [hSign] with n hsn z hz
    obtain ⟨hInside,_hOutside,_hCore,_hEnds,_hOpposite,_hClass,_hNear,_hExterior⟩ := hCut n
    have hValue : signedStripPhysicalMap (v n) (L z) = d.val 1 := by
      apply hInside (stripParameter z.re,chordParameter z.im)
      simpa only [Function.comp_apply,hEdge,abs_of_neg hsn,mul_comm] using hz.2
    rw [hMark,hValue,dist_self]
    positivity
  · filter_upwards [hSign] with n hsn z hStrip hz
    obtain ⟨_hInside,_hOutside,_hCore,_hEnds,_hOpposite,_hClass,_hNear,hExterior⟩ := hCut n
    have hOutside : z ∉ originalNodeFullPhysicalCut (some true)
        (P.center i (σ (τ n))) (radius n*|P.scale i (σ (τ n))|) := by
      simpa only [Function.comp_apply,hEdge] using hz
    have hOut := originalNodeFullPhysicalCut_exterior (some true)
      (P.center i (σ (τ n))) z (radius n*|P.scale i (σ (τ n))|) hStrip hOutside
    exact (hExterior (stripParameter z.re,chordParameter z.im)
      (by simpa only [abs_of_neg hsn,mul_comm] using hOut)).le
  · intro n t
    obtain ⟨_hInside,_hOutside,_hCore,hEnds,_hOpposite,_hClass,_hNear,_hExterior⟩ := hCut n
    exact hEnds t
  · intro n
    obtain ⟨_hInside,_hOutside,_hCore,_hEnds,_hOpposite,hClass,_hNear,_hExterior⟩ := hCut n
    exact hClass

end Boundary

section Sphere

variable [FiniteDimensional ℝ E]
  {Vchart : Type} [NormedAddCommGroup Vchart] [NormedSpace ℝ Vchart]

/-- Construct the actual sphere update. The original full circular
exterior is exact; the shared state error still uses the valid sum bound. -/
theorem coefficient_state_sphere_node_update
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hLo : ∀ r, loRoot r ⊆ lo) (hHi : ∀ r, hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi)
    {done : Finset (Fin N)} {σ : ℕ → ℕ}
    (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)
    (i : Fin N) (hNotDone : i ∉ done)
    (hReady : ∀ child,T.forest.IsParent i child → child ∈ done)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (S.square n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i))
    (s : HolomorphicSphere ((data (T.forest.root i)).complexStructure.freezeSmooth
      (site (T.forest.root i))))
    (hn : ∃ x y, s.val x ≠ s.val y) (ha : 0 < s.area form)
    (hSame : T.forest.bubble i =
      NativeFrozenBubblePayload.sphere (D := data (T.forest.root i))
        (p := site (T.forest.root i))
        (lower := loRoot (T.forest.root i)) (upper := hiRoot (T.forest.root i)) s hn ha)
    (ψ : OpenPartialHomeomorph M Vchart) (hp : s.val OnePoint.infty ∈ ψ.source) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧
      Nonempty (CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
        (insert i done) (σ ∘ τ)) := by
  classical
  obtain ⟨τ,radius,hτ,hPositive,hRadiusTop,hPhysical,hParent,hDistant,hCuts⟩ :=
    coefficient_matched_forest_continuous_sphere_node_slow_cuts
      actual ret T hLo hHi hNearest i σ S.clock_strict
      S.square S.lower_mem S.upper_mem hRead s hn ha hSame ψ hp 0
  choose v hv₀ hv₁ hCut using hCuts
  have hRadius : ∀ n,0 ≤ radius n := by
    intro n
    have h := (hPositive n).le
    simpa only [max_self] using h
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
  have hMark : (T.forest.bubble i).attachmentValue = s.val OnePoint.infty := by
    rw [hSame]
    rfl
  refine ⟨τ,hτ,?_⟩
  refine coefficient_state_insert_of_constructed_cut
    actual T hLo hHi hOriginalLo hOriginalHi hNearest (S.refine τ hτ)
    i hNotDone hReady radius hRadius hRadiusTop hPhysical hParent hDistant
    v hv₀ hv₁ (fun n ↦ 1/((n:ℝ)+1)) (by intro n; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n z hz ↦ by
      obtain ⟨_hEnds,_hExterior,hCap,_hClass⟩ := hCut n
      have hBall : dist z (P.center i (σ (τ n))) ≤
          radius n*|P.scale i (σ (τ n))| := by
        simpa only [Function.comp_apply,hEdge] using hz.2
      rw [hMark]
      apply (hCap (L z) hz.1 ?_).le
      simpa only [interiorPhysicalRadius_eq_native_norm,dist_eq_norm] using hBall
  · exact Eventually.of_forall fun n z hStrip hz ↦ by
      obtain ⟨_hEnds,hExterior,_hCap,_hClass⟩ := hCut n
      have hOutside : z ∉ originalNodeFullPhysicalCut none
          (P.center i (σ (τ n))) (radius n*|P.scale i (σ (τ n))|) := by
        simpa only [Function.comp_apply,hEdge] using hz
      have hOut := originalNodeFullPhysicalCut_exterior none
        (P.center i (σ (τ n))) z (radius n*|P.scale i (σ (τ n))|) hStrip hOutside
      have hEq := hExterior (L z) hStrip
        (by simpa only [interiorPhysicalRadius_eq_native_norm,dist_eq_norm] using hOut)
      change dist (signedStripPhysicalMap (v n) (L z))
        (signedStripPhysicalMap (S.square (τ n)) (L z)) ≤ 1/((n:ℝ)+1)
      rw [hEq,dist_self]
      positivity
  · intro n t
    exact (hCut n).1 t
  · intro n
    exact (hCut n).2.2.2

end Sphere

private theorem original_disc_shape_from_root_anchor
    (actual : FrozenPayloadPackingActualMaps level a R)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hRoot : T.forest.root = Q.root)
    (i : Fin N) (top : Bool)
    (hSite : (site (T.forest.root i)).2 = if top then 1 else 0)
    (hDomain : P.domain i = boundaryHalfPlane) :
    (actual.shapes.shape i).edge = some top := by
  cases hEdge : (actual.shapes.shape i).edge with
  | none =>
    have hFull : P.domain i = (univ : Set ℂ) := by
      simpa only [hEdge,compactRootDomain] using (actual.shapes.shape i).domain_eq
    have hBad : (-Complex.I : ℂ) ∈ boundaryHalfPlane := by
      rw [← hDomain,hFull]
      exact mem_univ _
    norm_num [boundaryHalfPlane] at hBad
  | some edge =>
    have hAt := (actual.shapes.shape i).literal_edge_root_coordinate
      (actual.shapes.anchors.anchor i) hEdge
    rw [← hRoot] at hAt
    have hSame : edge = top := by
      cases edge <;> cases top <;> simp_all
    simp only [hSame]

section Dispatch

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {Elo Hlo Blo Ehi Hhi Bhi : Type}
  [NormedAddCommGroup Elo] [NormedSpace ℝ Elo]
  [TopologicalSpace Hlo] {Ilo : ModelWithCorners ℝ Elo Hlo} [Ilo.Boundaryless]
  [TopologicalSpace Blo] [ChartedSpace Hlo Blo]
  [NormedAddCommGroup Ehi] [NormedSpace ℝ Ehi]
  [TopologicalSpace Hhi] {Ihi : ModelWithCorners ℝ Ehi Hhi} [Ihi.Boundaryless]
  [TopologicalSpace Bhi] [ChartedSpace Hhi Bhi]

/-- Dispatch the actual original frozen payload, using its root anchor
to recover the correct signed edge. The sphere chart is constructed from
the existing manifold chart. No payload-type or chart-choice callback is
assumed; the only value convergence input is the ready-parent theorem. -/
theorem coefficient_state_ready_node_update
    (actual : FrozenPayloadPackingActualMaps level a R)
    (ret : SquareNeighborhoodRetracts M Wret lo hi)
    (hClosedLo : IsClosed lo) (hClosedHi : IsClosed hi)
    {jlo : Blo → M} (hjlo : Manifold.IsSmoothEmbedding Ilo I ∞ jlo) (hlo : lo = range jlo)
    {jhi : Bhi → M} (hjhi : Manifold.IsSmoothEmbedding Ihi I ∞ jhi) (hhi : hi = range jhi)
    (T : OriginalRescaledMatchedBubbleTrees P
      (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩))
    (hRoot : T.forest.root = Q.root)
    (hLo : ∀ r,loRoot r ⊆ lo) (hHi : ∀ r,hiRoot r ⊆ hi)
    (hNearest : NativeForestNearestRows T.forest)
    (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
    (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi)
    {done : Finset (Fin N)} {σ : ℕ → ℕ}
    (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)
    (i : Fin N) (hNotDone : i ∉ done)
    (hReady : ∀ child,T.forest.IsParent i child → child ∈ done)
    (hRead : TendstoLocallyUniformlyOn
      (fun n z ↦ signedStripPhysicalMap (S.square n)
        (L (planeRescale (P.center i (σ n)) (P.scale i (σ n)) z)))
      (P.map i) atTop (P.domain i)) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧
      Nonempty (CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi
        (insert i done) (σ ∘ τ)) := by
  cases hPayload : T.forest.bubble i with
  | sphere sphere hNC hArea =>
    let ψ : OpenPartialHomeomorph M E :=
      { toPartialEquiv := extChartAt I (sphere.val OnePoint.infty)
        continuousOn_toFun := continuousOn_extChartAt _
        continuousOn_invFun := continuousOn_extChartAt_symm _
        open_source := isOpen_extChartAt_source _
        open_target := isOpen_extChartAt_target _ }
    have hp : sphere.val OnePoint.infty ∈ ψ.source := mem_extChartAt_source _
    exact coefficient_state_sphere_node_update actual ret T hLo hHi hNearest
      hOriginalLo hOriginalHi S i hNotDone hReady hRead
      sphere hNC hArea hPayload ψ hp
  | disc top hp disc hNC hArea =>
    have hDomain : P.domain i = boundaryHalfPlane := by
      simpa only [hPayload,NativeFrozenBubblePayload.affineDomain] using T.forest.domain_exact i
    have hEdge := original_disc_shape_from_root_anchor actual T hRoot i top hp hDomain
    cases top with
    | false =>
      exact coefficient_state_lower_node_update actual ret hClosedLo hjlo hlo
        T hLo hHi hNearest hOriginalLo hOriginalHi S i hNotDone hReady hRead
        disc hp hNC hArea hPayload hEdge
    | true =>
      exact coefficient_state_upper_node_update actual ret hClosedHi hjhi hhi
        T hLo hHi hNearest hOriginalLo hOriginalHi S i hNotDone hReady hRead
        disc hp hNC hArea hPayload hEdge

end Dispatch

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_lower_node_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_lower_node_update

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_upper_node_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_upper_node_update

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_sphere_node_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_sphere_node_update

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_ready_node_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.coefficient_state_ready_node_update
