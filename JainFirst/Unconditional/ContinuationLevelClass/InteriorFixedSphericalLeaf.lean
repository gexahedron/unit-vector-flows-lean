module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorLeafActualSurgery
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorNativeSpherePayloadClass
public import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback
import all JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
import all JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
import all JainFirst.StableExtraction3PlaneRescaling

/-! The fixed two-labelled continuation strip loses exactly the given
packed original spherical leaf class when the leaf is cut. The theorem
never changes the selector, the signed affine clock, or the terminal
payload. This is an excision step, not a claim that all remaining
components already match their filled limits. -/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [LocallyCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {D D' : ContinuationData form} {p : ℝ × ℝ}
  {lo hi : Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D (fun _ ↦ lo) (fun _ ↦ hi) input output} {σ : ℕ → ℕ}
  {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M}

theorem native_fixed_continuation_exact_controlled_spherical_leaf_class_excision
    (ret : SquareNeighborhoodRetracts M W lo hi)
    (payload : NativeFrozenBubblePayload D' p lo hi)
    (hCurve : EqOn payload.affineMap v (univ : Set ℂ))
    (h : NativePhysicalAffineMapReadback u σ c r v univ ∅)
    (hClear : NativePlaneClearance c r) (hR : ∀ᶠ n in atTop, r n ≠ 0)
    (s : HolomorphicSphere (D'.complexStructure.freezeSmooth p))
    (hn : ∃ x y, s.val x ≠ s.val y) (ha : 0 < s.area form)
    (hSame : payload = NativeFrozenBubblePayload.sphere (D := D') (p := p) (lower := lo) (upper := hi) s hn ha)
    (ψ : OpenPartialHomeomorph M V) (hψ : s.val OnePoint.infty ∈ ψ.source)
    (Rmin : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R > max Rmin 0, ∀ᶠ n in atTop, ∃ w : C(Sq,M), ∃ hw₀ : ∀ t, w (t,0) ∈ lo,
      ∃ hw₁ : ∀ t, w (t,1) ∈ hi,
      (∀ t : CI, w (0,t) = (u (σ n)).map (0,t) ∧ w (1,t) = (u (σ n)).map (1,t)) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        R * |r n| ≤ interiorPhysicalRadius (c n).re (c n).im z →
        signedStripPhysicalMap w z = signedStripPhysicalMap (u (σ n)).map z) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip →
        interiorPhysicalRadius (c n).re (c n).im z ≤ R * |r n| →
        dist (signedStripPhysicalMap w z) (s.val OnePoint.infty) < ε) ∧
      (u (σ n)).polygonClass =
        signedSquareClass (stripLabels lo hi) false true w hw₀ hw₁ + payload.frozenLabelledClass := by
  let S : C(OnePoint ℂ,M) := ⟨s.val,s.property.1.continuous⟩
  have hExact : EqOn v (fun z : ℂ ↦ S z) univ := by
    intro z hz
    have hz' := hCurve hz
    rw [hSame] at hz'
    simpa only [NativeFrozenBubblePayload.affineMap,S,ContinuousMap.coe_mk] using hz'.symm
  have hRead := h.values
  rw [Finset.coe_empty,sdiff_empty] at hRead
  have hVals := (hRead.congr_right hExact).congr
    (G := fun n z ↦ signedStripPhysicalMap (u (σ n)).map
      (Complex.equivRealProdCLM (c n+(r n:ℂ)*z))) (by
    intro n z _
    change stripMap (u (σ n)).map (Complex.equivRealProdCLM (planeRescale (c n) (r n) z)) =
      stripMap (u (σ n)).map (Complex.equivRealProdCLM (c n+(r n:ℂ)*z))
    rw [planeRescale,Complex.real_smul])
  obtain ⟨R,hR₀,hA⟩ :=
    signed_square_native_single_sphere_leaf_excision ret (fun n ↦ (u (σ n)).map)
      (fun n ↦ (u (σ n)).atLower) (fun n ↦ (u (σ n)).atUpper)
      c r hR hClear S hVals ψ hψ Rmin hε
  refine ⟨R,hR₀,?_⟩
  have hClass : payload.frozenLabelledClass = PolygonClass.absolute (X := TopCat.of M) (stripLabels lo hi)
      (ContinuousMap.singularHomologyMap ℤ 2 S equatorRiemannSphereClass) := by
    rw [hSame]
    exact nativeFrozenSphereLabelledClass_eq_literal_absolute (lo := lo) (hi := hi) s hn ha
  filter_upwards [hA] with n hA'
  obtain ⟨w,hw₀,hw₁,hEnds,hExt,hNear,hEq⟩ := hA'
  exact ⟨w,hw₀,hw₁,hEnds,hExt,hNear,
    (continuation_polygonClass_eq_signedSquareClass (u (σ n))).trans
      (hEq.trans (congrArg (fun z ↦ signedSquareClass (stripLabels lo hi) false true w hw₀ hw₁ + z) hClass.symm))⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.native_fixed_continuation_exact_controlled_spherical_leaf_class_excision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.native_fixed_continuation_exact_controlled_spherical_leaf_class_excision
