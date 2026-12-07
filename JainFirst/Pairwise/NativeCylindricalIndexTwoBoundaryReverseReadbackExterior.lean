module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackTrace
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedPhysicalPatches
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# Reverse readback on the literal cylindrical splice

The finite feature ball is opened in its target, not merely proved
injective in its source. Reverse traces use an estimate on both actual
branches. Actual strip tails are only used to produce regional
Sobolev membership: the tail constants and thresholds may depend on
the given strip and on its translation. There is deliberately no assertion
of uniform convergence in the growing weighted norm and no phase choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Pointwise Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

private theorem cylindricalReverse_product_eq_closedStrip :Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1) = closedStrip := by
  ext q
  exact ⟨fun hq ↦ hq.2, fun hq ↦ ⟨mem_univ _, hq⟩⟩

private theorem cylindricalReverse_uniqueDiffOn_closedStrip : UniqueDiffOn ℝ closedStrip := by
  rw [← cylindricalReverse_product_eq_closedStrip]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

section Translation

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem cylindricalReverse_closedStrip_vadd (c : ℝ) : (c, (0 : ℝ)) +ᵥ closedStrip = closedStrip := by
  rw [← Set.image_vadd]
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    change 0 + r.2 ∈ Icc (0 : ℝ) 1
    rw [zero_add]
    exact hr
  · intro hq
    refine ⟨(q.1 - c, q.2), hq, ?_⟩
    apply Prod.ext
    · change c + (q.1 - c) = q.1
      ring
    · change 0 + q.2 = q.2
      exact zero_add _

/-- Longitudinal translation of the closed strip preserves the within derivative. -/
private theorem cylindricalReverse_fderivWithin_translate (f : Point → W) (c : ℝ) (q : Point) :
    fderivWithin ℝ (fun p ↦ f (p.1 + c, p.2)) closedStrip q =
      fderivWithin ℝ f closedStrip (q.1 + c, q.2) := by
  have he (p : Point) : (p.1 + c, p.2) = p + (c, 0) := Prod.ext rfl (add_zero _).symm
  simp_rw [he]
  rw [fderivWithin_comp_add_right, cylindricalReverse_closedStrip_vadd]

end Translation

section Literal

variable {X Y E H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {δ : ℝ} {P R : Bool → ℝ → Submodule ℝ E}

/-- The buffered geometry fields `hCoord`, `hTargetInv`, `hLeft`
and `hRight` produce the *physical* coordinate identity needed by
reverse readback, including the two overlapping exterior branches. -/
theorem reverseReadback_directSplice_bufferedIdentity
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ R)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (v w : E)
    (hCoord : DirectSplice.coordinate ψ S T eL eR ℓ z v = w)
    (hTarget : DirectSplice.coordinate ψ S T eL eR ℓ z v ∈ ψ.target)
    (hLeft : z.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T ℓ z).1.IsInvertible ∧
      S.tube (z+(ℓ,0),eL v) ∈ ψ.source)
    (hRight : (1:ℝ) ≤ z.1 → (DirectSplice.fibreJacobian ψ S T ℓ z).2.IsInvertible ∧
      T.tube (z-(ℓ,0),eR v) ∈ ψ.source) :
    w ∈ ψ.target ∧ DirectSplice.tube ψ S T eL eR ℓ (z,v) = ψ.symm w := by
  refine ⟨by simpa only [hCoord] using hTarget,?_⟩
  rw [DirectSplice.tube_eq_buffered_chartCoordinate ψ S T eL eR ℓ z v hLeft hRight,hCoord]

/-- Specialize the target opening to the original direct splice, with
exact left/right inputs and the same length and weight. The middle
identity is provided by the retained neck geometry: both the actual
coordinate equation and its target-window inclusion are needed. -/
theorem exists_directSplice_middle_readback
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ R)
    (eL eR : E ≃L[ℝ] E)
    {a : C(Sq,X)} {b : C(Sq,Y)}
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {r₀ r₁ rChart : ℝ} (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      fiberDerivative (compactChordSplice F₀ F₁ eL eR)
        ((a (chordFinish,t),b (chordStart,t),β),(0:E)) = 1)
    (g : C(ChordInterval,M)) (hChord : ∀ t, g t ∈ ψ.source) {T₀ : ℝ}
    (hLiteral : ∀ ℓ s (t : ChordInterval), |s| ≤ 2 → |s| ≤ ℓ-T₀ →
      ∀ x ∈ ball (0:E) N.radius,
        let q := (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s)
        compactChordSplice F₀ F₁ eL eR (q,x) ∈ ψ.target ∧
        DirectSplice.tube ψ S T eL eR ℓ ((s,t.val),x) =
          ψ.symm (compactChordSplice F₀ F₁ eL eR (q,x)))
    {r : ℝ} (hr : 0 < r) :
    ∃ (V : Set (X × Y × ℝ)) (Q : (X × Y × ℝ) × E → E) (ρ ε U : ℝ),
      IsOpen V ∧ 0 < ρ ∧ 0 < ε ∧ T₀ ≤ U ∧
      ContDiffOn ℝ ∞ Q (V ×ˢ ball (0 : E) ρ) ∧
      ∀ ℓ s (t : ChordInterval) (y : M), |s| ≤ 2 → |s| ≤ ℓ-U →
        dist y (g t) < ε → dist (DirectSplice.tube ψ S T eL eR ℓ ((s,t.val),0)) (g t) < ε →
        let q := (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s)
        let d := ψ y - ψ (DirectSplice.tube ψ S T eL eR ℓ ((s,t.val),0))
        q ∈ V ∧ d ∈ ball (0:E) ρ ∧ y ∈ ψ.source ∧
        Q (q,d) ∈ ball (0:E) (min N.radius r) ∧
        DirectSplice.tube ψ S T eL eR ℓ ((s,t.val),Q (q,d)) = y := by
  apply N.exists_literal_middleReverseReadout hEnd ψ.toOpenPartialHomeomorph g hChord
    (DirectSplice.tube ψ S T eL eR) (T₀ := T₀) _ hr
  intro ℓ s t hs hTrim x hx
  obtain ⟨ht,he⟩ := hLiteral ℓ s t hs hTrim x hx
  rw [he]
  exact ⟨ψ.toOpenPartialHomeomorph.map_target ht,ψ.toOpenPartialHomeomorph.right_inv ht⟩

end Literal

section Exterior

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup A] [NormedSpace ℝ A]

local notation "endFilter" out => ite (out = true) (atBot : Filter ℝ) atTop

/-- Two independently translated actual maps, with the same physical
end, give a small raw ambient displacement jet on that exterior ray.
The selected positive rate is unchanged. The coefficient is allowed
to grow with each actual translation, as appropriate for membership
rather than convergence in the growing weight. -/
theorem exists_reverseExterior_ambientDifference_firstJetDecay
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (u v : Point → M)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ u closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ v closedStrip)
    (x : M) (out : Bool) (cu cv : ℝ) {rate : ℝ} (hRate : 0 < rate)
    (huEnd : CobordismFixedBoundaryEndReadoutJets I u x out rate)
    (hvEnd : CobordismFixedBoundaryEndReadoutJets I v x out rate) :
    let b : Point → A := fun z ↦ i (u (z.1+cu,z.2)) - i (v (z.1+cv,z.2))
    ∃ B > (0:ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ Icc (0:ℝ) 1,
      ‖b (s,t)‖ + ‖fderivWithin ℝ b closedStrip (s,t)‖ ≤ B * Real.exp (-(rate * |s|)) := by
  let τ (c : ℝ) (z : Point) : Point := (z.1+c,z.2)
  let f := (i ∘ u) ∘ τ cu
  let g := (i ∘ v) ∘ τ cv
  have hτ (c : ℝ) : ContDiff ℝ ∞ (τ c) :=
    (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  have hMap (c : ℝ) : MapsTo (τ c) closedStrip closedStrip := fun _ hz ↦ hz
  have hf : ContDiffOn ℝ ∞ f closedStrip :=
    ((hi.comp_contMDiffOn hu).contDiffOn).comp (hτ cu).contDiffOn (hMap cu)
  have hg : ContDiffOn ℝ ∞ g closedStrip :=
    ((hi.comp_contMDiffOn hv).contDiffOn).comp (hτ cv).contDiffOn (hMap cv)
  have hRead (w : Point → M)
      (hw : ContMDiffOn 𝓘(ℝ, Point) I ∞ w closedStrip)
      (hEnd : CobordismFixedBoundaryEndReadoutJets I w x out rate) (c : ℝ) :
      ∃ B > (0:ℝ), ∀ᶠ s in endFilter out, ∀ t ∈ Icc (0:ℝ) 1,
        ‖i (w (s+c,t)) - i x‖ +
          ‖fderivWithin ℝ ((i ∘ w) ∘ τ c) closedStrip (s,t)‖ ≤
          B * Real.exp (-(rate * |s|)) := by
    obtain ⟨B,hB,hJ⟩ := hEnd.firstJet i hi hw
    have hShift : Tendsto (fun s : ℝ ↦ s + c) (endFilter out) (endFilter out) := by
      cases out
      · exact tendsto_atTop_add_const_right atTop c tendsto_id
      · exact tendsto_atBot_add_const_right atBot c tendsto_id
    refine ⟨B * Real.exp (rate * |c|),mul_pos hB (Real.exp_pos _),?_⟩
    filter_upwards [hShift.eventually hJ] with s hs t ht
    have he := cylindricalReverse_fderivWithin_translate
      (i ∘ w) c (s,t)
    change fderivWithin ℝ ((i ∘ w) ∘ τ c) closedStrip (s,t) =
      fderivWithin ℝ (i ∘ w) closedStrip (s+c,t) at he
    rw [he]
    have htri : |s| ≤ |s+c| + |c| := by
      simpa only [add_neg_cancel_right,abs_neg] using abs_add_le (s+c) (-c)
    have hExp : Real.exp (-rate * |s+c|) ≤
        Real.exp (rate * |c|) * Real.exp (-(rate * |s|)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left htri hRate.le])
    exact (hs t ht).2.trans
      ((mul_le_mul_of_nonneg_left hExp hB.le).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨Bu,hBu,huJ⟩ := hRead u hu huEnd cu
  obtain ⟨Bv,hBv,hvJ⟩ := hRead v hv hvEnd cv
  refine ⟨Bu+Bv,add_pos hBu hBv,?_⟩
  filter_upwards [huJ,hvJ] with s hsU hsV t ht
  let z : Point := (s,t)
  have hz : z ∈ closedStrip := ht
  change ‖f z - g z‖ + ‖fderivWithin ℝ (f-g) closedStrip z‖ ≤ _
  rw [fderivWithin_sub
    (cylindricalReverse_uniqueDiffOn_closedStrip z hz)
    (hf.differentiableOn (by simp) z hz) (hg.differentiableOn (by simp) z hz)]
  have heq : f z - g z = (f z - i x) - (g z - i x) := by abel
  rw [heq,add_mul]
  have hA := add_le_add (norm_sub_le (f z-i x) (g z-i x))
    (norm_sub_le (fderivWithin ℝ f closedStrip z) (fderivWithin ℝ g closedStrip z))
  have hU := hsU t ht
  have hV := hsV t ht
  change ‖f z - i x‖ + ‖fderivWithin ℝ f closedStrip z‖ ≤ _ at hU
  change ‖g z - i x‖ + ‖fderivWithin ℝ g closedStrip z‖ ≤ _ at hV
  exact hA.trans (by linarith only [hU,hV])

end Exterior

section ExteriorImage

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Sq,M)} {A : C(Sq,E →L[ℝ] W)}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
local notation "Feature" => CobordismFixedBoundaryFeatures E W

/-- Uniform exterior inverse of the *given* completed component tube,
read in the common splice fibre using the existing frame change `e`.
It is pointwise in the native target, so a nearby strip is required to
be close to this centre only on the particular exterior piece. -/
theorem exists_reverseExterior_sameTube_readout
    (C : CobordismFixedBoundaryCompactTube i j₀ j₁ center A)
    (S : SpatialStripTube I (M := M) δ planes) (hS : S.compactTube = C.tube)
    (e : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∃ (U : Set Feature) (Q : Feature × W → E) (ρ ε : ℝ),
      IsOpen U ∧ range (cobordismFixedBoundaryFeature i center A) ⊆ U ∧
      0 < ρ ∧ 0 < ε ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0:W) ρ) ∧
      (∀ q : Sq, Q (cobordismFixedBoundaryFeature i center A q,0) = 0) ∧
      ∀ (z : Point) (y : M), dist y (stripMap center z) < ε →
        let q := (stripParameter z.1,chordParameter z.2)
        let d := i y - i (center q)
        let v := Q (cobordismFixedBoundaryFeature i center A q,d)
        ‖d‖ ≤ ρ/2 ∧ v ∈ ball (0:E) r ∧ e v ∈ ball (0:E) C.radius ∧
        S.tube (z,e v) = y := by
  let c : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨U,Q₀,ρ,hU,hKU,hρ,hQ₀,hZero,hNative⟩ :=
    C.exists_nativeDisplacementRecovery (div_pos hr hc)
  let Q : Feature × W → E := fun x ↦ e.symm (Q₀ x)
  obtain ⟨ε,hε,hClose⟩ := exists_reverseReadback_nativeTolerance
    (isCompact_range center.continuous) isOpen_univ (subset_univ _)
    i i.contMDiff.continuous.continuousOn (half_pos hρ)
  refine ⟨U,Q,ρ,ε,hU,hKU,hρ,hε,e.symm.contDiff.comp_contDiffOn hQ₀,
    fun q ↦ by simp only [Q,hZero q,map_zero],?_⟩
  intro z y hy q d v
  have hDist : dist y (center q) < ε := hy
  have hd : ‖d‖ < ρ/2 := mem_ball_zero_iff.mp
    (hClose (center q) (mem_range_self q) y hDist).2
  obtain ⟨hNorm,hEq⟩ := hNative q y (mem_ball_zero_iff.mpr (hd.trans (by linarith)))
  have he : e v = Q₀ (cobordismFixedBoundaryFeature i center A q,d) := by
    exact e.apply_symm_apply _
  have hB : ‖Q₀ (cobordismFixedBoundaryFeature i center A q,d)‖ < r/c :=
    mem_ball_zero_iff.mp (ball_subset_ball (min_le_right _ _) hNorm)
  refine ⟨hd.le,?_,?_,?_⟩
  · apply mem_ball_zero_iff.mpr
    have h : ‖v‖ ≤ c * ‖Q₀ (cobordismFixedBoundaryFeature i center A q,d)‖ := by
      exact (e.symm.toContinuousLinearMap.le_opNorm
        (Q₀ (cobordismFixedBoundaryFeature i center A q,d))).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    have hCancel : c * (r/c) = r := by field_simp
    exact h.trans_lt ((mul_lt_mul_of_pos_left hB hc).trans_eq hCancel)
  · rw [he]
    exact ball_subset_ball (min_le_left _ _) hNorm
  · rw [← S.compactTube_pullback, hS, he]
    exact hEq

/-- Reverse trace on either original compact component, in its own
exact completed trace field. This does not impose a Darboux chart on
the exterior half-strip. -/
theorem exists_reverseExterior_sameTube_traceTolerance
    [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
    [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
    (Fr : CobordismFixedBoundaryAmbientFrame i center)
    (C : CobordismFixedBoundaryCompactTube i j₀ j₁ center Fr.matrix)
    (h₀ : ∀ s, center (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, center (s,chordFinish) ∈ range j₁) :
    ∃ ε > (0:ℝ), ∀ (side : Bool) (s : ℝ) (x : E), x ∈ ball (0:E) C.radius →
      let q := (stripParameter s, if side then chordFinish else chordStart)
      C.tube (q,x) ∈ (if side then range j₁ else range j₀) →
      ‖i (C.tube (q,x)) - i (center q)‖ < ε →
      x ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ center Fr.frame h₀ h₁ side s := by
  obtain ⟨ε,hε,hLeft,hRight⟩ := C.exists_twoSidedNativeTrace_iff Fr h₀ h₁
  refine ⟨ε,hε,?_⟩
  intro side s x hx
  cases side
  · intro q hside hsmall
    let x₀ := (h₀ (stripParameter s)).choose
    have hx₀ : j₀ x₀ = center (stripParameter s,chordStart) := (h₀ _).choose_spec
    exact (hLeft (stripParameter s) x₀ hx₀ x hx (mem_ball_zero_iff.mpr hsmall)).1 hside
  · intro q hside hsmall
    let x₁ := (h₁ (stripParameter s)).choose
    have hx₁ : j₁ x₁ = center (stripParameter s,chordFinish) := (h₁ _).choose_spec
    exact (hRight (stripParameter s) x₁ hx₁ x hx (mem_ball_zero_iff.mpr hsmall)).1 hside

end ExteriorImage

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseReadback_directSplice_bufferedIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseReadback_directSplice_bufferedIdentity

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_directSplice_middle_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_directSplice_middle_readback

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_ambientDifference_firstJetDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_ambientDifference_firstJetDecay

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_sameTube_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_sameTube_readout

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_sameTube_traceTolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_sameTube_traceTolerance
