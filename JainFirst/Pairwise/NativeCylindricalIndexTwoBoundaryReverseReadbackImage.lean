module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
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

/-- A compact set of exact centres, rather than a compact target,
provides one tolerance in the native metric for chart membership and
coordinate closeness. The displaced point need not lie in the compact set. -/
theorem exists_reverseReadback_nativeTolerance
    {M E : Type} [MetricSpace M] [NormedAddCommGroup E]
    {K O : Set M} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (F : M → E) (hF : ContinuousOn F O) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > (0 : ℝ), ∀ x ∈ K, ∀ y, dist y x < ε →
      y ∈ O ∧ F y - F x ∈ ball (0 : E) ρ := by
  obtain ⟨ε₀,hε₀,hThick⟩ := hK.exists_thickening_subset_open hO hKO
  have hE := hK.uniformContinuousAt_of_continuousAt F
    (fun x hx ↦ hF.continuousAt (hO.mem_nhds (hKO hx)))
    (Metric.dist_mem_uniformity hρ)
  obtain ⟨ε₁,hε₁,hE'⟩ := Metric.mem_uniformity_dist.1 hE
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,fun x hx y hxy ↦ ⟨?_,?_⟩⟩
  · exact hThick (Metric.mem_thickening_iff.2 ⟨x,hx,hxy.trans_le (min_le_left _ _)⟩)
  · have hFY : dist (F x) (F y) < ρ :=
      hE' (show dist x y < ε₁ by rw [dist_comm]; exact hxy.trans_le (min_le_right _ _)) hx
    rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
    exact hFY

section Image

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "A" => (X × Y × ℝ)

/-- The **same** finite chord-splice coordinate has a target readback
with arbitrarily small prescribed source radius. The trim is fixed,
and covers the growing overlap, not just the middle at a single length.
The output readback is a function of the displaced value *relative to
the literal zero of this map*. -/
theorem CompactNeckBall.exists_reverseReadout
    {a : C(Sq,X)} {b : C(Sq,Y)}
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      fiberDerivative (compactChordSplice F₀ F₁ eL eR)
        ((a (chordFinish,t),b (chordStart,t),β),(0 : E)) = 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ (V : Set A) (Q : A × E → E) (ρ T : ℝ),
      IsOpen V ∧ V ⊆ N.features ∧ 0 < ρ ∧ 0 ≤ T ∧
      ContDiffOn ℝ ∞ Q (V ×ˢ ball (0 : E) ρ) ∧
      (∀ q ∈ V, Q (q, 0) = 0) ∧
      (∀ q ∈ V, ∀ d ∈ ball (0 : E) ρ,
        Q (q,d) ∈ ball (0 : E) (min N.radius r) ∧
        compactChordSplice F₀ F₁ eL eR (q, Q (q,d)) =
          compactChordSplice F₀ F₁ eL eR (q, 0) + d) ∧
      ∀ (ℓ s : ℝ) (t : ChordInterval), |s| ≤ ℓ-T →
        (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ V := by
  let f (z : ChordInterval × ℝ) : A := (a (chordFinish,z.1),b (chordStart,z.1),z.2)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hf : Continuous f :=
    (a.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      ((b.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  have hKN : K ⊆ N.features := by
    rintro q ⟨⟨t,β⟩,hβ,rfl⟩
    exact N.endpoint_features t β hβ.2
  let O := N.features ×ˢ ball (0 : E) N.radius
  let F := compactChordSplice F₀ F₁ eL eR
  let H (p : A × E) := F p - F (p.1, 0)
  have hO : IsOpen O := N.features_isOpen.prod isOpen_ball
  have h0O (p : A × E) (hp : p ∈ O) : (p.1, (0 : E)) ∈ O :=
    ⟨hp.1,mem_ball_self N.radius_pos⟩
  have hH : ContDiffOn ℝ ∞ H O :=
    N.smooth.sub (N.smooth.comp (contDiffOn_fst.prodMk contDiffOn_const) h0O)
  have hKO : K ×ˢ ({0} : Set E) ⊆ O :=
    prod_mono hKN (singleton_subset_iff.mpr (mem_ball_self N.radius_pos))
  have hD (q : A) (hq : q ∈ K) : fiberDerivative H (q, 0) = 1 := by
    have hp : (q, (0 : E)) ∈ O := hKO ⟨hq, rfl⟩
    have hF := hasFDerivAt_fiberDerivative F (p := (q,(0 : E)))
      ((N.smooth _ hp).contDiffAt (hO.mem_nhds hp) |>.differentiableAt (by simp))
    have hH' := hasFDerivAt_fiberDerivative H (p := (q,(0 : E)))
      ((hH _ hp).contDiffAt (hO.mem_nhds hp) |>.differentiableAt (by simp))
    have he := hH'.unique (hF.sub_const (F (q,0)))
    rw [he]
    rcases hq with ⟨⟨t,β⟩,hβ,rfl⟩
    exact hEnd t β hβ.2
  obtain ⟨e, V₀, ρ, hρ, hV₀, hKV₀, hTarget, hSource, hSourceBound, hForward, hInverse⟩ :=
    exists_compact_fibreCoordinateInverse H hK hO hH hKO
      (fun q ↦ sub_self (F (q,0))) hD (lt_min N.radius_pos hr)
  let V := (V₀ ∩ N.features) ∩ (fun q : A ↦ (q,(0 : E))) ⁻¹' e.source
  have hV : IsOpen V := (hV₀.inter N.features_isOpen).inter
    (e.open_source.preimage (continuous_id.prodMk continuous_const))
  have hKV : K ⊆ V := fun q hq ↦ ⟨⟨hKV₀ hq,hKN hq⟩,hSource ⟨hq,rfl⟩⟩
  have hVTarget : V ×ˢ ball (0 : E) ρ ⊆ e.target := fun p hp ↦
    hTarget ⟨hp.1.1.1, hp.2⟩
  obtain ⟨T, hT, hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hV
    (fun t β hβ ↦ hKV ⟨(t,β),⟨mem_univ t,hβ⟩,rfl⟩)
  let Q : A × E → E := fun p ↦ (e.symm p).2
  refine ⟨V,Q,ρ,T,hV,fun q hq ↦ hq.1.2,hρ,hT,(hInverse.mono hVTarget).snd,?_,?_,?_⟩
  · intro q hq
    have hs : (q,(0 : E)) ∈ e.source := hq.2
    have hfwd : e (q,(0 : E)) = (q,0) := by rw [hForward]; simp [H]
    have h := e.left_inv hs
    rw [hfwd] at h
    exact congrArg Prod.snd h
  · intro q hq d hd
    let x := e.symm (q,d)
    have ht : (q,d) ∈ e.target := hVTarget ⟨hq,hd⟩
    have hs : x ∈ e.source := e.map_target ht
    have hi : (x.1,H x) = (q,d) := (hForward x).symm.trans (e.right_inv ht)
    have hfirst : x.1 = q := congrArg Prod.fst hi
    have hx : x = (q,Q (q,d)) := Prod.ext hfirst rfl
    refine ⟨(hSourceBound hs).2.2,?_⟩
    have hy : H x = d := congrArg Prod.snd hi
    rw [hx] at hy
    exact (sub_eq_iff_eq_add.1 hy).trans (add_comm _ _)
  · intro ℓ s t hs
    exact hTrim ℓ s t _ hs ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩

/-- The actual two aligned endpoint readouts give the identity at
every point of the full cutoff face. No new left/right frames are chosen. -/
theorem compactChordSplice_end_vertical_eq_id
    {a : C(Sq,X)} {b : C(Sq,Y)}
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hL : ∀ t : ChordInterval, (a (chordFinish,t), (0:E)) ∈ U₀ ∧
      (fiberDerivative F₀ (a (chordFinish,t),0)).comp eL.toContinuousLinearMap = 1)
    (hR : ∀ t : ChordInterval, (b (chordStart,t), (0:E)) ∈ U₁ ∧
      (fiberDerivative F₁ (b (chordStart,t),0)).comp eR.toContinuousLinearMap = 1)
    (t : ChordInterval) (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1) :
    fiberDerivative (compactChordSplice F₀ F₁ eL eR)
      ((a (chordFinish,t),b (chordStart,t),β),(0:E)) = 1 := by
  let q : A := (a (chordFinish,t),b (chordStart,t),β)
  have hlo := (hL t).1
  have hro := (hR t).1
  have hl := (hL t).2
  have hr := (hR t).2
  have hDL := ((hF₀ _ hlo).contDiffAt (hU₀.mem_nhds hlo)).differentiableAt (by simp)
  have hDR := ((hF₁ _ hro).contDiffAt (hU₁.mem_nhds hro)).differentiableAt (by simp)
  have hO : IsOpen (N.features ×ˢ ball (0:E) N.radius) :=
    N.features_isOpen.prod isOpen_ball
  have hp : (q,(0:E)) ∈ N.features ×ˢ ball (0:E) N.radius :=
    ⟨N.endpoint_features t β hβ,mem_ball_self N.radius_pos⟩
  have hD := ((N.smooth _ hp).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  have hInv (T : E →L[ℝ] E) (e : E ≃L[ℝ] E)
      (he : T.comp e.toContinuousLinearMap = 1) : T.IsInvertible := by
    refine ⟨e.symm,?_⟩
    ext x
    have h := DFunLike.congr_fun he (e.symm x)
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,one_apply_eq_self] using h.symm
  change fiberDerivative (compactChordSplice F₀ F₁ eL eR) (q,0) = 1
  rw [fiberDerivative_compactChordSplice_eq_jacobian F₀ F₁ eL eR hDL hDR hD
    (hInv _ eL hl) (hInv _ eR hr)]
  change β • (fiberDerivative F₀ (a (chordFinish,t),0)).comp eL.toContinuousLinearMap +
    (1-β) • (fiberDerivative F₁ (b (chordStart,t),0)).comp eR.toContinuousLinearMap = _
  rw [hl,hr,← add_smul]
  simp

/-- The actual smooth finite-feature family has a small nonlinear
vertical remainder after one common trim, with centre frame close to
identity. Both are proved from the original aligned endpoint data.
This does not compare any unrelated chart or completed operator. -/
theorem CompactNeckBall.exists_reverseTrace_control
    {a : C(Sq,X)} {b : C(Sq,Y)}
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      fiberDerivative (compactChordSplice F₀ F₁ eL eR)
        ((a (chordFinish,t),b (chordStart,t),β),(0:E)) = 1)
    {ε rCap : ℝ} (hε : 0 < ε) (hCap : 0 < rCap) :
    ∃ (V : Set A) (r T : ℝ), IsOpen V ∧ V ⊆ N.features ∧
      0 < r ∧ r ≤ N.radius ∧ r ≤ rCap ∧ 0 ≤ T ∧
      (∀ q ∈ V, let L := fiberDerivative (compactChordSplice F₀ F₁ eL eR) (q,0)
        ‖L - 1‖ < 1 / 2 ∧ ∀ x ∈ ball (0:E) r,
          ‖fderiv ℝ (fun v : E ↦ compactChordSplice F₀ F₁ eL eR (q,v)) x - L‖ ≤ ε) ∧
      ∀ (ℓ s : ℝ) (t : ChordInterval), |s| ≤ ℓ-T →
        (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s) ∈ V := by
  let f (z : ChordInterval × ℝ) : A := (a (chordFinish,z.1),b (chordStart,z.1),z.2)
  let K := f '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have hf : Continuous f :=
    (a.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
      ((b.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image hf
  let F := compactChordSplice F₀ F₁ eL eR
  let O := N.features ×ˢ ball (0:E) N.radius
  let D (p : A × E) := (fderivWithin ℝ F O p).comp (ContinuousLinearMap.inr ℝ A E)
  have hO : IsOpen O := N.features_isOpen.prod isOpen_ball
  have hD : ContinuousOn D O :=
    (N.smooth.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)).clm_comp continuousOn_const
  have hDE (p : A × E) (hp : p ∈ O) : D p = fiberDerivative F p := by
    change (fderivWithin ℝ F O p).comp _ = fiberDerivative F p
    rw [fiberDerivative, fderivWithin_of_mem_nhds (hO.mem_nhds hp)]
  let γ : ℝ := min (ε / 2) (1 / 2)
  have hγ : 0 < γ := lt_min (half_pos hε) (by norm_num)
  let U := O ∩ D ⁻¹' ball (1 : E →L[ℝ] E) γ
  have hU : IsOpen U := hD.isOpen_inter_preimage hO isOpen_ball
  have hKU : K ×ˢ ({0} : Set E) ⊆ U := by
    rintro ⟨q,x⟩ ⟨⟨⟨t,β⟩,hβ,rfl⟩,hx⟩
    have hx' : x = 0 := hx
    subst x
    have hp : (f (t,β),(0:E)) ∈ O :=
      ⟨N.endpoint_features t β hβ.2,mem_ball_self N.radius_pos⟩
    refine ⟨hp,?_⟩
    change D (f (t,β),0) ∈ ball 1 γ
    rw [hDE _ hp,show fiberDerivative F (f (t,β),0) = 1 from hEnd t β hβ.2]
    exact mem_ball_self hγ
  obtain ⟨V,Z,hV,hZ,hKV,h0Z,hVZ⟩ :=
    generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨r',hr',hrZ⟩ := Metric.mem_nhds_iff.1 (hZ.mem_nhds (h0Z rfl))
  let r := min r' (min N.radius rCap)
  have hr : 0 < r := lt_min hr' (lt_min N.radius_pos hCap)
  have hVU (q : A) (hq : q ∈ V) (x : E) (hx : x ∈ ball (0:E) r) :
      (q,x) ∈ U := hVZ ⟨hq,hrZ (ball_subset_ball (min_le_left _ _) hx)⟩
  have hVN : V ⊆ N.features := fun q hq ↦ (hVU q hq 0 (mem_ball_self hr)).1.1
  obtain ⟨T,hT,hTrim⟩ := exists_two_compactTails_mem_after_fixedTrim a b hV
    (fun t β hβ ↦ hKV ⟨(t,β),⟨mem_univ t,hβ⟩,rfl⟩)
  refine ⟨V,r,T,hV,hVN,hr,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),hT,?_,?_⟩
  · intro q hq
    have hpt₀ := hVU q hq 0 (mem_ball_self hr)
    have h₀ : ‖fiberDerivative F (q,0) - 1‖ < γ := by
      rw [← hDE _ hpt₀.1]
      exact mem_ball_iff_norm.1 hpt₀.2
    refine ⟨h₀.trans_le (min_le_right _ _),fun x hx ↦ ?_⟩
    have hpt := hVU q hq x hx
    have hm : ‖fiberDerivative F (q,x) - 1‖ < γ := by
      rw [← hDE _ hpt.1]
      exact mem_ball_iff_norm.1 hpt.2
    have hd := hasFDerivAt_fiberDerivative F (p := (q,x))
      ((N.smooth _ hpt.1).contDiffAt (hO.mem_nhds hpt.1) |>.differentiableAt (by simp))
    change ‖fderiv ℝ (fun v : E ↦ F (q,v)) x - fiberDerivative F (q,0)‖ ≤ ε
    rw [hd.fderiv]
    rw [show fiberDerivative F (q,x) - fiberDerivative F (q,0) =
      (fiberDerivative F (q,x) - 1) - (fiberDerivative F (q,0) - 1) by abel]
    have hSum := (norm_sub_le _ _).trans (add_le_add
      (hm.le.trans (min_le_left _ _)) (h₀.le.trans (min_le_left _ _)))
    exact hSum.trans_eq (by ring)
  · intro ℓ s t hs
    exact hTrim ℓ s t _ hs ⟨pregluingCutoff_nonneg s,pregluingCutoff_le_one s⟩

/-- Actual middle target points are read in the very same geometric
tube. The exact coordinate identity is that of the buffered physical
splice, and its middle chord, chart and cutoffs are not reselected. -/
theorem CompactNeckBall.exists_literal_middleReverseReadout
    {M : Type} [MetricSpace M]
    {a : C(Sq,X)} {b : C(Sq,Y)}
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      fiberDerivative (compactChordSplice F₀ F₁ eL eR)
        ((a (chordFinish,t),b (chordStart,t),β),(0:E)) = 1)
    (ψ : OpenPartialHomeomorph M E) (g : C(ChordInterval,M))
    (hChord : ∀ t, g t ∈ ψ.source) (Φ : ℝ → Point × E → M) {T₀ : ℝ}
    (hLiteral : ∀ ℓ s (t : ChordInterval), |s| ≤ 2 → |s| ≤ ℓ-T₀ →
      ∀ x ∈ ball (0:E) N.radius,
        Φ ℓ ((s,t.val),x) ∈ ψ.source ∧
        ψ (Φ ℓ ((s,t.val),x)) = compactChordSplice F₀ F₁ eL eR
          ((a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s),x))
    {r : ℝ} (hr : 0 < r) :
    ∃ (V : Set A) (Q : A × E → E) (ρ ε T : ℝ),
      IsOpen V ∧ 0 < ρ ∧ 0 < ε ∧ T₀ ≤ T ∧
      ContDiffOn ℝ ∞ Q (V ×ˢ ball (0 : E) ρ) ∧
      ∀ ℓ s (t : ChordInterval) (y : M), |s| ≤ 2 → |s| ≤ ℓ-T →
        dist y (g t) < ε → dist (Φ ℓ ((s,t.val),0)) (g t) < ε →
        let q := (a (stripParameter (s+ℓ),t),b (stripParameter (s-ℓ),t),pregluingCutoff s)
        let d := ψ y - ψ (Φ ℓ ((s,t.val),0))
        q ∈ V ∧ d ∈ ball (0:E) ρ ∧ y ∈ ψ.source ∧
        Q (q,d) ∈ ball (0:E) (min N.radius r) ∧ Φ ℓ ((s,t.val),Q (q,d)) = y := by
  obtain ⟨V,Q,ρ,T₁,hV,_,hρ,_,hQ,_,hRead,hTrim⟩ := N.exists_reverseReadout hEnd hr
  let T := max T₀ T₁
  obtain ⟨ε,hε,hClose⟩ := exists_reverseReadback_nativeTolerance
    (isCompact_range g.continuous) ψ.open_source
    (by rintro _ ⟨t,rfl⟩; exact hChord t) ψ ψ.continuousOn (half_pos hρ)
  refine ⟨V,Q,ρ,ε,T,hV,hρ,hε,le_max_left _ _,hQ,?_⟩
  intro ℓ s t y hs hsT hy hcentre q d
  have hs₀ : |s| ≤ ℓ-T₀ := hsT.trans (sub_le_sub_left (le_max_left _ _) _)
  have hs₁ : |s| ≤ ℓ-T₁ := hsT.trans (sub_le_sub_left (le_max_right _ _) _)
  have hq : q ∈ V := hTrim ℓ s t hs₁
  have hy' := hClose (g t) (mem_range_self t) y hy
  have hc' := hClose (g t) (mem_range_self t) (Φ ℓ ((s,t.val),0)) hcentre
  have hd : d ∈ ball (0:E) ρ := by
    apply mem_ball_zero_iff.mpr
    change ‖ψ y - ψ (Φ ℓ ((s,t.val),0))‖ < ρ
    have h₀ := mem_ball_zero_iff.mp hy'.2
    have h₁ := mem_ball_zero_iff.mp hc'.2
    have hEq : ψ y - ψ (Φ ℓ ((s,t.val),0)) =
        (ψ y - ψ (g t)) - (ψ (Φ ℓ ((s,t.val),0)) - ψ (g t)) := by abel
    rw [hEq]
    exact (norm_sub_le _ _).trans_lt (by linarith)
  obtain ⟨hsmall,hcoord⟩ := hRead q hq d hd
  have hZero := hLiteral ℓ s t hs hs₀ 0 (mem_ball_self N.radius_pos)
  have hDisplaced := hLiteral ℓ s t hs hs₀ (Q (q,d))
    (ball_subset_ball (min_le_left _ _) hsmall)
  refine ⟨hq,hd,hy'.1,hsmall,ψ.injOn hDisplaced.1 hy'.1 ?_⟩
  change compactChordSplice F₀ F₁ eL eR (q,Q (q,d)) = _ at hcoord
  rw [hDisplaced.2,hcoord,← hZero.2]
  dsimp only [d]
  abel

end Image

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseReadback_nativeTolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseReadback_nativeTolerance

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_reverseReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_reverseReadout

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.compactChordSplice_end_vertical_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.compactChordSplice_end_vertical_eq_id

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_reverseTrace_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_reverseTrace_control

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_literal_middleReverseReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CompactNeckBall.exists_literal_middleReverseReadout
