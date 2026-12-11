module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCapEndJets
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactEndAttachment
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-!
# The actual compact frozen end at an arbitrary retained cap

The end clock is ±(R+1), and data is the original ContinuationData at
the fixed parameter. Only its exact Hamiltonian and structure slices at
that clock are used. No AdmissibleContinuationFamily or cap-one operator
is substituted.

The physical frame gauge is reused from the original compact geometry;
its construction does not depend on the discarded clock coordinate of
the physical readout. The variational cancellation then uses the actual
Hamiltonian slice. These are end-operator inputs, not a Fredholm or
same-P attachment conclusion. This research source is uncompiled.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open NativeSelectedContinuationSection NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

variable {E H M A B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures E A
local notation "side" out => ite (out = true) chordStart chordFinish

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B₀]
  [FiniteDimensional ℝ B₁] [I.Boundaryless] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Literal retained compact tube evaluated at one actual end face. -/
theorem compactFrozenReadoutGeometry_at (R : ℝ)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool) :
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
    ContDiff ℝ ∞ q ∧ ∀ t : ℝ,
      q (χ t, (0 : E)) = i (u (side out, chordParameter t)) ∧
      vertical q (χ t, (0 : E)) = F.matrix (side out, chordParameter t) ∧
      Injective (vertical q (χ t, (0 : E))) := by
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
  have hq : ContDiff ℝ ∞ q := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  refine ⟨hq, ?_⟩
  intro t
  let pt : Square := (side out,chordParameter t)
  let x := cobordismFixedBoundaryFeature i u F.matrix pt
  have hV : vertical q (χ t, (0 : E)) = fiberDerivative T.smoothReadout (x, 0) := by
    have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (χ t, 0))
    have hT := hasFDerivAt_fiberDerivative T.smoothReadout
      (T.readout_smooth.differentiable (by simp) (x, 0))
    change fiberDerivative q (χ t, (0 : E)) = fiberDerivative T.smoothReadout (x, 0)
    exact hQ.unique hT
  have h0 := T.exact_readout pt 0 (mem_ball_self T.radius_pos)
  rw [T.center_eq] at h0
  exact ⟨h0.symm,hV.trans (T.center_deriv pt),hV.symm ▸
    T.readout_deriv_injective pt 0 (mem_ball_self T.radius_pos)⟩

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I.Boundaryless]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The frozen physical readout and the genuine transported coordinate
columns factor through the *same* chord tangent fibre at every time. -/
theorem exists_exactCompactFlowFrameGauge_at (R : ℝ)
    (P : StripData form) (hω : form.IsNondegenerate) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool)
    (hFace : ∀ τ : ChordInterval, u (side out, τ) = g.val τ)
    (hF : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : g.val chordStart ∈ ψ.source) :
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
    let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
    ∃ G : ℝ → E ≃L[ℝ] E,
      ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width ∧
      ∀ t ∈ Width,
        q (χ t, (0 : E)) = Y (t,0) ∧
        ∀ v, vertical q (χ t, (0 : E)) (G t v) = chartFibreFDeriv Y t 0 v := by
  obtain ⟨G, hG, hG', hGauge⟩ :=
    exists_exactCompactFlowFrameGauge P hω g i j₀ j₁ u F T out hFace hF ψ hx
  have hAt := (compactFrozenReadoutGeometry_at R i j₀ j₁ u F T out).2
  have hOld := (compactFrozenReadoutGeometry i j₀ j₁ u F T out).2
  refine ⟨G, hG, hG', ?_⟩
  intro t ht
  constructor
  · exact (hAt t).1.trans ((hOld t).1.symm.trans (hGauge t ht).1)
  · intro v
    rw [(hAt t).2.1, ← (hOld t).2.1]
    exact (hGauge t ht).2 v

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I.Boundaryless]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exists_actualCompactFrozenGauge_cancellation_at (R : ℝ)
    (P : StripData form) (hω : form.IsNondegenerate) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁)
    (data : ContinuationData form) (a₀ : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool)
    (hFace : ∀ τ : ChordInterval, u (side out, τ) = g.val τ)
    (hχ : ContDiffOn ℝ ∞ (compactContinuationFrozenFeatureAt R i u F.matrix out) Width)
    (hF : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width)
    (hEndH : ∀ t y, data.hamiltonian (((if out = true then -(R + 1) else R + 1),t),y) = P.hamiltonian (t,y))
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U)
    (hleft : LeftInverse normalize i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : g.val chordStart ∈ ψ.source) :
    let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let clock (p : Feature) := (p.1, p.2.1)
    let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
    let J := continuationSpatialAmbientStructure i normalize data.complexStructure
    let H (p : (HilbertParameters × Point) × A) :=
      continuationSpatialAmbientHamiltonian (form := form) i normalize data.hamiltonian (p.1.2, p.2)
    let JInf (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t, (0 : E))
    let ZInf (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t, x)) 0
    ∃ G : ℝ → E ≃L[ℝ] E,
      ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width ∧
      (∀ t ∈ Width, ∀ v, vertical q (χ t, (0 : E)) (G t v) = chartFibreFDeriv Y t 0 v) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : E,
        JInf t ((deriv (fun u ↦ (G u).toContinuousLinearMap) t) v) + ZInf t (G t v) = 0 := by
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let clock (p : Feature) := (p.1, p.2.1)
  let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
  let J := continuationSpatialAmbientStructure i normalize data.complexStructure
  let H (p : (HilbertParameters × Point) × A) :=
    continuationSpatialAmbientHamiltonian (form := form) i normalize data.hamiltonian (p.1.2, p.2)
  obtain ⟨hq,hGeom⟩ := compactFrozenReadoutGeometry_at R i j₀ j₁ u F T out
  obtain ⟨G,hG,hG',hGauge⟩ :=
    exists_exactCompactFlowFrameGauge_at R P hω g i j₀ j₁ u F T out hFace hF ψ hx
  refine ⟨G,hG,hG',fun t ht ↦ (hGauge t ht).2,?_⟩
  intro t ht
  have hn : Width ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have htc := Ioo_subset_Icc_self ht
  have hχt : ContDiffAt ℝ ∞ χ t := (hχ t htc).contDiffAt hn
  have hc : clock (χ t) = ((if out = true then -(R + 1) else R + 1),t) := by
    change ((if out = true then -(R + 1) else R + 1),(chordParameter t : ℝ)) = _
    rw [show (chordParameter t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one htc)]
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize data.complexStructure hU i.contMDiff hN
  have hH : ContDiffOn ℝ ∞
      (continuationSpatialAmbientHamiltonian (form := form) i normalize data.hamiltonian) (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientHamiltonian (form := form) i normalize hω i.contMDiff hN data.hamiltonian
  have hCentreEq : q (χ t,(0 : E)) = i (u (side out,chordParameter t)) := (hGeom t).1
  have h0U : q (χ t,(0 : E)) ∈ U := by
    rw [hCentreEq]
    exact hiU (mem_univ _)
  have hJt : DifferentiableAt ℝ (fun y ↦ J (clock (χ t), y)) (q (χ t,0)) := by
    have h := hJ.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy ↦ ⟨mem_univ (clock (χ t)),hy⟩)
    exact (h.differentiableOn (by simp) _ h0U).differentiableAt (hU.mem_nhds h0U)
  have hHt : DifferentiableAt ℝ (fun y ↦ H ((a₀,clock (χ t)),y)) (q (χ t,0)) := by
    have h := hH.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy ↦ ⟨mem_univ (clock (χ t)),hy⟩)
    exact (h.differentiableOn (by simp) _ h0U).differentiableAt (hU.mem_nhds h0U)
  have hY : ContDiffAt ℝ 2 Y (t, (0 : E)) :=
    (compactHamiltonianChordDisplacement_contDiffAt P hω i i.contMDiff _ t 0
      (compactChordDisplacementInitial_smoothAt ψ hx)).of_le (by simp)
  have hFlow (x : E) : chartBaseFDeriv Y t x 1 = H ((a₀,clock (χ t)),Y (t,x)) := by
    let y := chordFlow P 0 t (compactChordDisplacementInitial ψ (g.val chordStart) x)
    change chartBaseFDeriv Y t x 1 =
      continuationSpatialAmbientHamiltonian (form := form) i normalize data.hamiltonian (clock (χ t), i y)
    rw [hc, continuationSpatialAmbientHamiltonian_apply_inclusion _ _ _ hleft]
    have hEq : (fun p ↦ data.hamiltonian (((if out = true then -(R + 1) else R + 1),t),p)) =
        fun p ↦ P.hamiltonian (t,p) := funext (hEndH t)
    rw [hEq]
    have h := compactHamiltonianChordDisplacement_timeDerivative P hω i i.contMDiff
      normalize hleft (compactChordDisplacementInitial ψ (g.val chordStart)) t x
    change chartBaseFDeriv Y t x 1 =
      continuationSpatialAmbientHamiltonian (form := form) i normalize (ContinuationData.ofStripData P).hamiltonian ((0,t),i y) at h
    rw [continuationSpatialAmbientHamiltonian_apply_inclusion _ _ _ hleft] at h
    exact h
  have hCentre : (fun s : ℝ ↦ q (χ s, (0 : E))) =ᶠ[𝓝 t] (fun s ↦ Y (s,0)) := by
    filter_upwards [hn] with s hs
    exact (hGauge s hs).1
  have hFibre : ∀ᶠ s in 𝓝 t, ∀ v, vertical q (χ s, (0 : E)) (G s v) = chartFibreFDeriv Y s 0 v := by
    filter_upwards [hn] with s hs
    exact (hGauge s hs).2
  exact frozenReadout_variationalGauge_cancels q hq clock J H a₀ χ t hχt hJt hHt
    (hGeom t).2.2 Y hY (fun t ↦ (G t).toContinuousLinearMap)
    ((hG.differentiableOn (by simp) _ htc).differentiableAt hn)
    hCentre (Eventually.of_forall hFlow) hFibre

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I₀.Boundaryless] [I₁.Boundaryless]
  [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The projections must be the actual trace projections of this compact
frame, and the spectral gap must be the retained gap of this actual
full chord. No analytically regular end operator is an input. -/
theorem exists_compactEndAttachment_of_actualFrozenReadout_at (R : ℝ)
    (P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁) (lower upper : BraneData I M)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding lower.model lower.embedding)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding upper.model upper.embedding)
    (hg₀ : g.val (chordParameter 0) ∈ lower.support)
    (hg₁ : g.val (chordParameter 1) ∈ upper.support)
    {δ gap : ℝ} (hGap : δ < gap)
    (hSpec : EndSpectralRealization P lower upper (chordFlow P 0) g gap)
    (data : ContinuationData form) (a₀ : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool)
    (hFace : ∀ τ : ChordInterval, u (side out, τ) = g.val τ)
    (hχ : ContDiffOn ℝ ∞ (compactContinuationFrozenFeatureAt R i u F.matrix out) Width)
    (hF : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width)
    (hEndH : ∀ t y, data.hamiltonian (((if out = true then -(R + 1) else R + 1),t),y) = P.hamiltonian (t,y))
    (hEndJ : ∀ t y, data.complexStructure.tangentEndomorphism (((if out = true then -(R + 1) else R + 1),t),y) =
      P.complexStructure.tangentEndomorphism (t,y))
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hx : g.val chordStart ∈ ψ.source)
    (P₀ P₁ : Submodule ℝ E)
    (hP₀ : ∀ v, v ∈ P₀ ↔ lower.TangentAt (g.val (chordParameter 0))
      (F.frame (side out,chordParameter 0) v))
    (hP₁ : ∀ v, v ∈ P₁ ↔ upper.TangentAt (g.val (chordParameter 1))
      (F.frame (side out,chordParameter 1) v)) :
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let clock (p : Feature) := (p.1,p.2.1)
    let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
    let J := continuationSpatialAmbientStructure i normalize data.complexStructure
    let H (p : (HilbertParameters × Point) × A) :=
      continuationSpatialAmbientHamiltonian (form := form) i normalize data.hamiltonian (p.1.2, p.2)
    let Jp (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t, (0 : E))
    let Zp (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t,x)) 0
    Nonempty (NormalizedEndAttachment δ P₀ P₁ Jp Zp) := by
  let e := (partialChartFrame ψ (g.val chordStart) hx).symm
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let clock (p : Feature) := (p.1,p.2.1)
  let χ := compactContinuationFrozenFeatureAt R i u F.matrix out
  let J := continuationSpatialAmbientStructure i normalize data.complexStructure
  let H (p : (HilbertParameters × Point) × A) :=
    continuationSpatialAmbientHamiltonian (form := form) i normalize data.hamiltonian (p.1.2, p.2)
  let Jp (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t,(0 : E))
  let Zp (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t,x)) 0
  let N := compactEndNormalizedACS P hω.isNondegenerate (g.val chordStart) e
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
  obtain ⟨G,hG,hG',hVert,hCancel⟩ := exists_actualCompactFrozenGauge_cancellation_at R P hω.isNondegenerate g
    data a₀ i j₀ j₁ u F T out hFace hχ hF hEndH normalize hU hN hiU hleft ψ hx
  have hC := (compactFrozenReadoutGeometry_at R i j₀ j₁ u F T out).2
  have hY := (compactHamiltonianChordDisplacement_actualChord P hω.isNondegenerate g i i.contMDiff ψ hx).2
  have hC' (t : ℝ) (_ : t ∈ Width) : q (χ t,(0 : E)) = i (g.val (chordParameter t)) :=
    (hC t).1.trans (congrArg i (hFace (chordParameter t)))
  have hClock (t : ℝ) (ht : t ∈ Width) : clock (χ t) = ((if out = true then -(R + 1) else R + 1),t) := by
    change ((if out = true then -(R + 1) else R + 1),(chordParameter t : ℝ)) = _
    rw [congrArg Subtype.val (projIcc_of_mem zero_le_one ht)]
  have hJp := compactFrozenReadout_principal_intertwine P hω.isNondegenerate g a₀ i ψ hx normalize
    hU hN hiU hleft data ((if out = true then -(R + 1) else R + 1)) hEndJ q clock χ G hC' hClock (fun t _ ↦ (hC t).2.2) hVert
  have hTrue (t : ℝ) (ht : t ∈ Width) (v : E) :
      (F.frame (side out,chordParameter t) (G t v) : E) =
        chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t (e v) := by
    let y := g.val (chordParameter t)
    let Dᵢ := mfderiv I 𝓘(ℝ, A) i y
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
    change Dᵢ (F.frame (side out,chordParameter t) (G t v)) =
      Dᵢ (chordFlowTangentTransport P hω.isNondegenerate (g.val chordStart) t (e v))
    have he := F.matrix_eq (side out,chordParameter t) (G t v)
    have hf := congrArg (fun x : M ↦ mfderiv I 𝓘(ℝ,A) i x
      (show E from F.frame (side out,chordParameter t) (G t v))) (hFace (chordParameter t))
    exact (he.trans hf).symm.trans
      ((congrArg (fun D : E →L[ℝ] A ↦ D (G t v)) (hC t).2.1).symm.trans
        ((hVert t ht v).trans ((hY t ht).1 v)))
  let Q₀ := P₀.comap (G 0).toContinuousLinearMap.toLinearMap
  let Q₁ := P₁.comap (G 1).toContinuousLinearMap.toLinearMap
  obtain ⟨hQ₀,hG₀,hI₀,hTrace₀⟩ := compactNormalizedPlane_of_actualTrace P hω g 0 ⟨le_rfl,zero_le_one⟩ e
    lower hLag₀ hg₀ (F.frame (side out,chordParameter 0)) (G 0) P₀ hP₀ (hTrue 0 ⟨le_rfl,zero_le_one⟩)
  obtain ⟨hQ₁,hG₁,hI₁,hTrace₁⟩ := compactNormalizedPlane_of_actualTrace P hω g 1 ⟨zero_le_one,le_rfl⟩ e
    upper hLag₁ hg₁ (F.frame (side out,chordParameter 1)) (G 1) P₁ hP₁ (hTrue 1 ⟨zero_le_one,le_rfl⟩)
  exact ⟨{
    form := (hω.isNondegenerate.symplecticFormAt (g.val chordStart)).transport e.symm.toLinearEquiv
    J := N, Q₀ := Q₀, Q₁ := Q₁, Q₀_lag := hQ₀, Q₁_lag := hQ₁
    J_compatible := fun t _ ↦ compactEndNormalizedACS_compatible P hω (g.val chordStart) e t
    J_continuous := compactEndNormalizedACS_continuous P hω.isNondegenerate (g.val chordStart) e
    gap := gap, retained_lt_gap := hGap
    transverse := fun _ h ↦ compactEndNormalizedACS_shiftTransverse P hω g lower upper hSpec e Q₀ Q₁ hTrace₀ hTrace₁ h
    gauge := G, gauge_smooth := hG, inverse_smooth := hG'
    gauge_lower := hG₀, gauge_upper := hG₁, inverse_lower := hI₀, inverse_upper := hI₁
    principal_intertwines := fun t ht v ↦ (hJp t ht v).symm
    potential_cancels := hCancel }⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
