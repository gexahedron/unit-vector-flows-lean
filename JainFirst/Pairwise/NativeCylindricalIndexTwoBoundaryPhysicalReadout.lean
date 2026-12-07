module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedCorrection
public import JainFirst.Floer.StripParameterTopology
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Local finite readout for the original curved cylindrical preglue.
Unlike a global product model, the Darboux chart and the two genuine
exterior parameter readouts need only hold on their own physical germs. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

section LocalInverse

variable {P A E B : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem contDiffWithinAt_of_localPhysicalReadout {H : A × E → B}
    {a : P → A} {x : P → E} {y : P → B} {K : Set P} {p : P}
    (hp : p ∈ K) (ha : ContDiffWithinAt ℝ ∞ a K p) (hx : ContinuousWithinAt x K p)
    (hy : ContDiffWithinAt ℝ ∞ y K p) (hH : ContDiffAt ℝ ∞ H (a p,x p))
    (heq : y =ᶠ[𝓝[K] p] fun q ↦ H (a q, x q))
    (R : B →L[ℝ] E) (hR : ∀ v, R (fderiv ℝ H (a p, x p) (0, v)) = v) :
    ContDiffWithinAt ℝ ∞ x K p := by
  let q := (a p, x p)
  let L : A →L[ℝ] E :=
    R.comp ((fderiv ℝ H q).comp (ContinuousLinearMap.inl ℝ A E))
  let F : A × E → A × E := fun z ↦ (z.1, R (H z))
  let e : (A × E) ≃L[ℝ] (A × E) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (z.1, L z.1 + z.2)
          invFun := fun z ↦ (z.1, z.2 - L z.1)
          left_inv := fun ⟨v, w⟩ ↦ by simp
          right_inv := fun ⟨v, w⟩ ↦ by simp
          map_add' := fun v w ↦ by ext <;> simp [add_assoc, add_left_comm, add_comm]
          map_smul' := fun c v ↦ by ext <;> simp [smul_add] }
      continuous_toFun := continuous_fst.prodMk ((L.continuous.comp continuous_fst).add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub (L.continuous.comp continuous_fst)) }
  have he : e.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ A E).prod (R.comp (fderiv ℝ H q)) := by
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨v, w⟩
    refine Prod.ext rfl ?_
    change L v + w = R (fderiv ℝ H q (v, w))
    have hsplit : (v, w) = ((v, (0 : E)) : A × E) + (0, w) := by simp
    rw [hsplit, map_add, map_add]
    exact congrArg (L v + ·) (hR w).symm
  have hF : ContDiffAt ℝ ∞ F q :=
    contDiffAt_fst.prodMk (R.contDiff.contDiffAt.comp q hH)
  have hD : DifferentiableAt ℝ H q := hH.differentiableAt (by simp)
  have hd : HasFDerivAt F e.toContinuousLinearMap q := by
    rw [he]
    exact (ContinuousLinearMap.fst ℝ A E).hasFDerivAt.prodMk
      (R.hasFDerivAt.comp q hD.hasFDerivAt)
  let i := hF.toOpenPartialHomeomorph F hd (by simp)
  have hi : ContDiffAt ℝ ∞ i.symm (F q) := hF.to_localInverse hd (by simp)
  have hs : q ∈ i.source := hF.mem_toOpenPartialHomeomorph_source hd (by simp)
  let g : P → A × E := fun w ↦ (a w, R (y w))
  have hg : ContDiffWithinAt ℝ ∞ g K p :=
    ha.prodMk (R.contDiff.contDiffAt.comp_contDiffWithinAt p hy)
  have hg₀ : g p = F q := congrArg (fun z ↦ (a p, R z)) (heq.eq_of_nhdsWithin hp)
  have hc := (hi.comp_contDiffWithinAt_of_eq p hg hg₀).snd
  apply hc.congr_of_eventuallyEq_of_mem _ hp
  have hnear : ∀ᶠ w in 𝓝[K] p, (a w, x w) ∈ i.source :=
    (ha.continuousWithinAt.prodMk hx).eventually (i.open_source.mem_nhds hs)
  filter_upwards [hnear,heq] with w hw hEq
  have hg' : g w = i (a w, x w) := congrArg (fun z ↦ (a w, R z)) hEq
  exact (congrArg Prod.snd (hg' ▸ i.left_inv hw : i.symm (g w) = (a w, x w))).symm

end LocalInverse

section MiddleReadout

local notation "Point" => (ℝ × ℝ)
local instance physicalReadoutFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- Smoothness in the literal middle Darboux chart gives smoothness of the
actual completed coordinate field at an arbitrary closed-strip point,
including either curved edge. The finite readout need not be extended
outside its chart/domain; the actual displaced derivative is inverted
at the given small state, not just at the centre state. -/
theorem cylindricalMiddle_value_smooth_of_chartMap
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (Λ : Z × E → E) (q : Point → Z) {z : Point} (hz : z ∈ closedStrip)
    (hq : ContDiffWithinAt ℝ ∞ q closedStrip z)
    (hΛ : ContDiffAt ℝ ∞ Λ (q z,U.fullBoundedValue x z))
    (hInv : (fiberDerivative Λ (q z,U.fullBoundedValue x z)).IsInvertible)
    (hRead : ψ ∘ stripMap (U.map x) =ᶠ[𝓝[closedStrip] z]
      fun w ↦ Λ (q w,U.fullBoundedValue x w))
    (hMap : ContMDiffWithinAt 𝓘(ℝ,Point) I ∞ (stripMap (U.map x)) closedStrip z)
    (hSource : stripMap (U.map x) z ∈ ψ.source) :
    ContDiffWithinAt ℝ ∞ (U.fullBoundedValue x : Point → E) closedStrip z := by
  have hSmoothChart := (ψ.contMDiffOn _ hSource).contMDiffAt (ψ.open_source.mem_nhds hSource)
  have hψ := (hSmoothChart.comp_contMDiffWithinAt z hMap).contDiffWithinAt
  have hLeft (v : E) :
      (fiberDerivative Λ (q z,U.fullBoundedValue x z)).inverse
        (fderiv ℝ Λ (q z,U.fullBoundedValue x z) (0,v)) = v := by
    change (fiberDerivative Λ (q z,U.fullBoundedValue x z)).inverse
      (fiberDerivative Λ (q z,U.fullBoundedValue x z) v) = v
    exact hInv.inverse_apply_self v
  exact contDiffWithinAt_of_localPhysicalReadout hz hq
    (U.fullBoundedValue x).continuous.continuousWithinAt hψ hΛ hRead _ hLeft

/-- The buffered original compact neck readout really supplies the above
local inverse on the exact completed tube. Both seams are inside the
buffer, so this also recovers the original coordinate field at seam
points without a separate smoothness or replacement-tube assumption. -/
theorem cylindricalMiddle_value_smooth_of_bufferedReadout [FiniteDimensional ℝ E]
    [BoundarylessManifold I M]
    {P Q : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4) (hx : x ∈ U.region)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ)
    (hTube : U.tube = DirectSplice.tube ψ S T eL eR ℓ)
    (Λ : Z × E → E) (q : Point → Z) {z : Point} (hz : z ∈ closedStrip)
    (hq : ContDiffWithinAt ℝ ∞ q closedStrip z)
    (hΛ : ContDiffAt ℝ ∞ Λ (q z,U.fullBoundedValue x z))
    (hInv : (fiberDerivative Λ (q z,U.fullBoundedValue x z)).IsInvertible)
    (hGeom : ∀ᶠ w in 𝓝[closedStrip] z, ∀ b ∈ ball (0 : E) U.radius,
      DirectSplice.coordinate ψ S T eL eR ℓ w b = Λ (q w,b) ∧ Λ (q w,b) ∈ ψ.target ∧
        (w.1 ≤ -1 → (DirectSplice.fibreJacobian ψ S T ℓ w).1.IsInvertible ∧
          S.tube (w+(ℓ,0),eL b) ∈ ψ.source) ∧
        (1 ≤ w.1 → (DirectSplice.fibreJacobian ψ S T ℓ w).2.IsInvertible ∧
          T.tube (w-(ℓ,0),eR b) ∈ ψ.source))
    (hMap : ContMDiffWithinAt 𝓘(ℝ,Point) I ∞ (stripMap (U.map x)) closedStrip z) :
    ContDiffWithinAt ℝ ∞ (U.fullBoundedValue x : Point → E) closedStrip z := by
  have hPoint (w : Point) (hw : w ∈ closedStrip) :
      U.fullBoundedValue x w ∈ ball (0 : E) U.radius := by
    rw [U.fullBoundedValue_apply]
    exact U.value_ball hx _
  have hBoth : ∀ᶠ w in 𝓝[closedStrip] z,
      stripMap (U.map x) w = ψ.symm (Λ (q w,U.fullBoundedValue x w)) ∧
        Λ (q w,U.fullBoundedValue x w) ∈ ψ.target := by
    filter_upwards [hGeom,self_mem_nhdsWithin] with w hG hw
    obtain ⟨hRead,hTarget,hLeft,hRight⟩ := hG _ (hPoint w hw)
    have h := DirectSplice.tube_eq_buffered_chartCoordinate ψ S T eL eR ℓ w (U.fullBoundedValue x w)
      hLeft hRight
    refine ⟨?_,hTarget⟩
    have hTubeAt : stripMap (U.map x) w = U.tube (w,U.fullBoundedValue x w) := by
      rw [U.stripMap_eq_tube hx hw, U.fullBoundedValue_apply]
      exact congrArg (fun z : ClosedStripDomain ↦ U.tube (w, U.value x z))
        (Subtype.ext (closedStripValuePoint_coe hw)).symm
    rw [hTubeAt,hTube,h,hRead]
  have hBoth₀ := hBoth.self_of_nhdsWithin hz
  have hSource : stripMap (U.map x) z ∈ ψ.source := by
    rw [hBoth₀.1]
    exact ψ.map_target hBoth₀.2
  have hRead : ψ ∘ stripMap (U.map x) =ᶠ[𝓝[closedStrip] z]
      fun w ↦ Λ (q w,U.fullBoundedValue x w) := hBoth.mono fun w h ↦ by
    rw [Function.comp_apply,h.1]
    change ψ.toPartialEquiv (ψ.toPartialEquiv.symm _) = _
    exact ψ.toPartialEquiv.right_inv h.2
  exact cylindricalMiddle_value_smooth_of_chartMap U x ψ Λ q hz hq hΛ hInv hRead hMap hSource

end MiddleReadout

section ExteriorReadout

local notation "Point" => (ℝ × ℝ)
local instance physicalExteriorFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- For either genuine exterior, a smooth physical map in the original
embedded readout gives the same completed coordinate field. The derivative
at the original displaced value is injective; a fixed left inverse at that
point suffices without requiring a global inverse. -/
theorem cylindricalExterior_value_smooth_of_originalReadout [FiniteDimensional ℝ W]
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W) (F : X × E → W) (hF : ContDiff ℝ ∞ F)
    (a : Point → X) (e : E ≃L[ℝ] E) {z : Point} (hz : z ∈ closedStrip)
    (ha : ContDiffWithinAt ℝ ∞ a closedStrip z)
    (hInj : Injective (fiberDerivative F (a z,e (U.fullBoundedValue x z))))
    (hRead : i ∘ stripMap (U.map x) =ᶠ[𝓝[closedStrip] z]
      fun w ↦ F (a w,e (U.fullBoundedValue x w)))
    (hMap : ContMDiffWithinAt 𝓘(ℝ,Point) I ∞ (stripMap (U.map x)) closedStrip z) :
    ContDiffWithinAt ℝ ∞ (U.fullBoundedValue x : Point → E) closedStrip z := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ξ : Point → E := U.fullBoundedValue x
  let H : X × E → W := F ∘ fun p ↦ (p.1,e p.2)
  have hH : ContDiff ℝ ∞ H := hF.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))
  have hVert : fiberDerivative H (a z,ξ z) =
      (fiberDerivative F (a z,e (ξ z))).comp e.toContinuousLinearMap := by
    have h₀ := hasFDerivAt_fiberDerivative H (hH.differentiable (by simp) (a z,ξ z))
    have h₁ := hasFDerivAt_fiberDerivative F (hF.differentiable (by simp) (a z,e (ξ z)))
    exact h₀.unique (h₁.comp (ξ z) e.toContinuousLinearMap.hasFDerivAt)
  have hVertInj : Injective (fiberDerivative H (a z,ξ z)) := by
    rw [hVert]
    exact hInj.comp e.injective
  obtain ⟨R,hR⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hVertInj
  have hi := (i.contMDiff.contMDiffAt.comp_contMDiffWithinAt z hMap).contDiffWithinAt
  exact contDiffWithinAt_of_localPhysicalReadout hz ha
    (U.fullBoundedValue x).continuous.continuousWithinAt hi hH.contDiffAt hRead R (fun v ↦ hR v)

end ExteriorReadout

section Ends

local notation "Point" => (ℝ × ℝ)
local instance physicalEndsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes P Q : Bool → ℝ → Submodule ℝ E}

/-- The exact nonlinear preglue tube preserves the full outer chord
parameterizations for every state in its completed carrier. This follows
by continuation to each compact end of the literal outer plateau; no
coordinate decay, no smooth solution, and no energy hypothesis are
needed for this endpoint identity. -/
theorem cylindricalSplice_compactMap_outerEnds [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ)
    (hTube : U.tube = DirectSplice.tube ψ S T eL eR ℓ) :
    (∀ t, U.map x (chordStart,t) = S.map 0 (chordStart,t)) ∧
    (∀ t, U.map x (chordFinish,t) = T.map 0 (chordFinish,t)) := by
  have hC {p : Bool → ℝ → Submodule ℝ E} (V : SpatialStripTube I (M := M) δ p) (t : ChordInterval) :
      Continuous (fun q : ChordInterval ↦ V.compactTube ((q,t),0)) := by
    have hc : Continuous (fun q : ChordInterval ↦ ((q,t),(0 : E))) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_const
    exact continuousOn_univ.mp (V.compactTube_continuous.comp hc.continuousOn
      (fun _ _ ↦ ⟨mem_univ _,mem_ball_self (x := (0 : E)) V.radius_pos⟩))
  constructor
  · intro t
    rw [U.map_at_start,S.map_zero]
    have h₀ := ((hC U t).continuousAt.tendsto).comp Floer.stripParameter_tendsto_atBot
    have h₁ := ((hC S t).continuousAt.tendsto).comp (Floer.stripParameter_tendsto_atBot.comp
      (tendsto_atBot_add_const_right atBot ℓ tendsto_id))
    apply tendsto_nhds_unique_of_eventuallyEq h₀ h₁
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with s hs
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change U.compactTube ((stripParameter s,t),0) = S.compactTube ((stripParameter (s+ℓ),t),0)
    rw [← ht,U.compactTube_pullback (s,(t : ℝ)) (0 : E),hTube,
      DirectSplice.tube_left ψ S T eL eR ℓ (z := (s,(t : ℝ))) (0 : E) hs,map_zero,Prod.mk_add_mk,add_zero]
    exact (S.compactTube_pullback (s+ℓ,(t : ℝ)) (0 : E)).symm
  · intro t
    rw [U.map_at_finish,T.map_zero]
    have h₀ := ((hC U t).continuousAt.tendsto).comp Floer.stripParameter_tendsto_atTop
    have h₁ := ((hC T t).continuousAt.tendsto).comp (Floer.stripParameter_tendsto_atTop.comp
      (tendsto_atTop_add_const_right atTop (-ℓ) tendsto_id))
    apply tendsto_nhds_unique_of_eventuallyEq h₀ h₁
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change U.compactTube ((stripParameter s,t),0) = T.compactTube ((stripParameter (s+(-ℓ)),t),0)
    rw [← ht,U.compactTube_pullback (s,(t : ℝ)) (0 : E),hTube,
      DirectSplice.tube_right ψ S T eL eR ℓ (z := (s,(t : ℝ))) (0 : E) hs,map_zero,Prod.mk_sub_mk,sub_zero]
    simpa only [sub_eq_add_neg] using (T.compactTube_pullback (s-ℓ,(t : ℝ)) (0 : E)).symm

end Ends

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalMiddle_value_smooth_of_chartMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalMiddle_value_smooth_of_chartMap

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalMiddle_value_smooth_of_bufferedReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalMiddle_value_smooth_of_bufferedReadout

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalExterior_value_smooth_of_originalReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalExterior_value_smooth_of_originalReadout

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_compactMap_outerEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_compactMap_outerEnds
