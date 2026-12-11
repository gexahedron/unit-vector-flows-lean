module

public import JainFirst.Unconditional.RelativeContinuationFredholm.RawSection
public import JainFirst.Floer.ContinuationCore
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-! The exact finite coefficient of the selected section equals the
physical centre ACS on the closed strip, including both true traces.
The proof extends by equality on the dense open strip, not by altering
the state's small-displacement coefficients on either boundary. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {E H M Z X A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}


local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

omit [FiniteDimensional ℝ X] [ProperSpace E] [ProperSpace Z] in
theorem SpatialCoefficients.statePrincipal_eq_native_on_closedStrip
    (S : SpatialStripTube I (M := M) δ planes) (D : ContinuationData form)
    (C : SpatialCoefficients (Z := Z) S)
    (hNative : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      C.principal (C.background z, x) = S.continuationPrincipalInFrame D z x)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q)
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) S.radius, q (χ z, x) = i (S.tube (z,x))) :
    ∀ z ∈ closedStrip, C.statePrincipal z = S.continuationPrincipalInFrame D z 0 := by
  let x (z : Point) := S.tube (z, 0)
  let V (z : Point) := vertical q (χ z, 0)
  have hV : ContDiffOn ℝ ∞ V closedStrip :=
    (contDiff_vertical q hq).comp_contDiffOn (hχ.prodMk contDiffOn_const)
  have hIn (z : Point) (hz : z ∈ closedStrip) : Injective (V z) := by
    let e := S.tube_frame z 0 (mem_ball_self S.radius_pos)
    have h := vertical_matches_frame q S i i.contMDiff χ hq hRead hz (mem_ball_self S.radius_pos)
    intro v w hEq
    apply e.symm.injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (x z)
    exact (h v).symm.trans (hEq.trans (h w))
  let _ : Nonempty M := ⟨x (0,0)⟩
  obtain ⟨U, hU, hiU, _, normalize, hN, hleft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Ja := continuationSpatialAmbientStructure i normalize D.complexStructure
  have hJa : ContDiffOn ℝ ∞ Ja (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D.complexStructure hU i.contMDiff hN
  let X0 (z : Point) := q (χ z, 0)
  have hX0 : ContDiffOn ℝ ∞ X0 closedStrip :=
    hq.comp_contDiffOn (hχ.prodMk contDiffOn_const)
  have hJ0 : ContDiffOn ℝ ∞ (fun z : Point ↦ Ja (z, X0 z)) closedStrip :=
    hJa.comp (contDiffOn_id.prodMk hX0)
      (fun z hz ↦ ⟨mem_univ _, by
        change q (χ z, 0) ∈ U
        rw [hRead z hz 0 (mem_ball_self S.radius_pos)]
        exact hiU (mem_range_self _)⟩)
  let Φ (z : Point) := (JainFirst.Pairwise.cobordismFixedBoundary_smoothLeftInverse (V z)).comp ((Ja (z, X0 z)).comp (V z))
  have hΦ : ContDiffOn ℝ ∞ Φ closedStrip :=
    (JainFirst.Pairwise.contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV hIn).clm_comp (hJ0.clm_comp hV)
  have hEqual (z : Point) (hz : z ∈ closedStrip) :
      Φ z = S.continuationPrincipalInFrame D z 0 := by
    let h0 : (0 : E) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
    let e := S.tube_frame z 0 h0
    let di := mfderiv I 𝓘(ℝ, A) i (x z)
    have hV' (v : E) : V z v = di (e.symm v) :=
      vertical_matches_frame q S i i.contMDiff χ hq hRead hz h0 v
    have hl (v : TangentSpace I (x z)) :
        JainFirst.Pairwise.cobordismFixedBoundary_smoothLeftInverse (V z) (di v) = e v :=
      inverse_matches_frame q S i i.contMDiff χ hq hRead hz h0 (hIn z hz) v
    have hJa' (v : TangentSpace I (x z)) :
        Ja (z, i (x z)) (di v) = di (D.complexStructure.tangentEndomorphism (z, x z) v) :=
      continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure hU i.contMDiff hN
        (fun _ _ ↦ hiU (mem_range_self _)) hleft z (x z) v
    have hx : X0 z = i (x z) := hRead z hz 0 h0
    apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left h0]
    change JainFirst.Pairwise.cobordismFixedBoundary_smoothLeftInverse (V z) (Ja (z, X0 z) (V z v)) =
      e (D.complexStructure.tangentEndomorphism (z, x z) (e.symm v))
    rw [hx, hV', hJa', hl]
  have hOpen : EqOn C.statePrincipal Φ openStrip := by
    intro z hz
    exact (hNative z hz 0 (mem_ball_self S.radius_pos)).trans (hEqual z (Ioo_subset_Icc_self hz)).symm
  have hDense : closedStrip ⊆ closure openStrip := by
    have h₀ : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
    have h₁ : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [closedStrip]
    rw [h₀, closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), h₁]
  have hClosed : EqOn C.statePrincipal Φ closedStrip :=
    hOpen.of_subset_closure C.statePrincipal_smooth.continuousOn hΦ.continuousOn
      (fun _ hz ↦ Ioo_subset_Icc_self hz) hDense
  exact fun z hz ↦ (hClosed hz).trans (hEqual z hz)


omit [FiniteDimensional ℝ X] [ProperSpace E] [ProperSpace Z] in
theorem SpatialCoefficients.statePrincipal_eq_native_on_closedStrip_of_readoutTube
    (S T : SpatialStripTube I (M := M) δ planes) (D : ContinuationData form)
    (C : SpatialCoefficients (Z := Z) S)
    (hNative : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) T.radius,
      C.principal (C.background z, x) = T.continuationPrincipalInFrame D z x)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (χ : Point → X) (hχ : ContDiffOn ℝ ∞ χ closedStrip)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q)
    (hRead : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) T.radius, q (χ z, x) = i (T.tube (z,x))) :
    ∀ z ∈ closedStrip, C.statePrincipal z = T.continuationPrincipalInFrame D z 0 := by
  let x (z : Point) := T.tube (z, 0)
  let V (z : Point) := vertical q (χ z, 0)
  have hV : ContDiffOn ℝ ∞ V closedStrip :=
    (contDiff_vertical q hq).comp_contDiffOn (hχ.prodMk contDiffOn_const)
  have hIn (z : Point) (hz : z ∈ closedStrip) : Injective (V z) := by
    let e := T.tube_frame z 0 (mem_ball_self T.radius_pos)
    have h := vertical_matches_frame q T i i.contMDiff χ hq hRead hz (mem_ball_self T.radius_pos)
    intro v w hEq
    apply e.symm.injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (x z)
    exact (h v).symm.trans (hEq.trans (h w))
  let _ : Nonempty M := ⟨x (0,0)⟩
  obtain ⟨U, hU, hiU, _, normalize, hN, hleft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Ja := continuationSpatialAmbientStructure i normalize D.complexStructure
  have hJa : ContDiffOn ℝ ∞ Ja (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D.complexStructure hU i.contMDiff hN
  let X0 (z : Point) := q (χ z, 0)
  have hX0 : ContDiffOn ℝ ∞ X0 closedStrip :=
    hq.comp_contDiffOn (hχ.prodMk contDiffOn_const)
  have hJ0 : ContDiffOn ℝ ∞ (fun z : Point ↦ Ja (z, X0 z)) closedStrip :=
    hJa.comp (contDiffOn_id.prodMk hX0)
      (fun z hz ↦ ⟨mem_univ _, by
        change q (χ z, 0) ∈ U
        rw [hRead z hz 0 (mem_ball_self T.radius_pos)]
        exact hiU (mem_range_self _)⟩)
  let Φ (z : Point) := (JainFirst.Pairwise.cobordismFixedBoundary_smoothLeftInverse (V z)).comp ((Ja (z, X0 z)).comp (V z))
  have hΦ : ContDiffOn ℝ ∞ Φ closedStrip :=
    (JainFirst.Pairwise.contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV hIn).clm_comp (hJ0.clm_comp hV)
  have hEqual (z : Point) (hz : z ∈ closedStrip) :
      Φ z = T.continuationPrincipalInFrame D z 0 := by
    let h0 : (0 : E) ∈ ball 0 T.radius := mem_ball_self T.radius_pos
    let e := T.tube_frame z 0 h0
    let di := mfderiv I 𝓘(ℝ, A) i (x z)
    have hV' (v : E) : V z v = di (e.symm v) :=
      vertical_matches_frame q T i i.contMDiff χ hq hRead hz h0 v
    have hl (v : TangentSpace I (x z)) :
        JainFirst.Pairwise.cobordismFixedBoundary_smoothLeftInverse (V z) (di v) = e v :=
      inverse_matches_frame q T i i.contMDiff χ hq hRead hz h0 (hIn z hz) v
    have hJa' (v : TangentSpace I (x z)) :
        Ja (z, i (x z)) (di v) = di (D.complexStructure.tangentEndomorphism (z, x z) v) :=
      continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure hU i.contMDiff hN
        (fun _ _ ↦ hiU (mem_range_self _)) hleft z (x z) v
    have hx : X0 z = i (x z) := hRead z hz 0 h0
    apply ContinuousLinearMap.ext
    intro v
    simp only [SpatialStripTube.continuationPrincipalInFrame, dite_eq_left h0]
    change JainFirst.Pairwise.cobordismFixedBoundary_smoothLeftInverse (V z) (Ja (z, X0 z) (V z v)) =
      e (D.complexStructure.tangentEndomorphism (z, x z) (e.symm v))
    rw [hx, hV', hJa', hl]
  have hOpen : EqOn C.statePrincipal Φ openStrip := by
    intro z hz
    exact (hNative z hz 0 (mem_ball_self T.radius_pos)).trans (hEqual z (Ioo_subset_Icc_self hz)).symm
  have hDense : closedStrip ⊆ closure openStrip := by
    have h₀ : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp [openStrip]
    have h₁ : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext z; simp [closedStrip]
    rw [h₀, closure_prod_eq, closure_univ, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), h₁]
  have hClosed : EqOn C.statePrincipal Φ closedStrip :=
    hOpen.of_subset_closure C.statePrincipal_smooth.continuousOn hΦ.continuousOn
      (fun _ hz ↦ Ioo_subset_Icc_self hz) hDense
  exact fun z hz ↦ (hClosed hz).trans (hEqual z hz)

end JainFirst.Unconditional.RelativeContinuationFredholm
