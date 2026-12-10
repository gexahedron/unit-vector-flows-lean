module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
public import JainFirst.Native.StripAnalysis.FibreGaugeConjugacy
public import JainFirst.Native.BlockF2FibreFieldBounds
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Actual weighted identifications between bounded physical frames

Two compact ambient frames of the same original strip determine inverse
fibre maps.  Bounds on their spatial first derivatives give bounded maps
on the full weighted raw first jets.  The maps preserve the literal lower
and upper tangent planes and use the same weight.

The final theorem transfers Fredholmness and the index through an exact
completed operator identity.  A consumer must still prove that its actual
residual derivatives satisfy this identity; the frame construction alone
does not identify the index of a separately selected continuation packet.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIdentityFace

open Floer JainFirst.Pairwise NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict openStrip : Measure Point)

section Frames

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W} {u : C(Square, M)}
  (F G : CobordismFixedBoundaryAmbientFrame i u)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A physical ambient frame is injective at every original point. -/
theorem ambientFrame_matrix_injective (q : Square) :
    Injective (F.matrix q) := by
  intro v w h
  rw [F.matrix_eq, F.matrix_eq] at h
  exact (F.frame q).injective
    (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ h)

/-- Read the same physical tangent vector in the second actual frame. -/
def ambientFrameGauge (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse
    (G.matrix (stripParameter z.1, chordParameter z.2))).comp
      (F.matrix (stripParameter z.1, chordParameter z.2))

/-- The ambient formula is exactly the change between the original
tangent-space frames, including the boundary and compactified ends. -/
theorem ambientFrameGauge_apply (z : Point) (v : E) :
    ambientFrameGauge F G z v =
      (G.frame (stripParameter z.1, chordParameter z.2)).symm
        (F.frame (stripParameter z.1, chordParameter z.2) v) := by
  let q : Square := (stripParameter z.1, chordParameter z.2)
  have h : G.matrix q ((G.frame q).symm (F.frame q v)) = F.matrix q v := by
    rw [G.matrix_eq, ContinuousLinearEquiv.apply_symm_apply, F.matrix_eq]
  change cobordismFixedBoundary_smoothLeftInverse (G.matrix q) (F.matrix q v) = _
  rw [← h, cobordismFixedBoundary_smoothLeftInverse_left _
    (ambientFrame_matrix_injective G q)]

/-- Swapping the two retained frames gives the actual pointwise inverse. -/
theorem ambientFrameGauge_inverse (z : Point) (v : E) :
    ambientFrameGauge G F z (ambientFrameGauge F G z v) = v := by
  rw [ambientFrameGauge_apply, ambientFrameGauge_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem ambientFrameGauge_smooth :
    ContDiffOn ℝ ∞ (ambientFrameGauge F G) Floer.closedStrip := by
  exact (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
    G.matrix_smooth (fun z _ ↦ ambientFrame_matrix_injective G _)).clm_comp F.matrix_smooth

/-- Compactness bounds the inverse frame and its derivative as functions
of the ambient matrix.  The two original first-jet bounds then bound the
change of frame in the actual unbounded strip coordinates. -/
theorem exists_ambientFrameGauge_firstJetBound
    {KF KG : ℝ} (hKF : 0 ≤ KF) (hKG : 0 ≤ KG)
    (hF : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ KF)
    (hG : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap G.matrix) Floer.closedStrip z‖ ≤ KG) :
    ∃ B ≥ (0 : ℝ), ∀ z ∈ openStrip,
      ‖ambientFrameGauge F G z‖ + ‖fderiv ℝ (ambientFrameGauge F G) z‖ ≤ B := by
  let : SeminormedAddCommGroup (E →L[ℝ] E) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : SeminormedAddCommGroup
      (((E →L[ℝ] W) × (E →L[ℝ] W)) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let Φ : (E →L[ℝ] W) × (E →L[ℝ] W) → E →L[ℝ] E :=
    fun p ↦ (cobordismFixedBoundary_smoothLeftInverse p.2).comp p.1
  let U : Set ((E →L[ℝ] W) × (E →L[ℝ] W)) := {p | Injective p.2}
  have hU : IsOpen U := ContinuousLinearMap.isOpen_injective.preimage continuous_snd
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
      contDiffOn_snd (fun p hp ↦ hp)).clm_comp contDiffOn_fst
  let a : Square → (E →L[ℝ] W) × (E →L[ℝ] W) := fun q ↦ (F.matrix q, G.matrix q)
  have ha : Continuous a := F.matrix.continuous.prodMk G.matrix.continuous
  have haU : ∀ q, a q ∈ U := fun q ↦ ambientFrame_matrix_injective G q
  have hValue : Continuous (Φ ∘ a) := hΦ.continuousOn.comp_continuous ha haU
  have hDerivative : Continuous ((fderiv ℝ Φ) ∘ a) :=
    (hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous ha haU
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hValue.continuousOn
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ q : Square, ‖fderiv ℝ Φ (a q)‖ ≤ D := by
    have hNorm : Continuous (fun q : Square ↦ ‖fderiv ℝ Φ (a q)‖) :=
      hDerivative.norm
    obtain ⟨D, hD⟩ := (isCompact_univ : IsCompact (univ : Set Square)).exists_bound_of_continuousOn
      (f := fun q : Square ↦ ‖fderiv ℝ Φ (a q)‖) hNorm.continuousOn
    exact ⟨D, fun q ↦ by simpa only [norm_norm] using hD q (mem_univ q)⟩
  have hC0 : 0 ≤ C := (norm_nonneg (Φ (a (chordStart, chordStart)))).trans
    (hC _ (mem_univ _))
  have hD0 : 0 ≤ D :=
    (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ Φ (a (chordStart, chordStart)))).trans
      (hD _)
  refine ⟨C + D * (KF + KG), by positivity, fun z hz ↦ ?_⟩
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hn := stripClosed_mem_nhds hz
  let DF := fderiv ℝ (stripMap F.matrix) z
  let DG := fderiv ℝ (stripMap G.matrix) z
  have hDF : ‖DF‖ ≤ KF := by
    simpa only [DF, fderivWithin_of_mem_nhds hn] using hF z hzC
  have hDG : ‖DG‖ ≤ KG := by
    simpa only [DG, fderivWithin_of_mem_nhds hn] using hG z hzC
  have hPair : ‖DF.prod DG‖ ≤ KF + KG := by
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hKF hKG)
    intro v
    change ‖(DF v, DG v)‖ ≤ (KF + KG) * ‖v‖
    exact norm_prod_le_iff.2
      ⟨(DF.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hDF (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hKG) (norm_nonneg _))),
        (DG.le_opNorm v).trans ((mul_le_mul_of_nonneg_right hDG (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKF) (norm_nonneg _)))⟩
  have hFs := ((F.matrix_smooth z hzC).contDiffAt hn).differentiableAt (by simp)
  have hGs := ((G.matrix_smooth z hzC).contDiffAt hn).differentiableAt (by simp)
  let q : Square := (stripParameter z.1, chordParameter z.2)
  have hΦD : HasFDerivAt Φ (fderiv ℝ Φ (a q)) (a q) :=
    ((hΦ.contDiffAt (hU.mem_nhds (haU q))).differentiableAt (by simp)).hasFDerivAt
  have hPairD : HasFDerivAt
      (fun w : Point ↦ (stripMap F.matrix w, stripMap G.matrix w)) (DF.prod DG) z :=
    hFs.hasFDerivAt.prodMk hGs.hasFDerivAt
  have hComp := hΦD.comp z hPairD
  have hComposition :
      (Φ ∘ (fun w : Point ↦ (stripMap F.matrix w, stripMap G.matrix w))) =
        ambientFrameGauge F G := rfl
  rw [hComposition] at hComp
  have hd : fderiv ℝ (ambientFrameGauge F G) z =
      (fderiv ℝ Φ (a q)).comp (DF.prod DG) :=
    hComp.fderiv
  have hBound : ‖fderiv ℝ (ambientFrameGauge F G) z‖ ≤ D * (KF + KG) := by
    rw [hd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hD q) hPair (ContinuousLinearMap.opNorm_nonneg (DF.prod DG)) hD0)
  exact add_le_add (hC q (mem_univ q)) hBound

section BoundaryPlanes

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
  (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
  (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)

theorem ambientFrameGauge_mapsPlanes (s : ℝ) :
    MapsTo (ambientFrameGauge F G (s, 0))
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁ false s)
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁ false s) ∧
      MapsTo (ambientFrameGauge F G (s, 1))
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁ true s)
        (cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁ true s) := by
  have hStart : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hFinish : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  constructor
  · intro v hv
    change (F.frame (stripParameter s, chordStart) v : E) ∈
      (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose).range at hv
    change (G.frame (stripParameter s, chordStart)
      (ambientFrameGauge F G (s, 0) v) : E) ∈
        (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose).range
    rw [ambientFrameGauge_apply, hStart, ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  · intro v hv
    change (F.frame (stripParameter s, chordFinish) v : E) ∈
      (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose).range at hv
    change (G.frame (stripParameter s, chordFinish)
      (ambientFrameGauge F G (s, 1) v) : E) ∈
        (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose).range
    rw [ambientFrameGauge_apply, hFinish, ContinuousLinearEquiv.apply_symm_apply]
    exact hv

variable
  (hF : ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ K)
  (hG : ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
    ‖fderivWithin ℝ (stripMap G.matrix) Floer.closedStrip z‖ ≤ K)

/-- The change between the supplied physical frames acts on the exact
completed weighted state spaces and their original boundary planes. -/
def ambientFrameFibreMap : StripFibreMap
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁)
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁) := by
  have hBounds := exists_ambientFrameGauge_firstJetBound F G
    hF.choose_spec.1 hG.choose_spec.1 hF.choose_spec.2 hG.choose_spec.2
  let B := hBounds.choose
  have hB := hBounds.choose_spec.2
  have hs := ambientFrameGauge_smooth F G
  have hsub : (openStrip : Set Point) ⊆ Floer.closedStrip := fun z hz ↦ Ioo_subset_Icc_self hz
  exact {
    toFun := ambientFrameGauge F G
    smooth := hs
    jetBound := memLp_top_stripFibreJetField_of_bound _ ((hs.mono hsub).of_le (by simp)) B hB
    valueBound := memLp_top_of_bound
      ((hs.continuousOn.mono hsub).aestronglyMeasurable
        (isOpen_Ioo.preimage continuous_snd).measurableSet) B (by
          filter_upwards [stripOpen_ae] with z hz
          exact (le_add_of_nonneg_right
            (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ (ambientFrameGauge F G) z))).trans
              (hB z hz))
    mapsPlanes := ambientFrameGauge_mapsPlanes F G j₀ j₁ h₀ h₁ }

@[simp] theorem ambientFrameFibreMap_toFun :
    (ambientFrameFibreMap F G j₀ j₁ h₀ h₁ hF hG).toFun = ambientFrameGauge F G := rfl

/-- The exact continuous linear equivalence includes both derivative
slots of the raw weighted Sobolev completion. -/
def ambientFrames_sourceEquiv (δ : ℝ) (hδ : 0 ≤ δ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁) p ≃L[ℝ]
      StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u G.frame h₀ h₁) p :=
  (ambientFrameFibreMap F G j₀ j₁ h₀ h₁ hF hG).sourceEquiv
    (ambientFrameFibreMap G F j₀ j₁ h₀ h₁ hG hF)
    (Eventually.of_forall (by
      intro z v
      simp only [ambientFrameFibreMap_toFun, ambientFrameGauge_inverse]))
    (Eventually.of_forall (by
      intro z v
      simp only [ambientFrameFibreMap_toFun, ambientFrameGauge_inverse])) δ hδ p

end BoundaryPlanes
end Frames

section ExactIndex

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Fredholmness and the integer index transfer through an exact
identity of the actual completed operators at the original weight. -/
theorem fredholm_index_of_exact_fibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (hBA : ∀ᵐ z ∂μ, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μ, ∀ v, A.toFun z (B.toFun z v) = v)
    (L : StripW1p δ P p →L[ℝ] StripLp (E := V) p)
    (L' : StripW1p δ Q p →L[ℝ] StripLp (E := V) p)
    (h : L'.comp (A.sourceMap δ p) = (A.targetMap p).comp L)
    (hFred : L.IsFredholm) :
    L'.IsFredholm ∧ L'.index = L.index := by
  let : CompleteSpace (StripW1p δ P p) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ Q p) := Submodule.topologicalClosure.completeSpace _
  let e := A.sourceEquiv B hBA hAB δ hδ p
  let t := A.targetEquiv B hBA hAB p
  have heq : L'.comp e.toContinuousLinearMap = t.toContinuousLinearMap.comp L := h
  have hT : (t.toContinuousLinearMap.comp L).IsFredholm := t.isFredholm.comp hFred
  have hL' : L'.IsFredholm := by
    apply ContinuousLinearMap.isFredholm_comp_equiv.mp
      (show (L'.comp e.toContinuousLinearMap).IsFredholm from ?_)
    rw [heq]
    exact hT
  have hLeft : (L'.comp e.toContinuousLinearMap).index = L'.index := by
    have h' : (L'.comp e.toContinuousLinearMap).index =
        L'.index + e.toContinuousLinearMap.index := by
      simpa only [ContinuousLinearMap.index_def] using hL'.index_comp e.isFredholm
    rw [e.index_eq_zero, add_zero] at h'
    exact h'
  have hRight : (t.toContinuousLinearMap.comp L).index = L.index := by
    have h' : (t.toContinuousLinearMap.comp L).index =
        t.toContinuousLinearMap.index + L.index := by
      simpa only [ContinuousLinearMap.index_def] using t.isFredholm.index_comp hFred
    rw [t.index_eq_zero, zero_add] at h'
    exact h'
  exact ⟨hL', hLeft.symm.trans ((congrArg ContinuousLinearMap.index heq).trans hRight)⟩

/-- The full pointwise product rule is sufficient for exact completed
index invariance; no asymptotic replacement of either operator occurs. -/
theorem fredholm_index_stripJetOperator_of_exact_fibreGauge
    (δ : ℝ) (hδ : 0 ≤ δ) (P Q : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : StripFibreMap P Q) (B : StripFibreMap Q P)
    (hBA : ∀ᵐ z ∂μ, ∀ v, B.toFun z (A.toFun z v) = v)
    (hAB : ∀ᵐ z ∂μ, ∀ v, A.toFun z (B.toFun z v) = v)
    (M M' : Lp ((V × V × V) →L[ℝ] V) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v : V × V × V,
      M' z (stripFibreJetField A.toFun z v) = A.toFun z (M z v))
    (hFred : (stripJetOperator δ P p M).IsFredholm) :
    (stripJetOperator δ Q p M').IsFredholm ∧
      (stripJetOperator δ Q p M').index = (stripJetOperator δ P p M).index := by
  exact fredholm_index_of_exact_fibreGauge δ hδ P Q p A B hBA hAB _ _
    (stripJetOperator_intertwines_fibreMap δ P Q p A M M' h) hFred

end ExactIndex

end JainFirst.Unconditional.ContinuationIdentityFace
