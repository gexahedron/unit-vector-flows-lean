module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres.FinalFrameFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryParameterizedWeightedAt
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertAmbientDerivative
import all JainFirst.Native.NativeRelativeHilbertFamily
import all JainFirst.Native.NativeRelativeHilbertDerivative
import all JainFirst.Native.NativeRelativeAmbientAction

/-!
# Package JC (b): the parameter section of a final-frame Hilbert family (agent `ijc`)

Re-typing of `exists_cobordismFixedBoundary_hilbertWeightedDerivative_at`
(`Pairwise/CobordismFixedBoundaryHilbertWeightedAt.lean:58`) to the **final-frame** family
`a ↦ chordFinalFrameData (B a)` of a Hilbert family `B` (original frame, one Hamiltonian, the native relative Hilbert
coefficient `hCoeff` about `J`). The final-frame coefficient is the original one conjugated by the final-frame
transport `e_q = chordFinalFrameTransport A₀ q.2 q.1` and sampled at the physical point
`y q = (q.1, chordFlow A₀ 1 q.1 q.2)` (`finalFrame_tangentEndomorphism`). Same engine
(`exists_cobordismFixedBoundary_parameterized_weightedDerivative_at`, generic in the direction), with
`direction q = conj_{e_q} ∘ d/da (B a).J (y q)`; the derivative is read through the same ambient dictionary
(`hasFDerivAt_nativeCompactHilbertAmbientAction`) at `y q`, with velocity `e_q ∂ₜu` and frame `F⁻¹ ∘ e_q⁻¹`.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance finalFrameWeightedFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local notation "Time" => (ℝ × M)
local notation "Λ" => HilbertParameters
local notation "End" => (E →L[ℝ] E)
local notation "EndAt" x:max => (TangentSpace I x →L[ℝ] TangentSpace I x)

/-- Conjugation of endomorphisms by a fixed linear equivalence, as a continuous linear map. -/
def conjugateCLM (e : E ≃L[ℝ] E) : End →L[ℝ] End :=
  (ContinuousLinearMap.compL ℝ E E E e.symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℝ E E E).flip e.toContinuousLinearMap)

omit [FiniteDimensional ℝ E] in
theorem conjugateCLM_apply_apply (e : E ≃L[ℝ] E) (X : End) (v : E) :
    conjugateCLM e X v = e.symm (X (e v)) := rfl

/-- The final-frame transport of `A₀` at the final-frame point `q = (t, x)`, as an equivalence of the model. -/
abbrev finalTransport (hω : form.IsSymplectic) (A₀ : StripData form) (q : Time) : E ≃L[ℝ] E :=
  chordFinalFrameTransport A₀ hω.isNondegenerate q.2 q.1

/-- The physical point `(t, chordFlow A₀ 1 t x)` of the final-frame point `(t, x)`. -/
abbrev physicalPoint (A₀ : StripData form) (q : Time) : Time := (q.1, chordFlow A₀ 1 q.1 q.2)

/-- The final-frame structure of `B` is the conjugate of the structure of `B` at the physical point. -/
theorem finalFrame_tangentEndomorphism_eq_conj (hω : form.IsSymplectic) {A₀ B : StripData form}
    (hH : B.hamiltonian = A₀.hamiltonian) (q : Time) :
    (show End from (chordFinalFrameData B hω).complexStructure.tangentEndomorphism q) =
      conjugateCLM (finalTransport hω A₀ q)
        (show End from B.complexStructure.tangentEndomorphism (physicalPoint A₀ q)) := by
  ext v
  exact finalFrame_tangentEndomorphism hω hH q v

/-- **Package JC (b).** The literal weighted residual of the final-frame family of a Hilbert family has the exact
original L4 parameter derivative; at a parameter `a` it is the ambient dictionary action at the physical point,
with the transported velocity and the composite frame `F⁻¹ ∘ e⁻¹`. -/
theorem exists_finalFrame_hilbertWeightedDerivative_at
    (hω : form.IsSymplectic) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (J : SmoothAlmostComplexStructure I M)
    (normalize : W → M) (C₀ : ∀ q : Time, EndAt q.2)
    (D : Compacts (ℝ × W)) (χ : ℝ × W → ℝ) (r : ℝ)
    (A₀ : StripData form) (B : Λ → StripData form) (a₀ : Λ)
    (hBH : ∀ a, (B a).hamiltonian = A₀.hamiltonian)
    (hBs : JointStripComplexSmooth (fun a ↦ (B a).complexStructure))
    (hCoeff : ∀ a (q : Time),
      (fun C : EndAt q.2 ↦
        C.toLinearMap ∈ (hω.isNondegenerate.symplecticFormAt q.2).compatibleCayleyBall
          (J.almostComplexStructureAt q.2) ∧
        (B a).complexStructure.tangentEndomorphism q =
          compatibleCayleyFormula (show End from J.toEndomorphism q.2) C)
      (C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ
        ((OpenPartialHomeomorph.univBall (0 : Λ) r) a) q))
    {K : Set Time} (hK : IsClosed K)
    (hFix : ∀ a q, (a = a₀ ∨ q ∉ K) →
      (chordFinalFrameData (B a) hω).complexStructure.tangentEndomorphism q =
        A.complexStructure.tangentEndomorphism q)
    (hEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ K) :
    let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
    let c (q : Time) := C₀ q + nativeRelativeHilbertCoefficient form J i normalize D χ (θ a₀) q
    ∃ (P₀ : Λ → StripLp (E := E) 4) (L : Λ →L[ℝ] StripLp (E := E) 4),
      P₀ a₀ = C.sectionMap 0 ∧ ContDiff ℝ ∞ P₀ ∧ HasFDerivAt P₀ L a₀ ∧
      (∀ a, P₀ a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (F.frame (stripParameter z.1, chordParameter z.2)).symm
          (stripResidual (chordFinalFrameData (B a) hω) u.map z)) ∧
      ∀ a, L a =ᵐ[ν] fun z ↦
        let q : Time := (z.2, stripMap u.map z)
        let y : Time := physicalPoint A₀ q
        Real.exp (δ * |z.1|) • (χ (y.1, i y.2) •
          nativeCompatibleAmbientAction form J i normalize y.2 (c y)
            (finalTransport hω A₀ q (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))
            ((F.frame (stripParameter z.1, chordParameter z.2)).symm.toContinuousLinearMap.comp
              (finalTransport hω A₀ q).symm.toContinuousLinearMap)
            (smoothAmbientHilbertMap D (fderiv ℝ θ a₀ a) (y.1, i y.2))) := by
  let θ := OpenPartialHomeomorph.univBall (0 : Λ) r
  let hform := hω.isNondegenerate
  let readP (q : Time) (a : Λ) : End := (B a).complexStructure.tangentEndomorphism q
  have hVelP (q : Time) : HasFDerivAt (readP q) (fderiv ℝ (readP q) a₀) a₀ := by
    let P := nativeCompatibleDirectionCLM form J q.2
    let S := spatialRestrictEndomorphismCLM (I := I) i normalize q.2
    let R := nativeCompactHilbertAmbientEval D (q.1, i q.2)
    let L := P.comp (S.comp (χ (q.1,i q.2) • R))
    have hL (b : Λ) : L b = (show End from nativeRelativeHilbertCoefficient form J i normalize D χ b q) := by
      unfold L P S R
      simp only [ContinuousLinearMap.comp_apply, smul_apply, nativeCompactHilbertAmbientEval_apply,
        nativeCompatibleDirectionCLM_apply, spatialRestrictEndomorphismCLM_apply,
        nativeRelativeHilbertCoefficient]
    have d := hasFDerivAt_nativeCayleyParameterFamily_at hform (J := J) q (show End from C₀ q) L r B a₀
      (by rw [hL]; exact (hCoeff a₀ q).1) (fun b ↦ by rw [hL]; exact (hCoeff b q).2)
    exact d.differentiableAt.hasFDerivAt
  let direction (q : Time) : Λ →L[ℝ] End :=
    (conjugateCLM (finalTransport hω A₀ q)).comp (fderiv ℝ (readP (physicalPoint A₀ q)) a₀)
  have hVel (q : Time) : HasFDerivAt
      (fun a ↦ (show End from (chordFinalFrameData (B a) hω).complexStructure.tangentEndomorphism q))
      (direction q) a₀ := by
    have h := (conjugateCLM (finalTransport hω A₀ q)).hasFDerivAt.comp a₀ (hVelP (physicalPoint A₀ q))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun a ↦
      finalFrame_tangentEndomorphism_eq_conj hω (hBH a) q)
  have hBs' := jointStripComplexSmooth_finalFrame hω A₀ B hBH hBs
  have hBH' (a : Λ) : (chordFinalFrameData (B a) hω).hamiltonian = A.hamiltonian :=
    ContMDiffMap.ext fun q ↦ (hZero q.1 q.2).symm
  obtain ⟨P₀,L,hP,hSmooth,hL,hRead,hApply⟩ :=
    exists_cobordismFixedBoundary_parameterized_weightedDerivative_at u C hZero direction
      (fun a ↦ chordFinalFrameData (B a) hω) a₀ hBH' hBs' hVel hK hFix hEnd
  refine ⟨P₀,L,hP,hSmooth,hL,hRead,?_⟩
  intro a
  filter_upwards [hApply a] with z hz
  let q : Time := (z.2,stripMap u.map z)
  let y : Time := physicalPoint A₀ q
  let e : E ≃L[ℝ] E := finalTransport hω A₀ q
  let v : E := mfderiv 𝓘(ℝ,Point) I (stripMap u.map) z dt
  let frame : E →L[ℝ] E :=
    (F.frame (stripParameter z.1,chordParameter z.2)).symm.toContinuousLinearMap.comp
      e.symm.toContinuousLinearMap
  let ev : End →L[ℝ] E := frame.comp (ContinuousLinearMap.apply ℝ E (e v))
  have he := ev.hasFDerivAt.comp a₀ (hVelP y)
  have hd := hasFDerivAt_nativeCompactHilbertAmbientAction i normalize (J := J)
    hform y (show End from C₀ y) D χ r B a₀ (e v) frame (hCoeff a₀ y).1 (fun b ↦ (hCoeff b y).2)
  have hp := congrArg (fun T : Λ →L[ℝ] E ↦ T a) (he.fderiv.symm.trans hd.fderiv)
  rw [hz]
  congr 1
  change frame (fderiv ℝ (readP y) a₀ a (e v)) = χ (y.1, i y.2) •
    nativeCompatibleAmbientAction form J i normalize y.2
      (C₀ y + nativeRelativeHilbertCoefficient form J i normalize D χ (θ a₀) y)
      (e v) frame (smoothAmbientHilbertMap D (fderiv ℝ θ a₀ a) (y.1,i y.2))
  simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    smul_apply, nativeCompactHilbertAmbientEval_apply] at hp
  exact hp

end JainFirst.Unconditional.CylindricalEndData.ImageEnd.Centres
