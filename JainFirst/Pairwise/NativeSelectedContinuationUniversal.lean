module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalParameters
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalDirections
public import JainFirst.Pairwise.HamiltonianImageContinuationUniversal
public import JainFirst.Analysis.LocalHadamardFactor
import all JainFirst.Native.StripAnalysis.WeightedComplexTests
import all JainFirst.StripComplexRealization

/-!
# Universal surjectivity of the original continuation derivative

The original state and parameter readouts are those exported by the native
continuation section. The interior tests, coefficient regularity, frame
continuity and permitted-variation approximation are proved for those same
operators below; none is supplied as a new transversality assumption.

Fredholmness of the original state block is the one separate analytic
predecessor. The conclusion concerns the full derivative of the same section,
at the same physical solution, parameter, weight and moving trace planes.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Floer NativeInterface.V2 Native.StripAnalysis UREG Analysis
  Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ν" => (volume.restrict (Ω : Set ℂ) : Measure ℂ)
local notation "ρ" => Complex.equivRealProdCLM

local instance nativeUniversalFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance nativeUniversalDual : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

local instance nativeUniversalHolder : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  norm_num

variable {E A H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The original state-plus-parameter operator is onto. Its only remaining
analytic predecessor is Fredholmness of the same state operator. All the
other inputs are literal physical readouts of the constructed native section
and the original admissible family's geometric free-region visit. -/
theorem surjective_nativeContinuation_derivative
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (F.data a₀) lower upper input output)
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = u.map)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (B : Λ →L[ℝ] StripLp (E := E) 4)
    (hL : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + S.continuationPrincipalInFrame (F.data a₀) w 0 (b.val w).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame (F.data a₀) w) 0 (b.val w).1)
    (hB : ∀ a : Λ, B a =ᵐ[μ] fun w ↦ Real.exp (δ * |w.1|) •
      fderiv ℝ (fun b ↦ S.frame 0 w
        (continuationNativeResidual (F.data b) (S.map 0) w)) a₀ a)
    (hFred : L.IsFredholm)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWcore : W ⊆ sourceCore)
    (hVisit : ∀ z ∈ W, stripMap u.map (ρ z) ∈ O) :
    Surjective (L.coprod B) := by
  let c := (nativeComplexStripLpEquiv (V := E) 4).toContinuousLinearEquiv
  let Lc := c.toContinuousLinearMap.comp L
  let Bc := c.toContinuousLinearMap.comp B
  let Jcr (z : ℂ) := S.continuationPrincipalInFrame (F.data a₀) (ρ z) 0
  let Scr (z : ℂ) := fderiv ℝ (S.continuationZerothResidualInFrame (F.data a₀) (ρ z)) 0
  let Z (p : Point × E) := S.continuationZerothResidualInFrame (F.data a₀) p.1 p.2
  let e (z : ℂ) : Point × E := (ρ z, 0)
  have he : ContDiff ℝ ∞ e := (ρ).contDiff.prodMk contDiff_const
  have heD : MapsTo e (Ω : Set ℂ) S.continuationInteriorRegion :=
    fun _ hz ↦ ⟨hz, mem_ball_self S.radius_pos⟩
  obtain ⟨hPrincipal, hZeroth⟩ := S.contDiffOn_continuationCoefficients i (F.data a₀) hω
  have hJcr : ContDiffOn ℝ ∞ Jcr Ω := hPrincipal.comp he.contDiffOn heD
  have hFactor : ContDiffOn ℝ ∞ (fiberHadamardFactor Z) S.continuationInteriorRegion :=
    contDiffOn_fiberHadamardFactor (isOpen_Ioo.preimage continuous_snd) isOpen_ball
      (convex_ball (0 : E) S.radius) (mem_ball_self S.radius_pos) hZeroth
  have hScr : ContDiffOn ℝ ∞ Scr Ω := by
    simpa only [e, Z, Scr, Function.comp_def, fiberHadamardFactor_zero] using
      hFactor.comp he.contDiffOn heD
  have hJsq (z : ℂ) (_ : z ∈ Ω) : Jcr z * Jcr z = -1 :=
    S.continuationPrincipalInFrame_square (F.data a₀) (mem_ball_self S.radius_pos)
  have hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ S.frame 0 (ρ z) (v z)) Ω := by
    intro v hv
    apply S.continuousOn_frame_zero_complex i v
    have hCenter :
        (fun z : ℂ ↦ (⟨stripMap (S.map 0) (ρ z), (v z : E)⟩ : TangentBundle I M)) =
          (fun z : ℂ ↦ (⟨stripMap u.map (ρ z), (v z : E)⟩ : TangentBundle I M)) := by
      funext z
      exact congrArg (fun m : M ↦ (⟨m, (v z : E)⟩ : TangentBundle I M))
        (congrArg (fun m : C(Square, M) ↦ stripMap m (ρ z)) hMap)
    exact (congrArg (fun f : ℂ → TangentBundle I M ↦ ContinuousOn f Ω) hCenter).mpr hv
  have hParam (a : Λ) : Bc a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      S.frame 0 (ρ z) (continuationHamiltonianDirection D₀ u.map (F.perturbation a) (ρ z)) := by
    exact nativeParameter_readout F u.map (S.frame 0) hframe δ a₀ B
      (fun b ↦ by
        filter_upwards [hB b] with w hw
        have hResidual :
            (fun a : Λ ↦ (S.frame 0 w : E ≃L[ℝ] E)
              (continuationNativeResidual (F.data a) (S.map 0) w : E)) =
              (fun a : Λ ↦ (S.frame 0 w : E ≃L[ℝ] E)
                (continuationNativeResidual (F.data a) u.map w : E)) :=
          congrArg (fun m : C(Square, M) ↦ fun a : Λ ↦
            (S.frame 0 w : E ≃L[ℝ] E) (continuationNativeResidual (F.data a) m w : E)) hMap
        exact hw.trans (congrArg
          (fun r : Λ → E ↦ Real.exp (δ * |w.1|) • fderiv ℝ r a₀ b) hResidual)) a
  have hLc : Lc.IsFredholm := c.isFredholm.comp hFred
  have hConnected : IsPreconnected (Ω : Set ℂ) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hWΩ : W ⊆ (Ω : Set ℂ) :=
    hWcore.trans (subset_closure.trans sourceCore_subset_nativeComplexStrip)
  have hq : 1 < ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 4 / 3)).mpr
      (by norm_num)
  have hOnto : Surjective (Lc.coprod Bc) := by
    apply surjective_continuationWeightedUniversal_of_hamiltonianDirections
      (p := 4) (q := ENNReal.ofReal (4 / 3)) Lc Bc hLc hConnected
      (hJcr.of_le (by simp)) (hScr.of_le (by simp)) hJsq
      (continuousOn_nativeContinuationWeight δ) (fun _ _ ↦ Real.exp_ne_zero _)
      (by norm_num) (by norm_num) hq ENNReal.ofReal_ne_top
      (nativeContinuationState_interiorTest S (F.data a₀) L hL)
      hω u (fun z ↦ S.frame 0 (ρ z)) hframe hW hWne hWΩ
    intro H hHc hHW
    obtain ⟨y, hy, hRead⟩ := exists_HamiltonianDirection_mem_closure_range
      hω F sourceCore_subset_nativeComplexStrip u.map
      (fun z ↦ S.frame 0 (ρ z)) hframe (continuousOn_nativeContinuationWeight δ)
      Bc hParam hW hWcore hVisit H hHc hHW
    refine ⟨y, hy, ?_⟩
    have hDir (z : ℂ) :
        continuationHamiltonianDirection (F.data a₀) u.map H (ρ z) =
          continuationHamiltonianDirection D₀ u.map H (ρ z) := by
      unfold continuationHamiltonianDirection
      rw [F.sameComplexStructure a₀]
    simpa only [hDir] using hRead
  exact surjective_coprod_of_complexTarget L B hOnto

/-- The conclusion is surjectivity of the literal derivative of the retained
nonlinear section, with the original state and Hilbert parameter together. -/
theorem surjective_nativeContinuation_fderiv
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip (F.data a₀) lower upper input output)
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = u.map)
    (Ψ : StripW1p δ planes 4 × Λ → StripLp (E := E) 4)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (B : Λ →L[ℝ] StripLp (E := E) 4)
    (hDeriv : HasFDerivAt Ψ (L.coprod B) (0, a₀))
    (hL : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + S.continuationPrincipalInFrame (F.data a₀) w 0 (b.val w).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame (F.data a₀) w) 0 (b.val w).1)
    (hB : ∀ a : Λ, B a =ᵐ[μ] fun w ↦ Real.exp (δ * |w.1|) •
      fderiv ℝ (fun b ↦ S.frame 0 w
        (continuationNativeResidual (F.data b) (S.map 0) w)) a₀ a)
    (hFred : L.IsFredholm)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWcore : W ⊆ sourceCore)
    (hVisit : ∀ z ∈ W, stripMap u.map (ρ z) ∈ O) :
    Surjective (fderiv ℝ Ψ (0, a₀)) := by
  rw [hDeriv.fderiv]
  exact surjective_nativeContinuation_derivative i hω F a₀ u S hMap L B hL hB hFred
    hW hWne hWcore hVisit

end JainFirst.Pairwise.NativeSelectedContinuationUniversal
