module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeRelativeContinuationDensity
import all JainFirst.Native.StripAnalysis.WeightedComplexTests
import all JainFirst.StripComplexRealization

/-!
# Interior tests for the actual structure on a compact round trip

Use the native continuation interior tests with the derivative at D.
The family supplying the scalar Hamiltonians may have a different
complex structure. Pull back the test frame, then read the result in
the original frame at D.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

open Floer NativeInterface.V2 Native.StripAnalysis UREG Analysis
  Unconditional.ContinuationData NativeSelectedContinuationUniversal NativeRelativeContinuation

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

local instance compactUniversalFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance compactUniversalDual : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

local instance compactUniversalHolder : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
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

/-- The state and unscaled Hamiltonian directions at the actual datum
span the completed native target. -/
theorem surjective_at_actual_structure
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (hω : form.IsNondegenerate)
    (F : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (D : ContinuationData form)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output)
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = u.map)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (B : Λ →L[ℝ] StripLp (E := E) 4)
    (hL : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + S.continuationPrincipalInFrame D w 0 (b.val w).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame D w) 0 (b.val w).1)
    (hB : ∀ a : Λ, B a =ᵐ[μ] fun w ↦ Real.exp (δ * |w.1|) •
      S.frame 0 w (continuationHamiltonianDirection D u.map (F.perturbation a) w))
    (hFred : L.IsFredholm)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty) (hWcore : W ⊆ sourceCore)
    (hVisit : ∀ z ∈ W, stripMap u.map (ρ z) ∈ O) :
    Surjective (L.coprod B) := by
  let c := (nativeComplexStripLpEquiv (V := E) 4).toContinuousLinearEquiv
  let Lc := c.toContinuousLinearMap.comp L
  let Bc := c.toContinuousLinearMap.comp B
  let Jcr (z : ℂ) := S.continuationPrincipalInFrame D (ρ z) 0
  let Scr (z : ℂ) := fderiv ℝ (S.continuationZerothResidualInFrame D (ρ z)) 0
  let Z (p : Point × E) := S.continuationZerothResidualInFrame D p.1 p.2
  let e (z : ℂ) : Point × E := (ρ z, 0)
  have he : ContDiff ℝ ∞ e := (ρ).contDiff.prodMk contDiff_const
  have heD : MapsTo e (Ω : Set ℂ) S.continuationInteriorRegion :=
    fun _ hz ↦ ⟨hz, mem_ball_self S.radius_pos⟩
  obtain ⟨hPrincipal, hZeroth⟩ := S.contDiffOn_continuationCoefficients i D hω
  have hJcr : ContDiffOn ℝ ∞ Jcr Ω := hPrincipal.comp he.contDiffOn heD
  have hFactor : ContDiffOn ℝ ∞ (fiberHadamardFactor Z) S.continuationInteriorRegion :=
    contDiffOn_fiberHadamardFactor (isOpen_Ioo.preimage continuous_snd) isOpen_ball
      (convex_ball (0 : E) S.radius) (mem_ball_self S.radius_pos) hZeroth
  have hScr : ContDiffOn ℝ ∞ Scr Ω := by
    simpa only [e, Z, Scr, Function.comp_def, fiberHadamardFactor_zero] using
      hFactor.comp he.contDiffOn heD
  have hJsq (z : ℂ) (_ : z ∈ Ω) : Jcr z * Jcr z = -1 :=
    S.continuationPrincipalInFrame_square D (mem_ball_self S.radius_pos)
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
      transferFrame D₀ D u.map (fun z ↦ S.frame 0 (ρ z)) z
        (continuationHamiltonianDirection D₀ u.map (F.perturbation a) (ρ z)) := by
    change nativeComplexStripLpEquiv 4 (B a) =ᵐ[ν] _
    filter_upwards [nativeComplex_readout (B a) (hB a)] with z hz
    rw [transferFrame_direction]
    exact hz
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
      (nativeContinuationState_interiorTest S D L hL)
      hω u (fun z ↦ S.frame 0 (ρ z)) hframe hW hWne hWΩ
    intro H hHc hHW
    obtain ⟨y, hy, hRead⟩ := exists_HamiltonianDirection_mem_closure_range
      hω F sourceCore_subset_nativeComplexStrip u.map
      (transferFrame D₀ D u.map (fun z ↦ S.frame 0 (ρ z)))
      (transferFrame_continuousOn D₀ D u.map _ hframe) (continuousOn_nativeContinuationWeight δ)
      Bc hParam hW hWcore hVisit H hHc hHW
    refine ⟨y, hy, ?_⟩
    simpa only [transferFrame_direction] using hRead
  exact surjective_coprod_of_complexTarget L B hOnto

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
