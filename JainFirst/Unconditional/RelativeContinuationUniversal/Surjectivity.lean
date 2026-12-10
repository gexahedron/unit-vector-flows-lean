module

public import JainFirst.Unconditional.RelativeContinuationUniversal.TranslatedDirections
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
import all JainFirst.Native.StripAnalysis.WeightedComplexTests
import all JainFirst.StripComplexRealization

/-!
# Universal surjectivity for the actual relative continuation operator

The cokernel argument is applied to the supplied actual continuation datum
and its original weighted state operator. The two relative Hamiltonian
columns use their literal effective translated perturbations. The open visit
may occur in either source window, and the windows may overlap. All native
interior tests, coefficient regularity and frame continuity are derived for
the same tube. Only Fredholmness and the two physical operator readouts remain
as inputs to this analytic application; the actual-family adapter supplies
them without replacing the state operator.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationUniversal

open Floer NativeInterface.V2 Native.StripAnalysis UREG Analysis
  Unconditional.ContinuationData NativeSelectedContinuationUniversal
  NativeRelativeContinuation NativeRelativeContinuationMoving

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
  {form : SmoothTwoForm I M} {Datum : StripData form} {O K : Set M}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The state and original relative parameters span the complete weighted
equation target at every positive neck. This is a theorem about the actual
operator at the actual solution, not a fixed comparison-family operator. -/
theorem surjective_relativeContinuation_derivative
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (hω : form.IsNondegenerate)
    (Kplus Kminus : AdmissibleContinuationFamily
      (ContinuationData.ofStripData Datum) Datum Datum O K)
    (D : ContinuationData form) {T : ℝ} (hT : 0 < T) (left : Bool)
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output)
    (S : SpatialStripTube I (M := M) δ planes) (hMap : S.map 0 = u.map)
    (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4)
    (B : (Λ × Λ) →L[ℝ] StripLp (E := E) 4)
    (hL : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + S.continuationPrincipalInFrame D w 0 (b.val w).2.2 +
        fderiv ℝ (S.continuationZerothResidualInFrame D w) 0 (b.val w).1)
    (hB : ∀ a : Λ × Λ, B a =ᵐ[μ] fun w ↦ Real.exp (δ * |w.1|) •
      S.frame 0 w (continuationHamiltonianDirection D u.map
        (effectiveTranslatedPerturbation Kplus Kminus T a) w))
    (hFred : L.IsFredholm)
    {W : Set ℂ} (hW : IsOpen W) (hWne : W.Nonempty)
    (hWcore : ∀ z ∈ W, (if left then z + (T : ℂ) else z - (T : ℂ)) ∈ sourceCore)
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
  have hParam (a : Λ × Λ) : Bc a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
      S.frame 0 (ρ z) (continuationHamiltonianDirection D u.map
        (effectiveTranslatedPerturbation Kplus Kminus T a) (ρ z)) := by
    simpa only [Bc, c, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Complex.equivRealProdCLM_apply]
      using nativeComplex_readout (B a) (hB a)
  have hLc : Lc.IsFredholm := c.isFredholm.comp hFred
  have hConnected : IsPreconnected (Ω : Set ℂ) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hWΩ : W ⊆ (Ω : Set ℂ) := by
    intro z hz
    exact translatedDirectionSupport_subset_strip T
      (mem_translatedDirectionSupport_of_core T left (hWcore z hz))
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
    exact exists_effectiveHamiltonianDirection_mem_closure_range Kplus Kminus hω D
      hT left u.map (fun z ↦ S.frame 0 (ρ z)) hframe
      (continuousOn_nativeContinuationWeight δ) Bc hParam hW hWcore hVisit H hHc hHW
  exact surjective_coprod_of_complexTarget L B hOnto

section JointColumn

variable {X Y P : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The full derivative stays onto when its original geometric neck column
is included. The proof lifts a state/relative preimage by neck increment zero. -/
theorem surjective_joint_of_relative
    (L : X →L[ℝ] Y) (Bparam : (ℝ × P) →L[ℝ] Y)
    (h : Surjective (L.coprod (Bparam.comp (ContinuousLinearMap.inr ℝ ℝ P)))) :
    Surjective (L.coprod Bparam) := by
  intro y
  obtain ⟨⟨x, p⟩, hxy⟩ := h y
  exact ⟨(x, (0, p)), hxy⟩

/-- Surjectivity of the literal joint section derivative, retaining the
same state, neck and Hilbert parameters and the same equation target. -/
theorem surjective_joint_fderiv_of_relative
    (Ψ : X × (ℝ × P) → Y) (L : X →L[ℝ] Y)
    (Bparam : (ℝ × P) →L[ℝ] Y) (x₀ : X) (p₀ : ℝ × P)
    (hDeriv : HasFDerivAt Ψ (L.coprod Bparam) (x₀, p₀))
    (h : Surjective (L.coprod (Bparam.comp (ContinuousLinearMap.inr ℝ ℝ P)))) :
    Surjective (fderiv ℝ Ψ (x₀, p₀)) := by
  rw [hDeriv.fderiv]
  exact surjective_joint_of_relative L Bparam h

end JointColumn

end JainFirst.Pairwise.NativeRelativeContinuationUniversal
