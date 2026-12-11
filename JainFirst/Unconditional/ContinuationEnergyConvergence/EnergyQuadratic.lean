module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsEnergy
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import Mathlib.Analysis.Normed.Module.Multilinear.Curry

/-!
# The original continuation energy as a quadratic velocity density

The off-shell preglue is compared using the same tame quadratic form as
the physical solution.  This avoids treating the preglue as a solution of
the restored equation.  A smooth ambient retraction gives a continuous
bilinear coefficient which is exactly the original two-form on included
physical tangent vectors.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

section Intrinsic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The tame quadratic expression evaluated on the actual longitudinal
derivative.  Its definition does not require the strip equation. -/
def tameDensity (D : ContinuationData form) (q : C(Square, M)) (z : Point) : ℝ :=
  form.eval₂ (stripMap q z)
    (mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0))
    (D.complexStructure.tangentEndomorphism (z, stripMap q z)
      (mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0)))

/-- Only for an actual solution does the original continuation density
equal the tame quadratic expression. -/
theorem continuationDensity_eq_tameDensity
    (D : ContinuationData form) (q : C(Square, M)) (z : Point)
    (heq : mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
      D.complexStructure.tangentEndomorphism (z, stripMap q z)
        (continuationTimeDerivative D q z) = 0) :
    continuationDensity D q z = tameDensity D q z := by
  exact ConfinedContinuationEnergy.continuationDensity_eq_tame_square_of_equation D q z heq

/-- Exact end collars identify the quadratic densities without imposing
an equation on the compared map. -/
theorem tameDensity_eq_of_complexStructure
    (D D' : ContinuationData form) (q : C(Square, M)) (z : Point)
    (hJ : D.complexStructure.tangentEndomorphism (z, stripMap q z) =
      D'.complexStructure.tangentEndomorphism (z, stripMap q z)) :
    tameDensity D q z = tameDensity D' q z := by
  simp only [tameDensity, hJ]

/-- The off-shell quadratic density depends on precisely the physical
first jet, hence only on the germ of the strip map. -/
theorem tameDensity_eq_of_germ (D : ContinuationData form)
    (q q' : C(Square, M)) {z : Point}
    (he : stripMap q =ᶠ[𝓝 z] stripMap q') :
    tameDensity D q z = tameDensity D q' z := by
  let d (b : C(Square, M)) : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap b) z
  let J (x : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (z, x)
  have hD : d q = d q' := by
    unfold d
    rw [he.mfderiv_eq (I := 𝓘(ℝ, Point)) (I' := I)]
    rfl
  change form.eval₂ (stripMap q z) (d q (1, 0)) (J (stripMap q z) (d q (1, 0))) =
    form.eval₂ (stripMap q' z) (d q' (1, 0)) (J (stripMap q' z) (d q' (1, 0)))
  rw [hD, he.eq_of_nhds]

/-- Smoothness alone gives continuity of the preglue's quadratic density;
the equation is not needed for this off-shell assertion. -/
theorem tameDensity_continuousOn (D : ContinuationData form) (q : C(Square, M))
    (hsm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) closedStrip) :
    ContinuousOn (tameDensity D q) openStrip := by
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  let f := stripMap q
  have hf : ContMDiffOn 𝓘(ℝ, Point) I 1 f openStrip :=
    (hsm.mono fun _ hz ↦ Ioo_subset_Icc_self hz).of_le (by simp)
  have hv : ContMDiffOn 𝓘(ℝ, Point) I.tangent 0
      (fun z ↦ TotalSpace.mk' E (f z) (mfderiv 𝓘(ℝ, Point) I f z (1, 0))) openStrip :=
    contMDiffOn_zero_iff.2 fun z hz ↦
      (((hf.contMDiffAt (hopen.mem_nhds hz)).continuousAt_tangentMap le_rfl).comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Point)).symm.continuous.continuousAt.comp
          (continuous_id.prodMk continuous_const).continuousAt)).continuousWithinAt
  have htime : ContMDiffOn 𝓘(ℝ, Point) 𝓘(ℝ, Point) 0 (id : Point → Point) openStrip :=
    contMDiff_id.contMDiffOn
  have hpair : ContMDiffOn 𝓘(ℝ, Point) (𝓘(ℝ, Point).prod I) 0
      (fun z : Point ↦ (z, f z)) openStrip := htime.prodMk (hf.of_le (by norm_num))
  have hA := (D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).comp_contMDiffOn hpair
  have hAv := hA.clm_bundle_apply hv
  have hform := (form.isSmoothForm.of_le (show (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contMDiff
    |>.comp_contMDiffOn (hf.of_le (by norm_num))
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun j ↦ ![fun z ↦ mfderiv 𝓘(ℝ, Point) I f z (1, 0),
      fun z ↦ D.complexStructure.tangentEndomorphism (z, f z)
        (mfderiv 𝓘(ℝ, Point) I f z (1, 0))] j)
    hform (fun j ↦ by fin_cases j <;> first | exact hv | exact hAv)
  refine (((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h))).congr fun z _hz ↦ ?_
  rw [tameDensity, SmoothBundleForm.eval₂_apply]
  refine congrArg (form.val (f z)) (funext fun j ↦ ?_)
  fin_cases j <;> rfl

end Intrinsic

section Bilinear

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A two-form written as an ordinary continuous bilinear map. -/
def twoFormBilinear (α : W [⋀^Fin 2]→L[ℝ] ℝ) : W →L[ℝ] W →L[ℝ] ℝ :=
  (continuousMultilinearCurryFin1 ℝ W ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    α.toContinuousMultilinearMap.curryLeft

@[simp] theorem twoFormBilinear_apply
    (α : W [⋀^Fin 2]→L[ℝ] ℝ) (v w : W) :
    twoFormBilinear α v w = α ![v, w] := by
  change α (Fin.cons v (Fin.snoc 0 w)) = α ![v, w]
  congr 1
  ext j
  fin_cases j <;> simp

theorem continuous_twoFormBilinear :
    Continuous (twoFormBilinear (W := W)) := by
  exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 ↦ W) ℝ).continuous.comp
    ContinuousAlternatingMap.continuous_toContinuousMultilinearMap).const_clm_comp
      (continuousMultilinearCurryFin1 ℝ W ℝ).toContinuousLinearEquiv.toContinuousLinearMap

end Bilinear

section Ambient

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M}
  (D : ContinuationData form) (i : M → W) (normalize : W → M)

/-- The genuine form pulled back by the ambient normalization, with the
genuine spatial almost complex structure in its second slot. -/
def ambientTameBilinear (q : Point × W) : W →L[ℝ] W →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ W W ℝ).flip
    (continuationSpatialAmbientStructure i normalize D.complexStructure q)).comp
      (twoFormBilinear (mpullback 𝓘(ℝ, W) I normalize form.val q.2))

@[simp] theorem ambientTameBilinear_apply (q : Point × W) (v w : W) :
    ambientTameBilinear D i normalize q v w =
      mpullback 𝓘(ℝ, W) I normalize form.val q.2
        ![v, continuationSpatialAmbientStructure i normalize D.complexStructure q w] := by
  exact twoFormBilinear_apply (W := W)
    (mpullback 𝓘(ℝ, W) I normalize form.val q.2) v
    (continuationSpatialAmbientStructure i normalize D.complexStructure q w)

/-- Continuity holds on the actual normalization domain; no global
compactness or properness of the target is assumed. -/
theorem continuousOn_ambientTameBilinear [FiniteDimensional ℝ W] {O : Set W}
    (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O) :
    ContinuousOn (ambientTameBilinear D i normalize) (univ ×ˢ O) := by
  have hJ := (contDiffOn_continuationSpatialAmbientStructure i normalize
    D.complexStructure hO hi hNormalize).continuousOn
  have hα : ContinuousOn (fun q : Point × W ↦
      twoFormBilinear (mpullback 𝓘(ℝ, W) I normalize form.val q.2)) (univ ×ˢ O) :=
    continuous_twoFormBilinear.comp_continuousOn
      ((form.contDiffOn_mpullback hO hNormalize).continuousOn.comp
        continuous_snd.continuousOn (fun _ hq ↦ hq.2))
  exact (((ContinuousLinearMap.compL ℝ W W ℝ).flip.continuous.comp_continuousOn hJ).clm_comp hα)

/-- The ambient coefficient is exact on the original included tangent
vectors, rather than a replacement energy or an assumed class identity. -/
theorem ambientTameBilinear_apply_inclusion {O : Set W}
    (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
    (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)
    (z : Point) (x : M) (v w : TangentSpace I x) :
    ambientTameBilinear D i normalize (z, i x)
      (mfderiv I 𝓘(ℝ, W) i x v) (mfderiv I 𝓘(ℝ, W) i x w) =
      form.eval₂ x v (D.complexStructure.tangentEndomorphism (z, x) w) := by
  let α : W → W [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, W) I normalize form.val
  have hx : i x ∈ O := hImage (mem_range_self x)
  have hNd := (hNormalize.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have hid := hi.mdifferentiableAt (x := x) (by simp)
  have hEq : normalize ∘ i = id := funext hLeft
  have hform : mpullback I 𝓘(ℝ, W) i α x = form.val x := by
    rw [show α = mpullback 𝓘(ℝ, W) I normalize form.val from rfl,
      ← mpullback_comp_at hid hNd, hEq, mpullback_id]
  rw [ambientTameBilinear_apply,
    continuationSpatialAmbientStructure_apply_inclusion i normalize D.complexStructure hO hi
      hNormalize (fun p _ ↦ hImage (mem_range_self p)) hLeft]
  change α (i x)
      ![mfderiv I 𝓘(ℝ, W) i x v,
        mfderiv I 𝓘(ℝ, W) i x (D.complexStructure.tangentEndomorphism (z, x) w)] =
    form.eval₂ x v (D.complexStructure.tangentEndomorphism (z, x) w)
  rw [SmoothBundleForm.eval₂_apply]
  exact (mpullback_apply_pair i α x v
    (D.complexStructure.tangentEndomorphism (z, x) w)).symm.trans
      (DFunLike.congr_fun hform ![v, D.complexStructure.tangentEndomorphism (z, x) w])

/-- The same coefficient computes the tame density of any smooth map,
including the original preglue before correction. -/
theorem tameDensity_eq_ambient {O : Set W}
    (hO : IsOpen O) (hi : ContMDiff I 𝓘(ℝ, W) ∞ i)
    (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
    (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)
    (q : C(Square, M)) (z : Point)
    (hq : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap q) z) :
    tameDensity D q z = ambientTameBilinear D i normalize (z, i (stripMap q z))
      (fderiv ℝ (i ∘ stripMap q) z (1, 0))
      (fderiv ℝ (i ∘ stripMap q) z (1, 0)) := by
  have hchain := mfderiv_comp z (hi.mdifferentiableAt (by simp)) hq
  rw [mfderiv_eq_fderiv] at hchain
  have hvelocity : fderiv ℝ (i ∘ stripMap q) z (1, 0) =
      mfderiv I 𝓘(ℝ, W) i (stripMap q z)
        (mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0)) :=
    DFunLike.congr_fun hchain (1, 0)
  rw [hvelocity]
  exact (ambientTameBilinear_apply_inclusion D i normalize hO hi hNormalize hImage hLeft z
    (stripMap q z) _ _).symm

end Ambient

end JainFirst.Unconditional.ContinuationEnergyConvergence
