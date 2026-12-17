module

public import JainFirst.Floer.StripEscapeEnergy
public import JainFirst.StripCompactnessEnergy
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import all JainFirst.Floer.StripCore

/-! The elementary escape bound for the actual finite-energy Floer strip.
The tangent estimate below is derived from its native equation and density. -/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The native Floer equation bounds the vertical squared speed by its
geometric density and the squared size of the Hamiltonian vector field. -/
theorem Strip.vertical_deriv_sq_le (u : Strip D input output) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {A B : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ openStrip)
    (hA : ∀ v : TangentSpace I (stripMap u.map z),
      ‖mvfderiv I ι (stripMap u.map z)
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v)‖ ^ 2 ≤
      A * form.eval₂ (stripMap u.map z) v
        (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z) v))
    (hB : ‖mvfderiv I ι (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z))‖ ≤ B) :
    ‖deriv (fun t ↦ ι (stripMap u.map (z.1, t))) z.2‖ ^ 2 ≤
      2 * A * stripDensity D u.map z + 2 * B ^ 2 := by
  have hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z :=
    ((u.smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := hι.mdifferentiable (by simp) (stripMap u.map z)
  have hcomp : DifferentiableAt ℝ (ι ∘ stripMap u.map) z :=
    mdifferentiableAt_iff_differentiableAt.1 (hi.comp z hu)
  have hv : deriv (fun t ↦ ι (stripMap u.map (z.1, t))) z.2 =
      fderiv ℝ (ι ∘ stripMap u.map) z (0, 1) := by
    exact (hcomp.hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
  have hchain : fderiv ℝ (ι ∘ stripMap u.map) z (0, 1) =
      mvfderiv I ι (stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1)) :=
    (mvfderiv_eq_fderiv_apply (ι ∘ stripMap u.map) z (0, 1)).symm.trans
      (mvfderiv_comp_apply z hi hu (0, 1))
  have htime : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (0, 1) =
      stripTimeDerivative D u.map z +
        form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z) := by
    simp only [stripTimeDerivative, sub_add_cancel]
  rw [hv, hchain, htime, map_add, u.timeDerivative_eq_complexStructure hz]
  have hsq := hA (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))
  rw [← u.density_eq_tame_square hz] at hsq
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hn := norm_add_le
    (mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))))
    (mvfderiv I ι (stripMap u.map z)
      (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z.2, x)) (stripMap u.map z)))
  have hsquare := sq_le_sq₀ (norm_nonneg _)
    (add_nonneg (norm_nonneg _) hB0) |>.2 (hn.trans (add_le_add le_rfl hB))
  nlinarith [sq_nonneg
    (‖mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0)))‖ - B),
    norm_nonneg (mvfderiv I ι (stripMap u.map z)
      (D.complexStructure.tangentEndomorphism (z.2, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0))))]

/-- The native energy integral gives a quantitative obstruction to escape
from either actual boundary subset. The derivative bound is the usual
within-derivative bound on the closed strip, including its two sides. -/
theorem Strip.escape_energy_le (u : Strip D input output) {ι : M → F}
    (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) {A B d L s₀ t₀ : ℝ}
    (hApos : 0 < A) (hd : 0 < d) (hLpos : 0 < L)
    (hsmall : 2 * B ^ 2 ≤ d ^ 2 / 8)
    (hA : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x (v : TangentSpace I x),
      ‖mvfderiv I ι x (D.complexStructure.tangentEndomorphism (t, x) v)‖ ^ 2 ≤
        A * form.eval₂ x v (D.complexStructure.tangentEndomorphism (t, x) v))
    (hB : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      ‖mvfderiv I ι x (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (t, x)) x)‖ ≤ B)
    (hL : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ≤ L)
    (upper : Bool) (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ (if upper then L₁ else L₀), d ≤ ‖ι (stripMap u.map (s₀, t₀)) - ι x‖) :
    d ^ 3 / (16 * A * L) ≤ u.energy := by
  have hcomp : ContDiffOn ℝ 1 (ι ∘ stripMap u.map) closedStrip :=
    (hι.comp_contMDiffOn (u.smooth.of_le (by simp))).contDiffOn
  have hdiff := hcomp.differentiableOn (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hconv : Convex ℝ closedStrip :=
    (convex_Icc (0 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hhor (s : ℝ) :
      ‖ι (stripMap u.map (s, t₀)) - ι (stripMap u.map (s₀, t₀))‖ ≤ L * |s - s₀| := by
    have h := hconv.norm_image_sub_le_of_norm_fderivWithin_le hdiff hL
      (show (s₀, t₀) ∈ closedStrip from ht₀) (show (s, t₀) ∈ closedStrip from ht₀)
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  have hcont (s : ℝ) : ContinuousOn (fun t ↦ ι (stripMap u.map (s, t))) (Icc 0 1) :=
    hcomp.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ht)
  have hdiffv (s : ℝ) : DifferentiableOn ℝ (fun t ↦ ι (stripMap u.map (s, t))) (Ioo 0 1) :=
    hdiff.comp ((differentiable_const s).prodMk differentiable_id).differentiableOn
      (fun _ ht ↦ Ioo_subset_Icc_self ht)
  have hboundary (s : ℝ) :
      ι (stripMap u.map (s, if upper then 1 else 0)) ∈ ι '' (if upper then L₁ else L₀) := by
    refine ⟨stripMap u.map (s, if upper then 1 else 0), ?_, rfl⟩
    cases upper with
    | false => simpa [stripMap, chordParameter] using u.atLower (stripParameter s)
    | true => simpa [stripMap, chordParameter] using u.atUpper (stripParameter s)
  have hm : volume.prod (volume.restrict (Ioo (0 : ℝ) 1)) = volume.restrict openStrip := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := volume)
      univ (Ioo (0 : ℝ) 1)
    have hset : (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 = openStrip := by ext z; simp
    simpa only [Measure.restrict_univ, hset, Measure.volume_eq_prod] using h
  have h := strip_escape_energy_le (u := ι ∘ stripMap u.map) (e := stripDensity D u.map)
    (S := ι '' (if upper then L₁ else L₀)) (A := 2 * A) (b := 2 * B ^ 2)
    (by positivity) hd hLpos hsmall ht₀
    (show (if upper then 1 else 0 : ℝ) ∈ Icc 0 1 from by cases upper <;> norm_num)
    hboundary (by rintro _ ⟨x, hx, rfl⟩; exact hsep x hx) hhor hcont hdiffv
    (fun s t ht ↦ u.vertical_deriv_sq_le hι (z := (s, t)) ht (hA t ht _) (hB t ht _))
    (by rw [hm]; exact u.finiteEnergy) (fun _ _ ht ↦ u.density_nonneg ht)
  have hdenom : 8 * (2 * A) * L = 16 * A * L := by ring
  rw [hdenom, hm] at h
  exact h

/-- Compactness of the target and the two boundary subsets supplies a scale
at which the native energy and derivative estimates force confinement to any
prescribed neighbourhood of the intersection. No escape-energy hypothesis is
assumed. The same scale applies to every strip for these boundary subsets. -/
theorem exists_native_strip_confinement_scale [CompactSpace M]
    {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) 1 ι) (hιinj : Injective ι)
    {L₀ L₁ : Set M} (h₀ : IsClosed L₀) (h₁ : IsClosed L₁)
    (hne₀ : L₀.Nonempty) (hne₁ : L₁.Nonempty) {U : Set F}
    (hU : IsOpen U) (hinter : ι '' (L₀ ∩ L₁) ⊆ U) :
    ∃ d > 0, ∀ (D : StripData form)
      {input output : HamiltonianChord D L₀ L₁} (u : Strip D input output)
      {A B L : ℝ}, 0 < A → 0 < L → 2 * B ^ 2 ≤ d ^ 2 / 8 →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x (v : TangentSpace I x),
        ‖mvfderiv I ι x (D.complexStructure.tangentEndomorphism (t, x) v)‖ ^ 2 ≤
          A * form.eval₂ x v (D.complexStructure.tangentEndomorphism (t, x) v)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
        ‖mvfderiv I ι x (form.hamiltonianVectorField (fun x ↦ D.hamiltonian (t, x)) x)‖ ≤ B) →
      (∀ z ∈ closedStrip, ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ≤ L) →
      u.energy < d ^ 3 / (16 * A * L) →
      MapsTo (ι ∘ stripMap u.map) closedStrip U := by
  have hK : IsCompact (range ι) := isCompact_range hι.continuous
  have hclosed₀ : IsClosed (ι '' L₀) := (h₀.isCompact.image hι.continuous).isClosed
  have hclosed₁ : IsClosed (ι '' L₁) := (h₁.isCompact.image hι.continuous).isClosed
  have hcommon : (ι '' L₀) ∩ (ι '' L₁) ⊆ U := by
    rintro y ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx⟩⟩
    have heq : x' = x := hιinj hxx
    subst x'
    exact hinter ⟨x, ⟨hx, hx'⟩, rfl⟩
  obtain ⟨d, hd, hsep⟩ := compact_pair_escape_distance hK hclosed₀ hclosed₁
    (hne₀.image ι) (hne₁.image ι) hU hcommon
  refine ⟨d, hd, fun D {input output} u {A B L} hApos hLpos hsmall hA hB hL hE z hz ↦ ?_⟩
  by_contra hout
  rcases hsep _ (mem_range_self _) hout with h | h
  · have hescape := u.escape_energy_le hι hApos hd hLpos hsmall hA hB hL false hz
      (fun x hx ↦ h (ι x) (mem_image_of_mem ι hx))
    exact (not_le_of_gt hE) hescape
  · have hescape := u.escape_energy_le hι hApos hd hLpos hsmall hA hB hL true hz
      (fun x hx ↦ h (ι x) (mem_image_of_mem ι hx))
    exact (not_le_of_gt hE) hescape

end JainFirst.Floer
