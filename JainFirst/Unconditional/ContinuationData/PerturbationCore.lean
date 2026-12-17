module

public import JainFirst.Unconditional.ContinuationData.ScalarHilbert
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Floer.ContinuationFamilies
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Abel
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Hilbert-parameterized admissible continuation perturbation families

Given a base continuation datum `D₀ : ContinuationData form` with exact end data `P_minus` on
`Iic 0` and `P_plus` on `Ici 1`, a smooth manifold `M` with a smooth embedding `ι : M → A` into a
finite-dimensional space `A` admitting a smooth local retraction `normalize : A → M` on an open
neighborhood `U ⊇ range ι`, and a target perturbation region `(O_target, K_target)` equipped with
a smooth cutoff `χ_target : M → ℝ` whose open support is `O_target`:

We construct an explicit separable-Hilbert-parameterized family
`data b = D₀.perturbHamiltonian (perturbation b) 1` (`b : HilbertParameters`) with:

* exact negative and positive collars (`ExactOnStripData` on `Iic 0` and `Ici 1`, `CylindricalEnds 1`);
* unchanged almost-complex structure (`(data b).complexStructure = D₀.complexStructure`);
* joint `C^∞` smoothness in `(b, (s, t), x)` and exact linearity of `perturbation b` in `b`
  (making the native nonlinear residual strictly affine in `b`);
* compact support in `(ρ '' closure sourceCore) ×ˢ K_target`;
* linear curvature cost bound `B₀ + B₁ * ‖b‖` on every compact target subset;
* linear frame-direction bound `C * ‖b‖` and uniform dense approximation (`dense_directions`) of
  every localized `ContinuationHamiltonian` along any strip mapping an open `W_u ⊆ sourceCore` into
  `O_target`.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationData

open JainFirst.Analysis JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "ρ" => Complex.equivRealProdCLM
local notation "Λ" => HilbertParameters

/-! ## The fixed interior source perturbation core -/

/-- The fixed open interior source square `(1/4, 3/4) × (1/4, 3/4)` strictly inside the
transition band `(0, 1) × (0, 1)`. -/
def sourceCore : Set ℂ :=
  {z : ℂ | z.re ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ z.im ∈ Ioo (1 / 4 : ℝ) (3 / 4)}

theorem isOpen_sourceCore : IsOpen sourceCore :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

theorem sourceCore_nonempty : sourceCore.Nonempty :=
  ⟨⟨1 / 2, 1 / 2⟩, by norm_num [sourceCore]⟩

theorem sourceCore_subset_band :
    sourceCore ⊆ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1} := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem closure_sourceCore_eq :
    closure sourceCore =
      {z : ℂ | z.re ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ z.im ∈ Icc (1 / 4 : ℝ) (3 / 4)} := by
  have heq : sourceCore = Ioo (1 / 4 : ℝ) (3 / 4) ×ℂ Ioo (1 / 4 : ℝ) (3 / 4) := by
    ext z
    simp [sourceCore, Complex.mem_reProdIm]
  rw [heq, Complex.closure_reProdIm, closure_Ioo (by norm_num : (1 / 4 : ℝ) ≠ 3 / 4)]
  ext z
  simp [Complex.mem_reProdIm]

theorem isCompact_closure_sourceCore : IsCompact (closure sourceCore) := by
  rw [closure_sourceCore_eq]
  have heq : {z : ℂ | z.re ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ z.im ∈ Icc (1 / 4 : ℝ) (3 / 4)} =
      Icc (1 / 4 : ℝ) (3 / 4) ×ℂ Icc (1 / 4 : ℝ) (3 / 4) := by
    ext z
    simp [Complex.mem_reProdIm]
  rw [heq]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem closure_sourceCore_subset_band :
    closure sourceCore ⊆ {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1} := by
  rw [closure_sourceCore_eq]
  intro z hz
  exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
    ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem closure_sourceCore_subset_openStrip :
    ρ '' closure sourceCore ⊆ Floer.openStrip := by
  rintro _ ⟨z, hz, rfl⟩
  exact (closure_sourceCore_subset_band hz).2

theorem real_closure_sourceCore_eq :
    ρ '' closure sourceCore = Icc (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) := by
  rw [closure_sourceCore_eq]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz
  · intro hw
    exact ⟨(ρ).symm w, hw, (ρ).apply_symm_apply w⟩

/-! ## The packaged admissible continuation family record -/

section Record

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- An admissible separable-Hilbert-parameterized family of continuation data built over a base
continuation datum `D₀` joining `P_minus` (negative end / output) to `P_plus` (positive end /
input), with perturbations supported in `sourceCore` and target region `(O_target, K_target)`. -/
structure AdmissibleContinuationFamily
    (D₀ : ContinuationData form) (P_minus P_plus : StripData form)
    (O_target K_target : Set M) where
  /-- Linear family of smooth compactly supported continuation Hamiltonians. -/
  perturbation : Λ → ContinuationHamiltonian I M
  /-- The continuation datum at parameter `b`. -/
  data : Λ → ContinuationData form := fun b ↦ D₀.perturbHamiltonian (perturbation b) 1
  data_def : ∀ b, data b = D₀.perturbHamiltonian (perturbation b) 1
  perturbation_zero : ∀ p, perturbation 0 p = 0
  perturbation_add : ∀ b₁ b₂ p, perturbation (b₁ + b₂) p = perturbation b₁ p + perturbation b₂ p
  perturbation_smul : ∀ (r : ℝ) b p, perturbation (r • b) p = r * perturbation b p
  jointSmooth_perturbation : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞
    (fun q : (Λ × R2) × M ↦ perturbation q.1.1 (q.1.2, q.2))
  jointSmooth_hamiltonian : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞
    (fun q : (Λ × R2) × M ↦ (data q.1.1).hamiltonian (q.1.2, q.2))
  sameComplexStructure : ∀ b, (data b).complexStructure = D₀.complexStructure
  hasCompactSupport_perturbation : ∀ b, HasCompactSupport (perturbation b : R2 × M → ℝ)
  tsupport_perturbation_subset : ∀ b,
    tsupport (perturbation b : R2 × M → ℝ) ⊆ (ρ '' closure sourceCore) ×ˢ K_target
  hamiltonianVectorField_perturbation_zero : ∀ (b : Λ) (w : R2) (x : M),
    (w ∉ ρ '' sourceCore ∨ x ∈ closure (K_targetᶜ)) →
      form.hamiltonianVectorField (fun y ↦ perturbation b (w, y)) x = 0
  exact_negative : ∀ b, (data b).ExactOnStripData P_minus (Iic 0)
  exact_positive : ∀ b, (data b).ExactOnStripData P_plus (Ici 1)
  cylindricalEnds : ∀ b,
    (data b).CylindricalEnds 1 (fun t x ↦ P_minus.hamiltonian (t, x))
      (fun t x ↦ P_plus.hamiltonian (t, x))
  residual_affine : ∀ (b : Λ) (u : C(ChordInterval × ChordInterval, M)) (z : R2),
    continuationNativeResidual (data b) u z =
      continuationNativeResidual D₀ u z + continuationHamiltonianDirection D₀ u (perturbation b) z
  curvature_bound : ∀ {C : Set M}, IsCompact C →
    ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ (b : Λ) (v : R2 → M),
      Continuous v → (∀ z ∈ Floer.openStrip, v z ∈ C) →
      (∫ z in Floer.openStrip, |(data b).curvature z (v z)|) ≤ B₀ + B₁ * ‖b‖
  frame_direction_bound : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Ω : Opens ℂ}, closure sourceCore ⊆ (Ω : Set ℂ) →
      ∀ (u : C(ChordInterval × ChordInterval, M))
      (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V),
      (∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
        ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
        ContinuousOn (fun z ↦ frame z (v z)) Ω) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Λ) (z : ℂ),
        (z ∉ closure sourceCore → continuationHamiltonianDirection D₀ u (perturbation b) (ρ z) = 0) ∧
        (z ∈ Ω → ‖frame z (continuationHamiltonianDirection D₀ u (perturbation b) (ρ z))‖ ≤ C * ‖b‖)
  dense_directions : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Ω : Opens ℂ}, closure sourceCore ⊆ (Ω : Set ℂ) →
      ∀ {W_u : Set ℂ}, IsOpen W_u → W_u ⊆ sourceCore →
      ∀ (u : C(ChordInterval × ChordInterval, M)),
      (∀ z ∈ W_u, stripMap u (ρ z) ∈ O_target) →
      ∀ (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V),
      (∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
        ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
        ContinuousOn (fun z ↦ frame z (v z)) Ω) →
      ∀ (K : ContinuationHamiltonian I M),
      HasCompactSupport (K : R2 × M → ℝ) →
      tsupport (K : R2 × M → ℝ) ⊆ (ρ '' W_u) ×ˢ univ →
      ∃ b : ℕ → Λ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ (Ω : Set ℂ),
        ‖frame z (continuationHamiltonianDirection D₀ u (perturbation (b n)) (ρ z)) -
          frame z (continuationHamiltonianDirection D₀ u K (ρ z))‖ < ε

end Record

/-! ## Generic construction from an ambient embedding with local retraction -/

section Construction

variable {E H M A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} (hω : form.IsNondegenerate)
  (ι : M → A) (normalize : A → M)
  {U : Set A} (hU : IsOpen U) (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι)
  (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U)
  (hdom : MapsTo ι univ U) (hleft : LeftInverse normalize ι)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
include hι in
private theorem mvfderiv_pullback_scalar_expansion
    (e : Module.Basis (Fin (Module.finrank ℝ A)) ℝ A)
    {f : A → ℝ} (hf : ContDiff ℝ 1 f) (x : M) :
    mvfderiv I (f ∘ ι) x =
      ∑ j : Fin (Module.finrank ℝ A),
        (fderiv ℝ f (ι x) (e j)) • mvfderiv I (fun y ↦ e.repr (ι y) j) x := by
  have hιd : MDifferentiableAt I 𝓘(ℝ, A) ι x := hι.mdifferentiable (by simp) x
  have hfd : DifferentiableAt ℝ f (ι x) := (hf.differentiable one_ne_zero).differentiableAt
  ext v
  have hcomp : mvfderiv I (f ∘ ι) x v = fderiv ℝ f (ι x) (mvfderiv I ι x v) :=
    mvfderiv_comp_apply_of_differentiableAt hfd hιd v
  rw [hcomp, FunLike.coe_sum, Finset.sum_apply]
  have hrepr : mvfderiv I ι x v = ∑ j, (e.repr (mvfderiv I ι x v) j) • e j :=
    (e.sum_repr (mvfderiv I ι x v)).symm
  conv_lhs => rw [hrepr, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  congr 1
  let L : A →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e.equivFun.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : (fun y ↦ e.repr (ι y) j) = L ∘ ι := by
    funext y
    rfl
  rw [hL]
  exact (L.mvfderiv_comp_apply hιd v).symm

omit [FiniteDimensional ℝ E] [T2Space M] in
include hι in
private theorem hamiltonianDirection_pullback_expansion
    (D₀ : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (e : Module.Basis (Fin (Module.finrank ℝ A)) ℝ A)
    {χ_src : R2 → ℝ} {χ_target : M → ℝ} (hχT : ContMDiff I 𝓘(ℝ) ∞ χ_target)
    {f : R2 × A → ℝ} (hf : ContDiff ℝ ∞ f)
    (P_f : ContinuationHamiltonian I M)
    (hPf : ∀ w x, P_f (w, x) = χ_src w * χ_target x * f (w, ι x))
    (z : ℂ) :
    let w := ρ z
    let x := stripMap u w
    let K_tgt : ContinuationHamiltonian I M :=
      ⟨fun q ↦ χ_target q.2, hχT.comp contMDiff_snd⟩
    let K_coord : Fin (Module.finrank ℝ A) → ContinuationHamiltonian I M := fun j ↦
      ⟨fun q ↦ e.repr (ι q.2) j,
        (((ContinuousLinearMap.proj j).comp
          e.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contMDiff.comp hι).comp
            contMDiff_snd⟩
    continuationHamiltonianDirection D₀ u P_f w =
      (χ_src w * f (w, ι x)) • continuationHamiltonianDirection D₀ u K_tgt w +
      ∑ j : Fin (Module.finrank ℝ A),
        (χ_src w * χ_target x * fderiv ℝ (fun y ↦ f (w, y)) (ι x) (e j)) •
          continuationHamiltonianDirection D₀ u (K_coord j) w := by
  intro w x K_tgt K_coord
  have hf_slice : ContDiff ℝ 1 (fun y : A ↦ f (w, y)) :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
  have h1 : MDifferentiableAt I 𝓘(ℝ) χ_target x := hχT.mdifferentiable (by simp) x
  have h2 : MDifferentiableAt I 𝓘(ℝ) (fun y : M ↦ f (w, ι y)) x :=
    (hf_slice.contMDiff.comp (hι.of_le (by simp))).mdifferentiable (by simp) x
  have hmul : (fun y : M ↦ P_f (w, y)) =
      fun y : M ↦ χ_src w • (χ_target y * f (w, ι y)) := by
    funext y
    rw [hPf, smul_eq_mul, mul_assoc]
  have hmvf : mvfderiv I (fun y : M ↦ P_f (w, y)) x =
      (χ_src w * f (w, ι x)) • mvfderiv I χ_target x +
      ∑ j : Fin (Module.finrank ℝ A),
        (χ_src w * χ_target x * fderiv ℝ (fun y ↦ f (w, y)) (ι x) (e j)) •
          mvfderiv I (fun y ↦ e.repr (ι y) j) x := by
    rw [hmul]
    have hd_prod := (h1.hasMFDerivAt.mul h2.hasMFDerivAt).const_smul (χ_src w)
    have heq : mvfderiv I (fun y : M ↦ χ_src w • (χ_target y * f (w, ι y))) x =
        χ_src w • (χ_target x • mvfderiv I (fun y : M ↦ f (w, ι y)) x +
          f (w, ι x) • mvfderiv I χ_target x) := by
      ext v
      have hm := congrArg (fun L ↦ L v) hd_prod.mfderiv
      simp only [add_apply, smul_apply] at hm
      simp only [add_apply, smul_apply, mvfderiv_apply_eq_mfderiv_apply]
      exact hm
    rw [heq, smul_add, smul_smul, smul_smul, add_comm]
    congr 1
    change (χ_src w * χ_target x) • mvfderiv I ((fun y ↦ f (w, y)) ∘ ι) x = _
    rw [mvfderiv_pullback_scalar_expansion ι hι e hf_slice x, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, mul_assoc]
  unfold continuationHamiltonianDirection
  rw [form.hamiltonianVectorField_def, hmvf, map_add, map_smul, map_sum,
    map_add, map_smul, map_sum]
  congr 1
  · simp only [form.hamiltonianVectorField_def, K_tgt, ContMDiffMap.coeFn_mk, x]
  · apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, map_smul]
    simp only [form.hamiltonianVectorField_def, K_coord, ContMDiffMap.coeFn_mk, x]

include hω hU hι hN hdom hleft in
/-- Construct an `AdmissibleContinuationFamily` over any base `D₀` with exact ends `(P_minus, P_plus)`
and target support `(O_target, K_target)` equipped with a smooth cutoff `χ_target` whose open
support is `O_target`. -/
theorem exists_admissibleContinuationFamily
    (D₀ : ContinuationData form) (P_minus P_plus : StripData form)
    (hNeg : D₀.ExactOnStripData P_minus (Iic 0))
    (hPos : D₀.ExactOnStripData P_plus (Ici 1))
    {O_target K_target : Set M} (hO : IsOpen O_target) (hK : IsCompact K_target)
    (hOK : O_target ⊆ K_target)
    (χ_target : M → ℝ) (hχT : ContMDiff I 𝓘(ℝ) ∞ χ_target)
    (hχT_supp : Function.support χ_target = O_target) :
    Nonempty (AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target) := by
  classical
  -- Step 1: Smooth source cutoff `χ_src` with `Function.support χ_src = ρ '' sourceCore`.
  have hSrcOpen : IsOpen (ρ '' sourceCore) := (ρ).toHomeomorph.isOpenMap _ isOpen_sourceCore
  obtain ⟨χ_src, hχS_supp, hχS_smooth, _⟩ := hSrcOpen.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hχS_tsupp : tsupport χ_src = ρ '' closure sourceCore := by
    rw [tsupport, hχS_supp]
    exact ((ρ).toHomeomorph.image_closure sourceCore).symm
  have hχS_compact : IsCompact (tsupport χ_src) := by
    rw [hχS_tsupp]
    exact isCompact_closure_sourceCore.image (ρ).continuous
  -- Step 2: Compact ambient box `K_amb` containing `tsupport χ_src ×ˢ (ι '' K_target)` in interior.
  have hProdK : IsCompact (tsupport χ_src ×ˢ (ι '' K_target)) :=
    hχS_compact.prod (hK.image hι.continuous)
  obtain ⟨K₀, hK₀_comp, hK₀_int⟩ := exists_compact_superset hProdK
  let K_amb : Compacts (R2 × A) := ⟨K₀, hK₀_comp⟩
  -- Step 3: Define the linear perturbation family `pert b (w, x) = χ_src w * χ_target x * scalarHilbertMap K_amb b (w, ι x)`.
  have hJointPert : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (Λ × R2) × M ↦
        χ_src q.1.2 * χ_target q.2 * scalarHilbertMap K_amb q.1.1 (q.1.2, ι q.2)) := by
    have h1 : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞ (fun q : (Λ × R2) × M ↦ χ_src q.1.2) :=
      hχS_smooth.contMDiff.comp (contMDiff_snd.comp contMDiff_fst)
    have h2 : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞ (fun q : (Λ × R2) × M ↦ χ_target q.2) :=
      hχT.comp contMDiff_snd
    have h3 : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞
        (fun q : (Λ × R2) × M ↦ scalarHilbertMap K_amb q.1.1 (q.1.2, ι q.2)) := by
      have harg : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ, Λ × (R2 × A)) ∞
          (fun q : (Λ × R2) × M ↦ (q.1.1, (q.1.2, ι q.2))) :=
        (contMDiff_fst.comp contMDiff_fst).prodMk_space
          ((contMDiff_snd.comp contMDiff_fst).prodMk_space (hι.comp contMDiff_snd))
      exact (contDiff_scalarHilbertMap_eval K_amb).contMDiff.comp harg
    exact (h1.mul h2).mul h3
  let pert (b : Λ) : ContinuationHamiltonian I M :=
    ⟨fun q ↦ χ_src q.1 * χ_target q.2 * scalarHilbertMap K_amb b (q.1, ι q.2),
      hJointPert.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)⟩
  let dat (b : Λ) : ContinuationData form := D₀.perturbHamiltonian (pert b) 1
  have hJointHam : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞
      (fun q : (Λ × R2) × M ↦ (dat q.1.1).hamiltonian (q.1.2, q.2)) := by
    have hD0 : ContMDiff ((𝓘(ℝ, Λ).prod S).prod I) 𝓘(ℝ) ∞
        (fun q : (Λ × R2) × M ↦ D₀.hamiltonian (q.1.2, q.2)) :=
      D₀.hamiltonian.contMDiff.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
    have heq : (fun q : (Λ × R2) × M ↦ (dat q.1.1).hamiltonian (q.1.2, q.2)) =
        fun q ↦ D₀.hamiltonian (q.1.2, q.2) - pert q.1.1 (q.1.2, q.2) := by
      funext q
      simp [dat, pert]
    rw [heq]
    exact hD0.sub hJointPert
  have hTsupp (b : Λ) : tsupport (pert b : R2 × M → ℝ) ⊆ (ρ '' closure sourceCore) ×ˢ K_target := by
    have hsub : Function.support (pert b : R2 × M → ℝ) ⊆ (ρ '' sourceCore) ×ˢ O_target := by
      intro q hq
      rw [Function.mem_support] at hq
      change χ_src q.1 * χ_target q.2 * scalarHilbertMap K_amb b (q.1, ι q.2) ≠ 0 at hq
      have h1 : χ_src q.1 ≠ 0 := fun h ↦ hq (by simp [h])
      have h2 : χ_target q.2 ≠ 0 := fun h ↦ hq (by simp [h])
      exact ⟨hχS_supp ▸ h1, hχT_supp ▸ h2⟩
    have hcl : IsClosed ((ρ '' closure sourceCore) ×ˢ K_target) :=
      (isCompact_closure_sourceCore.image (ρ).continuous).isClosed.prod hK.isClosed
    exact closure_minimal (hsub.trans (prod_mono (image_mono subset_closure) hOK)) hcl
  have hCompSupp (b : Λ) : HasCompactSupport (pert b : R2 × M → ℝ) :=
    ((isCompact_closure_sourceCore.image (ρ).continuous).prod hK).of_isClosed_subset
      (isClosed_tsupport _) (hTsupp b)
  have hOffSrc (b : Λ) {w : R2} (hw : w ∉ ρ '' closure sourceCore) (x : M) :
      pert b (w, x) = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hw (hTsupp b h).1
  have hNegB (b : Λ) : (dat b).ExactOnStripData P_minus (Iic 0) := by
    refine ⟨fun s hs t x ↦ ?_, fun s hs t x ↦ hNeg.complexStructure s hs t x⟩
    have hnot : (s, t) ∉ ρ '' closure sourceCore := by
      rw [real_closure_sourceCore_eq]
      intro hmem
      have : (1 / 4 : ℝ) ≤ s := hmem.1.1
      linarith [show s ≤ 0 from hs]
    simp only [dat, ContinuationData.perturbHamiltonian_apply]
    rw [hOffSrc b hnot x, smul_zero, sub_zero]
    exact hNeg.hamiltonian s hs t x
  have hPosB (b : Λ) : (dat b).ExactOnStripData P_plus (Ici 1) := by
    refine ⟨fun s hs t x ↦ ?_, fun s hs t x ↦ hPos.complexStructure s hs t x⟩
    have hnot : (s, t) ∉ ρ '' closure sourceCore := by
      rw [real_closure_sourceCore_eq]
      intro hmem
      have : s ≤ (3 / 4 : ℝ) := hmem.1.2
      linarith [show (1 : ℝ) ≤ s from hs]
    simp only [dat, ContinuationData.perturbHamiltonian_apply]
    rw [hOffSrc b hnot x, smul_zero, sub_zero]
    exact hPos.hamiltonian s hs t x
  have hCylB (b : Λ) : (dat b).CylindricalEnds 1 (fun t x ↦ P_minus.hamiltonian (t, x))
      (fun t x ↦ P_plus.hamiltonian (t, x)) :=
    ⟨fun s hs t x ↦ (hNegB b).hamiltonian s (show s ≤ 0 by linarith) t x,
     fun s hs t x ↦ (hPosB b).hamiltonian s (show (1 : ℝ) ≤ s by linarith) t x⟩
  have hCyl0 : D₀.CylindricalEnds 1 (fun t x ↦ P_minus.hamiltonian (t, x))
      (fun t x ↦ P_plus.hamiltonian (t, x)) :=
    ⟨fun s hs t x ↦ hNeg.hamiltonian s (show s ≤ 0 by linarith) t x,
     fun s hs t x ↦ hPos.hamiltonian s (show (1 : ℝ) ≤ s by linarith) t x⟩
  -- Step 4: Curvature cost bound linear in `‖b‖`.
  have hCurvBound : ∀ {C : Set M}, IsCompact C →
      ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ ∀ (b : Λ) (v : R2 → M),
        Continuous v → (∀ z ∈ Floer.openStrip, v z ∈ C) →
        (∫ z in Floer.openStrip, |(dat b).curvature z (v z)|) ≤ B₀ + B₁ * ‖b‖ := by
    intro C hC
    obtain ⟨B₀, hB₀, hCost0⟩ := D₀.exists_curvature_cost_bound hCyl0 hC
    obtain ⟨M_f, hMf, hMf_le⟩ := scalarHilbertMap_abs_le K_amb
    obtain ⟨M_df, hMdf, hMdf_le⟩ := scalarHilbertMap_norm_fderiv_le K_amb
    have hBox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M_s, hMs⟩ := hBox.exists_bound_of_continuousOn hχS_smooth.continuous.continuousOn
    obtain ⟨M_ds, hMds⟩ := hBox.exists_bound_of_continuousOn
      (hχS_smooth.continuous_fderiv (by simp)).continuousOn
    obtain ⟨M_t, hMt⟩ := hC.exists_bound_of_continuousOn hχT.continuous.continuousOn
    let A_curv : ℝ := (max M_ds 0 * M_f + max M_s 0 * M_df) * max M_t 0
    have hA_curv : 0 ≤ A_curv := by positivity
    let vol : ℝ := volume.real (Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    have hvol : 0 ≤ vol := measureReal_nonneg
    refine ⟨B₀, A_curv * vol, hB₀.le, mul_nonneg hA_curv hvol, fun b v hv hvC ↦ ?_⟩
    let G : ContinuationData form := { D₀ with hamiltonian := pert b }
    have hGends : G.CylindricalEnds 1 (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
      constructor
      · intro s hs t x
        change pert b ((s, t), x) = 0
        apply hOffSrc b
        rw [real_closure_sourceCore_eq]
        intro hmem; linarith [hmem.1.1]
      · intro s hs t x
        change pert b ((s, t), x) = 0
        apply hOffSrc b
        rw [real_closure_sourceCore_eq]
        intro hmem; linarith [hmem.1.2]
    have hGbound : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ C,
        |G.curvature z x| ≤ A_curv * ‖b‖ := by
      intro z hz x hx
      let f_b := scalarHilbertMap K_amb b
      have hfd1 : DifferentiableAt ℝ χ_src z :=
        (hχS_smooth.differentiable (by simp)).differentiableAt
      have hfd2 : DifferentiableAt ℝ (fun w : R2 ↦ f_b (w, ι x)) z :=
        ((f_b.contDiff.differentiable (by simp)).differentiableAt).comp z
          (differentiableAt_id.prodMk (differentiableAt_const _))
      have hGcurv : G.curvature z x =
          χ_target x * (fderiv ℝ χ_src z (1, 0) * f_b (z, ι x) +
            χ_src z * fderiv ℝ (fun w : R2 ↦ f_b (w, ι x)) z (1, 0)) := by
        unfold ContinuationData.curvature
        change fderiv ℝ (fun w : R2 ↦ χ_src w * χ_target x * f_b (w, ι x)) z (1, 0) = _
        have hfun : (fun w : R2 ↦ χ_src w * χ_target x * f_b (w, ι x)) =
            fun w ↦ χ_target x • (χ_src w * f_b (w, ι x)) := by
          funext w; simp only [smul_eq_mul]; ring
        rw [hfun, fderiv_fun_const_smul (hfd1.fun_mul hfd2), smul_apply, smul_eq_mul,
          fderiv_fun_mul hfd1 hfd2, add_apply, smul_apply,
          smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [hGcurv, abs_mul]
      have hMt0 : |χ_target x| ≤ M_t := by simpa only [Real.norm_eq_abs] using hMt x hx
      have hMt' : |χ_target x| ≤ max M_t 0 := hMt0.trans (le_max_left _ _)
      have hMs0 : |χ_src z| ≤ M_s := by simpa only [Real.norm_eq_abs] using hMs z hz
      have hMs' : |χ_src z| ≤ max M_s 0 := hMs0.trans (le_max_left _ _)
      have hMds' : ‖fderiv ℝ χ_src z‖ ≤ max M_ds 0 := (hMds z hz).trans (le_max_left _ _)
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have hterm1 : |fderiv ℝ χ_src z (1, 0) * f_b (z, ι x)| ≤ max M_ds 0 * M_f * ‖b‖ := by
        rw [abs_mul]
        have ha : |fderiv ℝ χ_src z (1, 0)| ≤ max M_ds 0 := by
          simpa only [Real.norm_eq_abs, h10, mul_one] using
            ((fderiv ℝ χ_src z).le_opNorm (1, 0)).trans (mul_le_mul_of_nonneg_right hMds' (norm_nonneg _))
        have hb : |f_b (z, ι x)| ≤ M_f * ‖b‖ := hMf_le b (z, ι x)
        calc |fderiv ℝ χ_src z (1, 0)| * |f_b (z, ι x)|
            ≤ max M_ds 0 * (M_f * ‖b‖) := mul_le_mul ha hb (abs_nonneg _) (le_max_right _ _)
          _ = max M_ds 0 * M_f * ‖b‖ := by ring
      have hterm2 : |χ_src z * fderiv ℝ (fun w : R2 ↦ f_b (w, ι x)) z (1, 0)| ≤
          max M_s 0 * M_df * ‖b‖ := by
        rw [abs_mul]
        have hcomp : fderiv ℝ (fun w : R2 ↦ f_b (w, ι x)) z (1, 0) =
            fderiv ℝ (fun q : R2 × A ↦ f_b q) (z, ι x) ((1, 0), 0) := by
          have hd := ((f_b.contDiff.differentiable (by simp)).differentiableAt (x := (z, ι x))).hasFDerivAt.comp
            z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (ι x) z))
          simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, zero_apply] using
            congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (1, 0)) hd.fderiv
        have hnorm10 : ‖(((1 : ℝ), (0 : ℝ)), (0 : A))‖ = 1 := by simp [Prod.norm_def]
        have hb : |fderiv ℝ (fun w : R2 ↦ f_b (w, ι x)) z (1, 0)| ≤ M_df * ‖b‖ := by
          rw [hcomp]
          have hle := (fderiv ℝ (fun q : R2 × A ↦ f_b q) (z, ι x)).le_opNorm ((1, 0), 0)
          rw [Real.norm_eq_abs, hnorm10, mul_one] at hle
          exact hle.trans (hMdf_le b (z, ι x))
        calc |χ_src z| * |fderiv ℝ (fun w : R2 ↦ f_b (w, ι x)) z (1, 0)|
            ≤ max M_s 0 * (M_df * ‖b‖) := mul_le_mul hMs' hb (abs_nonneg _) (le_max_right _ _)
          _ = max M_s 0 * M_df * ‖b‖ := by ring
      calc |χ_target x| * |fderiv ℝ χ_src z (1, 0) * f_b (z, ι x) +
              χ_src z * fderiv ℝ (fun w : R2 ↦ f_b (w, ι x)) z (1, 0)|
          ≤ max M_t 0 * (max M_ds 0 * M_f * ‖b‖ + max M_s 0 * M_df * ‖b‖) :=
            mul_le_mul hMt' ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
              (abs_nonneg _) (le_max_right _ _)
        _ = A_curv * ‖b‖ := by dsimp only [A_curv]; ring
    have hCostG := G.curvature_cost_le_of_bound hGends hGbound v hvC
    have hcurv_eq (z : R2) : (dat b).curvature z (v z) = D₀.curvature z (v z) - G.curvature z (v z) := by
      have hd0 : DifferentiableAt ℝ (fun w : R2 ↦ D₀.hamiltonian (w, v z)) z :=
        ((D₀.hamiltonian.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
          (by simp)).differentiableAt
      have hd1 : DifferentiableAt ℝ (fun w : R2 ↦ pert b (w, v z)) z :=
        (((pert b).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable
          (by simp)).differentiableAt
      unfold ContinuationData.curvature
      simp only [dat, ContinuationData.perturbHamiltonian_apply, one_smul]
      rw [fderiv_fun_sub hd0 hd1, sub_apply]
    have hInt0 : IntegrableOn (fun z ↦ |D₀.curvature z (v z)|) Floer.openStrip := by
      let B : Set R2 := Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
      have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Ioo
      have hS : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
      have hc : Continuous (fun z ↦ |D₀.curvature z (v z)|) :=
        (D₀.continuous_curvature.comp (continuous_id.prodMk hv)).abs
      have h1 : IntegrableOn (fun z ↦ |D₀.curvature z (v z)|) B :=
        (hc.continuousOn.integrableOn_compact hBox).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
      have h2 : IntegrableOn (fun z ↦ |D₀.curvature z (v z)|) (Floer.openStrip \ B) :=
        integrableOn_zero.congr_fun
          (fun z hz ↦ by rw [hCyl0.curvature_eq_zero (fun h ↦ hz.2 ⟨h, hz.1⟩) (v z), abs_zero])
          (hS.diff hB)
      exact (h1.union h2).mono_set (fun z hz ↦ by by_cases h : z ∈ B; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
    have hIntG : IntegrableOn (fun z ↦ |G.curvature z (v z)|) Floer.openStrip := by
      let B : Set R2 := Icc (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
      have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Ioo
      have hS : MeasurableSet Floer.openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
      have hc : Continuous (fun z ↦ |G.curvature z (v z)|) :=
        (G.continuous_curvature.comp (continuous_id.prodMk hv)).abs
      have h1 : IntegrableOn (fun z ↦ |G.curvature z (v z)|) B :=
        (hc.continuousOn.integrableOn_compact hBox).mono_set (prod_mono subset_rfl Ioo_subset_Icc_self)
      have h2 : IntegrableOn (fun z ↦ |G.curvature z (v z)|) (Floer.openStrip \ B) :=
        integrableOn_zero.congr_fun
          (fun z hz ↦ by rw [hGends.curvature_eq_zero (fun h ↦ hz.2 ⟨h, hz.1⟩) (v z), abs_zero])
          (hS.diff hB)
      exact (h1.union h2).mono_set (fun z hz ↦ by by_cases h : z ∈ B; exact Or.inl h; exact Or.inr ⟨hz, h⟩)
    have hIntB : IntegrableOn (fun z ↦ |(dat b).curvature z (v z)|) Floer.openStrip := by
      refine (hInt0.add hIntG).mono'
        (((dat b).continuous_curvature.comp (continuous_id.prodMk hv)).abs.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs, hcurv_eq]
      exact abs_sub _ _
    calc (∫ z in Floer.openStrip, |(dat b).curvature z (v z)|)
        ≤ ∫ z in Floer.openStrip, (|D₀.curvature z (v z)| + |G.curvature z (v z)|) :=
          integral_mono hIntB (hInt0.add hIntG) fun z ↦ by rw [hcurv_eq]; exact abs_sub _ _
      _ = (∫ z in Floer.openStrip, |D₀.curvature z (v z)|) +
            (∫ z in Floer.openStrip, |G.curvature z (v z)|) := integral_add hInt0 hIntG
      _ ≤ B₀ + (A_curv * ‖b‖) * vol := add_le_add (hCost0 v hvC) hCostG
      _ = B₀ + (A_curv * vol) * ‖b‖ := by ring
  -- Step 5: Unified `C^1` bound in any continuous frame for arbitrary `f : SmoothScalar K_amb`.
  have hUnifiedFrame : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {Ω : Opens ℂ} (_hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
      (u : C(ChordInterval × ChordInterval, M))
      (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
      (_hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
        ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
        ContinuousOn (fun z ↦ frame z (v z)) Ω),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : SmoothScalar K_amb) (P_f : ContinuationHamiltonian I M),
        (∀ w x, P_f (w, x) = χ_src w * χ_target x * f (w, ι x)) →
        ∀ z : ℂ,
          (z ∉ closure sourceCore → continuationHamiltonianDirection D₀ u P_f (ρ z) = 0) ∧
          (z ∈ Ω → ‖frame z (continuationHamiltonianDirection D₀ u P_f (ρ z))‖ ≤
            C * ‖scalarFiniteReading K_amb 1 f‖) := by
    intro V _ _ Ω hΩ u frame hframe
    let e := Module.finBasis ℝ A
    let K_tgt : ContinuationHamiltonian I M := ⟨fun q ↦ χ_target q.2, hχT.comp contMDiff_snd⟩
    let K_coord : Fin (Module.finrank ℝ A) → ContinuationHamiltonian I M := fun j ↦
      ⟨fun q ↦ e.repr (ι q.2) j,
        (((ContinuousLinearMap.proj j).comp
          e.equivFun.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contMDiff.comp hι).comp
            contMDiff_snd⟩
    have hu_cont : Continuous (stripMap u) :=
      u.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
        ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd))
    have hV0_cont : ContinuousOn
        (fun z ↦ frame z (continuationHamiltonianDirection D₀ u K_tgt (ρ z))) Ω :=
      hframe _ (((continuous_continuationHamiltonianDirection hω D₀ u K_tgt hu_cont).comp
        (ρ).continuous).continuousOn)
    have hVj_cont (j : Fin (Module.finrank ℝ A)) : ContinuousOn
        (fun z ↦ frame z (continuationHamiltonianDirection D₀ u (K_coord j) (ρ z))) Ω :=
      hframe _ (((continuous_continuationHamiltonianDirection hω D₀ u (K_coord j) hu_cont).comp
        (ρ).continuous).continuousOn)
    obtain ⟨M_s, hMs⟩ := isCompact_closure_sourceCore.exists_bound_of_continuousOn
      (hχS_smooth.continuous.comp (ρ).continuous).continuousOn
    obtain ⟨M_t, hMt⟩ := isCompact_closure_sourceCore.exists_bound_of_continuousOn
      (hχT.continuous.comp (hu_cont.comp (ρ).continuous)).continuousOn
    obtain ⟨M_0, hM0⟩ := isCompact_closure_sourceCore.exists_bound_of_continuousOn (hV0_cont.mono hΩ)
    have hMj_ex (j : Fin (Module.finrank ℝ A)) :
        ∃ M : ℝ, ∀ z ∈ closure sourceCore,
          ‖frame z (continuationHamiltonianDirection D₀ u (K_coord j) (ρ z))‖ ≤ M :=
      isCompact_closure_sourceCore.exists_bound_of_continuousOn ((hVj_cont j).mono hΩ)
    choose M_j hMj using hMj_ex
    let C : ℝ := max M_s 0 * max M_0 0 +
      ∑ j : Fin (Module.finrank ℝ A), max M_s 0 * max M_t 0 * ‖e j‖ * max (M_j j) 0
    have hC0 : 0 ≤ C := by
      dsimp only [C]
      refine add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
        (Finset.sum_nonneg fun j _ ↦ ?_)
      positivity
    refine ⟨C, hC0, fun f P_f hPf z ↦ ?_⟩
    have hzero_off (hz : z ∉ closure sourceCore) :
        continuationHamiltonianDirection D₀ u P_f (ρ z) = 0 := by
      have hnot : ρ z ∉ ρ '' closure sourceCore := fun ⟨z', hz', heq⟩ ↦ hz ((ρ).injective heq ▸ hz')
      have hχ0 : χ_src (ρ z) = 0 :=
        image_eq_zero_of_notMem_tsupport (hχS_tsupp.symm ▸ hnot)
      have hfun : (fun x : M ↦ P_f (ρ z, x)) = fun _ ↦ 0 := by
        funext x; rw [hPf, hχ0, zero_mul, zero_mul]
      change D₀.complexStructure.tangentEndomorphism (ρ z, stripMap u (ρ z))
        (form.hamiltonianVectorField (fun x ↦ P_f (ρ z, x)) (stripMap u (ρ z))) = 0
      rw [hfun, form.hamiltonianVectorField_const]
      exact map_zero _
    refine ⟨hzero_off, fun hzΩ ↦ ?_⟩
    by_cases hz : z ∈ closure sourceCore
    · have hexp := hamiltonianDirection_pullback_expansion ι hι D₀ u e hχT f.contDiff P_f hPf z
      dsimp only at hexp
      rw [hexp, map_add, map_smul, map_sum]
      let f1 := scalarFiniteReading K_amb 1 f
      have hf0 : |f (ρ z, ι (stripMap u (ρ z)))| ≤ ‖f1‖ := by
        have h := f1.norm_iteratedFDeriv_le_norm (Nat.zero_le 1) (ρ z, ι (stripMap u (ρ z)))
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
        simpa only [f1, scalarFiniteReading_apply] using h
      have hf1 (j : Fin (Module.finrank ℝ A)) :
          |fderiv ℝ (fun y : A ↦ f (ρ z, y)) (ι (stripMap u (ρ z))) (e j)| ≤ ‖e j‖ * ‖f1‖ := by
        have hcomp : fderiv ℝ (fun y : A ↦ f (ρ z, y)) (ι (stripMap u (ρ z))) (e j) =
            fderiv ℝ (fun q : R2 × A ↦ f q) (ρ z, ι (stripMap u (ρ z))) (0, e j) := by
          have hd := ((f.contDiff.differentiable (by simp)).differentiableAt
              (x := (ρ z, ι (stripMap u (ρ z))))).hasFDerivAt.comp
            (ι (stripMap u (ρ z))) ((hasFDerivAt_const (ρ z) _).prodMk (hasFDerivAt_id (𝕜 := ℝ) _))
          simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
            zero_apply, ContinuousLinearMap.id_apply] using
            congrArg (fun L : A →L[ℝ] ℝ ↦ L (e j)) hd.fderiv
        rw [hcomp]
        have hle := (fderiv ℝ (fun q : R2 × A ↦ f q) (ρ z, ι (stripMap u (ρ z)))).le_opNorm (0, e j)
        have hnorm : ‖((0 : R2), e j)‖ = ‖e j‖ := by simp [Prod.norm_def]
        rw [Real.norm_eq_abs, hnorm] at hle
        have h1 := f1.norm_iteratedFDeriv_le_norm (le_refl 1) (ρ z, ι (stripMap u (ρ z)))
        rw [norm_iteratedFDeriv_one] at h1
        have hfun : (f1 : R2 × A → ℝ) = (f : R2 × A → ℝ) := funext (scalarFiniteReading_apply K_amb 1 f)
        rw [hfun] at h1
        calc |fderiv ℝ (fun q : R2 × A ↦ f q) (ρ z, ι (stripMap u (ρ z))) (0, e j)|
            ≤ ‖fderiv ℝ (fun q : R2 × A ↦ f q) (ρ z, ι (stripMap u (ρ z)))‖ * ‖e j‖ := hle
          _ ≤ ‖f1‖ * ‖e j‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = ‖e j‖ * ‖f1‖ := mul_comm _ _
      have hMs0 : |χ_src (ρ z)| ≤ M_s := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hMs z hz
      have hMs' : |χ_src (ρ z)| ≤ max M_s 0 := hMs0.trans (le_max_left _ _)
      have hMt0 : |χ_target (stripMap u (ρ z))| ≤ M_t := by
        simpa only [Real.norm_eq_abs, Function.comp_apply] using hMt z hz
      have hMt' : |χ_target (stripMap u (ρ z))| ≤ max M_t 0 := hMt0.trans (le_max_left _ _)
      have hM0' : ‖frame z (continuationHamiltonianDirection D₀ u K_tgt (ρ z))‖ ≤ max M_0 0 :=
        (hM0 z hz).trans (le_max_left _ _)
      calc ‖(χ_src (ρ z) * f (ρ z, ι (stripMap u (ρ z)))) •
                frame z (continuationHamiltonianDirection D₀ u K_tgt (ρ z)) +
              ∑ j, frame z ((χ_src (ρ z) * χ_target (stripMap u (ρ z)) *
                fderiv ℝ (fun y ↦ f (ρ z, y)) (ι (stripMap u (ρ z))) (e j)) •
                  continuationHamiltonianDirection D₀ u (K_coord j) (ρ z))‖
          ≤ ‖(χ_src (ρ z) * f (ρ z, ι (stripMap u (ρ z)))) •
                frame z (continuationHamiltonianDirection D₀ u K_tgt (ρ z))‖ +
            ∑ j, ‖frame z ((χ_src (ρ z) * χ_target (stripMap u (ρ z)) *
                fderiv ℝ (fun y ↦ f (ρ z, y)) (ι (stripMap u (ρ z))) (e j)) •
                  continuationHamiltonianDirection D₀ u (K_coord j) (ρ z))‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ max M_s 0 * max M_0 0 * ‖f1‖ +
            ∑ j, (max M_s 0 * max M_t 0 * ‖e j‖ * max (M_j j) 0) * ‖f1‖ := by
            refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
            · rw [norm_smul, Real.norm_eq_abs, abs_mul]
              calc |χ_src (ρ z)| * |f (ρ z, ι (stripMap u (ρ z)))| *
                      ‖frame z (continuationHamiltonianDirection D₀ u K_tgt (ρ z))‖
                  ≤ (max M_s 0 * ‖f1‖) * max M_0 0 :=
                    mul_le_mul (mul_le_mul hMs' hf0 (abs_nonneg _) (le_max_right _ _))
                      hM0' (norm_nonneg _) (by positivity)
                _ = max M_s 0 * max M_0 0 * ‖f1‖ := by ring
            · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul]
              have hMj' : ‖frame z (continuationHamiltonianDirection D₀ u (K_coord j) (ρ z))‖ ≤
                  max (M_j j) 0 := (hMj j z hz).trans (le_max_left _ _)
              calc |χ_src (ρ z)| * |χ_target (stripMap u (ρ z))| *
                      |fderiv ℝ (fun y ↦ f (ρ z, y)) (ι (stripMap u (ρ z))) (e j)| *
                      ‖frame z (continuationHamiltonianDirection D₀ u (K_coord j) (ρ z))‖
                  ≤ ((max M_s 0 * max M_t 0) * (‖e j‖ * ‖f1‖)) * max (M_j j) 0 :=
                    mul_le_mul (mul_le_mul (mul_le_mul hMs' hMt' (abs_nonneg _) (le_max_right _ _))
                      (hf1 j) (abs_nonneg _) (by positivity)) hMj' (norm_nonneg _) (by positivity)
                _ = (max M_s 0 * max M_t 0 * ‖e j‖ * max (M_j j) 0) * ‖f1‖ := by ring
        _ = C * ‖f1‖ := by
            rw [← Finset.sum_mul, ← add_mul]
    · rw [hzero_off hz, map_zero, norm_zero]
      exact mul_nonneg hC0 (norm_nonneg _)
  -- Step 6: Package `AdmissibleContinuationFamily`.
  have hHamZero (b : Λ) (w : R2) (x : M) (h : w ∉ ρ '' sourceCore ∨ x ∈ closure (K_targetᶜ)) :
      form.hamiltonianVectorField (fun y ↦ pert b (w, y)) x = 0 := by
    rcases h with hw | hx
    · have hχ0 : χ_src w = 0 := by
        by_contra hne
        exact hw (hχS_supp ▸ hne)
      have hfun : (fun y : M ↦ pert b (w, y)) = fun _ ↦ 0 := by
        funext y
        change χ_src w * χ_target y * scalarHilbertMap K_amb b (w, ι y) = 0
        rw [hχ0, zero_mul, zero_mul]
      rw [hfun, form.hamiltonianVectorField_const]
      rfl
    · let X (y : M) : TangentSpace I y :=
        form.hamiltonianVectorField (fun z ↦ pert b (w, z)) y
      have hX_off : ∀ y ∈ K_targetᶜ, X y = 0 := by
        intro y hy
        have hloc : (fun z : M ↦ pert b (w, z)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
          have hχ0 : χ_target z = 0 := by
            by_contra hne
            exact hz (hOK (hχT_supp ▸ hne))
          change χ_src w * χ_target z * scalarHilbertMap K_amb b (w, ι z) = 0
          rw [hχ0, mul_zero, zero_mul]
        dsimp only [X]
        rw [form.hamiltonianVectorField_def, hloc.mvfderiv_eq, ← form.hamiltonianVectorField_def,
          form.hamiltonianVectorField_const]
        rfl
      have hK_pert : ContMDiff ((S).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
          (uncurry (fun z y ↦ pert b (z, y))) := (pert b).contMDiff.of_le (by simp)
      have hX_cont : Continuous (fun y : M ↦ (⟨y, X y⟩ : TangentBundle I M)) :=
        (hω.contMDiff_hamiltonianVectorField_uncurry (J := S) (n := 0) (by simp) hK_pert).continuous.comp
          (continuous_const.prodMk continuous_id)
      let tr := trivializationAt E (TangentSpace I) x
      have hxtr : x ∈ tr.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
      let g : M → E := fun y ↦ (tr ⟨y, X y⟩).2
      have hg_cont : ContinuousAt g x :=
        continuousAt_snd.comp
          ((tr.continuousOn.continuousAt (tr.open_source.mem_nhds
            (by rw [tr.mem_source]; exact hxtr))).comp hX_cont.continuousAt)
      have hxcl : x ∈ closure (K_targetᶜ ∩ tr.baseSet) := by
        rw [mem_closure_iff_nhds]
        intro V hV
        obtain ⟨y, hyV, hyK⟩ := mem_closure_iff_nhds.1 hx (V ∩ tr.baseSet)
          (inter_mem hV (tr.open_baseSet.mem_nhds hxtr))
        exact ⟨y, hyV.1, hyK, hyV.2⟩
      have : (𝓝[K_targetᶜ ∩ tr.baseSet] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
      have hg0 : Tendsto g (𝓝[K_targetᶜ ∩ tr.baseSet] x) (𝓝 0) := by
        refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
        change (0 : E) = (tr ⟨y, X y⟩).2
        rw [hX_off y hy.1]
        exact (tr.linear ℝ hy.2).map_zero.symm
      have hgx : g x = 0 := tendsto_nhds_unique (hg_cont.mono_left nhdsWithin_le_nhds) hg0
      apply (tr.continuousLinearEquivAt ℝ x hxtr).injective
      change g x = (tr ⟨x, 0⟩).2
      rw [hgx, (tr.linear ℝ hxtr).map_zero]
  refine ⟨⟨pert, dat, fun _ ↦ rfl, ?_, ?_, ?_, hJointPert, hJointHam, fun _ ↦ rfl,
    hCompSupp, hTsupp, hHamZero, hNegB, hPosB, hCylB, ?_, hCurvBound, ?_, ?_⟩⟩
  · intro p
    change χ_src p.1 * χ_target p.2 * scalarHilbertMap K_amb 0 (p.1, ι p.2) = 0
    simp
  · intro b₁ b₂ p
    change χ_src p.1 * χ_target p.2 * scalarHilbertMap K_amb (b₁ + b₂) (p.1, ι p.2) =
      χ_src p.1 * χ_target p.2 * scalarHilbertMap K_amb b₁ (p.1, ι p.2) +
      χ_src p.1 * χ_target p.2 * scalarHilbertMap K_amb b₂ (p.1, ι p.2)
    rw [map_add]
    change χ_src p.1 * χ_target p.2 * (scalarHilbertMap K_amb b₁ (p.1, ι p.2) +
      scalarHilbertMap K_amb b₂ (p.1, ι p.2)) = _
    ring
  · intro r b p
    change χ_src p.1 * χ_target p.2 * scalarHilbertMap K_amb (r • b) (p.1, ι p.2) =
      r * (χ_src p.1 * χ_target p.2 * scalarHilbertMap K_amb b (p.1, ι p.2))
    rw [map_smul]
    change χ_src p.1 * χ_target p.2 * (r * scalarHilbertMap K_amb b (p.1, ι p.2)) = _
    ring
  · intro b u z
    simpa only [dat, one_smul] using continuationNativeResidual_perturbHamiltonian D₀ u (pert b) z 1
  · -- `frame_direction_bound`
    intro V _ _ Ω hΩ u frame hframe
    obtain ⟨C, hC0, hU⟩ := hUnifiedFrame hΩ u frame hframe
    refine ⟨C * ‖scalarHilbertReading K_amb 1‖, mul_nonneg hC0 (norm_nonneg _), fun b z ↦ ?_⟩
    obtain ⟨hz1, hz2⟩ := hU (scalarHilbertMap K_amb b) (pert b) (fun _ _ ↦ rfl) z
    refine ⟨hz1, fun hzΩ ↦ (hz2 hzΩ).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((scalarHilbertReading K_amb 1).le_opNorm b) hC0
  · -- `dense_directions`
    intro V _ _ Ω hΩ W_u hW_open hW_sub u hVisit frame hframe K hKc hKW
    obtain ⟨C, hC0, hUnif⟩ := hUnifiedFrame hΩ u frame hframe
    have hu_cont : Continuous (stripMap u) :=
      u.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
        ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd))
    -- Construct the lifted ambient test function `f_K : SmoothScalar K_amb`.
    let S_src : Set R2 := Prod.fst '' tsupport (K : R2 × M → ℝ)
    have hS_src_comp : IsCompact S_src := hKc.image continuous_fst
    have hS_src_sub : S_src ⊆ ρ '' W_u := by
      rintro w ⟨p, hp, rfl⟩
      exact (hKW hp).1
    let S_tgt : Set M := (stripMap u) '' S_src
    have hS_tgt_comp : IsCompact S_tgt := hS_src_comp.image hu_cont
    have hS_tgt_sub : S_tgt ⊆ O_target := by
      rintro x ⟨w, hw, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hS_src_sub hw
      exact hVisit z hz
    let V_amb : Set A := U ∩ normalize ⁻¹' O_target
    have hV_amb_open : IsOpen V_amb := hN.continuousOn.isOpen_inter_preimage hU hO
    let S_amb : Set A := ι '' S_tgt
    have hS_amb_comp : IsCompact S_amb := hS_tgt_comp.image hι.continuous
    have hS_amb_sub : S_amb ⊆ V_amb := by
      rintro y ⟨x, hx, rfl⟩
      exact ⟨hdom (mem_univ x), by change normalize (ι x) ∈ O_target; rw [hleft]; exact hS_tgt_sub hx⟩
    let W_amb : Set (R2 × A) := ((ρ '' W_u) ×ˢ V_amb) ∩ interior (K_amb : Set (R2 × A))
    have hW_amb_open : IsOpen W_amb :=
      (((ρ).toHomeomorph.isOpenMap _ hW_open).prod hV_amb_open).inter isOpen_interior
    have hS_prod_sub : S_src ×ˢ S_amb ⊆ W_amb := by
      rintro ⟨w, y⟩ ⟨hw, hy⟩
      refine ⟨⟨hS_src_sub hw, hS_amb_sub hy⟩, hK₀_int ⟨?_, ?_⟩⟩
      · rw [hχS_tsupp]
        exact image_mono (hW_sub.trans subset_closure) (hS_src_sub hw)
      · obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨x, hOK (hS_tgt_sub hx), rfl⟩
    obtain ⟨η, hη_smooth, hη_one, _, hη_supp, _⟩ :=
      (hS_src_comp.prod hS_amb_comp).exists_contMDiff_one_nhds_tsupport_subset
        𝓘(ℝ, R2 × A) hW_amb_open hS_prod_sub
    let f_raw : R2 × A → ℝ := fun q ↦
      if q ∈ (ρ '' W_u) ×ˢ V_amb then
        η q * K (q.1, normalize q.2) / (χ_src q.1 * χ_target (normalize q.2))
      else 0
    have hf_raw_smooth : ContDiff ℝ ∞ f_raw := by
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hq : q ∈ tsupport η
      · have hqW : q ∈ (ρ '' W_u) ×ˢ V_amb := (hη_supp hq).1
        have hopen : ((ρ '' W_u) ×ˢ V_amb) ∈ 𝓝 q :=
          (((ρ).toHomeomorph.isOpenMap _ hW_open).prod hV_amb_open).mem_nhds hqW
        have hev : f_raw =ᶠ[𝓝 q] fun p ↦
            η p * K (p.1, normalize p.2) / (χ_src p.1 * χ_target (normalize p.2)) :=
          Filter.eventually_of_mem hopen fun p hp ↦ ite_eq_left hp
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        have hη_at : ContDiffAt ℝ ∞ η q := hη_smooth.contDiff.contDiffAt
        have hN_at : ContMDiffAt 𝓘(ℝ, R2 × A) I ∞ (fun p : R2 × A ↦ normalize p.2) q :=
          (hN q.2 hqW.2.1).contMDiffAt (hU.mem_nhds hqW.2.1) |>.comp q contDiff_snd.contMDiff.contMDiffAt
        have hK_at : ContDiffAt ℝ ∞ (fun p : R2 × A ↦ K (p.1, normalize p.2)) q :=
          (K.contMDiff.contMDiffAt.comp q (contDiff_fst.contMDiff.contMDiffAt.prodMk hN_at)).contDiffAt
        have hχS_at : ContDiffAt ℝ ∞ (fun p : R2 × A ↦ χ_src p.1) q :=
          (hχS_smooth.comp contDiff_fst).contDiffAt
        have hχT_at : ContDiffAt ℝ ∞ (fun p : R2 × A ↦ χ_target (normalize p.2)) q :=
          (hχT.contMDiffAt.comp q hN_at).contDiffAt
        have hden : χ_src q.1 * χ_target (normalize q.2) ≠ 0 := by
          refine mul_ne_zero ?_ ?_
          · have : q.1 ∈ Function.support χ_src :=
              hχS_supp.symm ▸ image_mono hW_sub hqW.1
            exact this
          · have : normalize q.2 ∈ Function.support χ_target := hχT_supp.symm ▸ hqW.2.2
            exact this
        exact (hη_at.mul hK_at).div (hχS_at.mul hχT_at) hden
      · have hopen : (tsupport η)ᶜ ∈ 𝓝 q := (isClosed_tsupport η).isOpen_compl.mem_nhds hq
        have hev : f_raw =ᶠ[𝓝 q] fun _ ↦ 0 := Filter.eventually_of_mem hopen fun p hp ↦ by
          have hη0 : η p = 0 := image_eq_zero_of_notMem_tsupport hp
          dsimp only [f_raw]
          split_ifs
          · simp [hη0]
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hf_raw_tsupp : tsupport f_raw ⊆ (K_amb : Set (R2 × A)) := by
      have hsub : Function.support f_raw ⊆ tsupport η := by
        intro q hq
        by_contra hnot
        have hη0 : η q = 0 := image_eq_zero_of_notMem_tsupport hnot
        rw [Function.mem_support] at hq
        dsimp only [f_raw] at hq
        split_ifs at hq
        · simp [hη0] at hq
        · exact hq rfl
      exact (closure_minimal hsub (isClosed_tsupport η)).trans
        (hη_supp.trans (inter_subset_right.trans interior_subset))
    let f_K : SmoothScalar K_amb :=
      ⟨f_raw, hf_raw_smooth, fun q hq ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hq (hf_raw_tsupp h))⟩
    let P_fK : ContinuationHamiltonian I M :=
      ⟨fun q ↦ χ_src q.1 * χ_target q.2 * f_K (q.1, ι q.2),
        ((hχS_smooth.contMDiff.comp contMDiff_fst).mul (hχT.comp contMDiff_snd)).mul
          (f_K.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space (hι.comp contMDiff_snd)))⟩
    -- Prove `P_fK` has the exact same Hamiltonian direction as `K` along `u` at every `z : ℂ`.
    have hDirEq (z : ℂ) :
        continuationHamiltonianDirection D₀ u P_fK (ρ z) =
          continuationHamiltonianDirection D₀ u K (ρ z) := by
      unfold continuationHamiltonianDirection
      congr 1
      rw [form.hamiltonianVectorField_def, form.hamiltonianVectorField_def]
      congr 1
      by_cases hw : ρ z ∈ S_src
      · have hmem : (ρ z, ι (stripMap u (ρ z))) ∈ S_src ×ˢ S_amb :=
          ⟨hw, ⟨stripMap u (ρ z), ⟨ρ z, hw, rfl⟩, rfl⟩⟩
        have hη_ev : ∀ᶠ q in 𝓝 (ρ z, ι (stripMap u (ρ z))), η q = 1 :=
          (nhds_le_nhdsSet hmem) hη_one
        have h_cont_map : Continuous (fun x : M ↦ (ρ z, ι x)) :=
          continuous_const.prodMk hι.continuous
        have hη_x : ∀ᶠ x in 𝓝 (stripMap u (ρ z)), η (ρ z, ι x) = 1 :=
          h_cont_map.continuousAt.tendsto.eventually hη_ev
        have hO_x : ∀ᶠ x in 𝓝 (stripMap u (ρ z)), x ∈ O_target :=
          hO.mem_nhds (hS_tgt_sub ⟨ρ z, hw, rfl⟩)
        have hloc : (fun x : M ↦ P_fK (ρ z, x)) =ᶠ[𝓝 (stripMap u (ρ z))] fun x ↦ K (ρ z, x) := by
          filter_upwards [hη_x, hO_x] with x hxη hxO
          change χ_src (ρ z) * χ_target x * f_raw (ρ z, ι x) = K (ρ z, x)
          have hcond : (ρ z, ι x) ∈ (ρ '' W_u) ×ˢ V_amb :=
            ⟨hS_src_sub hw, hdom (mem_univ x), by change normalize (ι x) ∈ O_target; rw [hleft]; exact hxO⟩
          have hχS_ne : χ_src (ρ z) ≠ 0 := by
            have : ρ z ∈ Function.support χ_src := hχS_supp.symm ▸ image_mono hW_sub (hS_src_sub hw)
            exact this
          have hχT_ne : χ_target x ≠ 0 := by
            have : x ∈ Function.support χ_target := hχT_supp.symm ▸ hxO
            exact this
          dsimp only [f_raw]
          rw [ite_eq_left hcond, hxη, one_mul, hleft]
          field_simp [hχS_ne, hχT_ne]
        exact hloc.mvfderiv_eq
      · have hK0 : (fun x : M ↦ K (ρ z, x)) = fun _ ↦ 0 := by
          funext x
          exact image_eq_zero_of_notMem_tsupport fun h ↦ hw ⟨(ρ z, x), h, rfl⟩
        have hP0 : (fun x : M ↦ P_fK (ρ z, x)) = fun _ ↦ 0 := by
          funext x
          change χ_src (ρ z) * χ_target x * f_raw (ρ z, ι x) = 0
          dsimp only [f_raw]
          split_ifs
          · have hKn : K (ρ z, normalize (ι x)) = 0 :=
              image_eq_zero_of_notMem_tsupport fun h ↦ hw ⟨(ρ z, normalize (ι x)), h, rfl⟩
            rw [hKn, mul_zero, zero_div, mul_zero]
          · ring
        rw [hP0, hK0]
    -- Approximate `f_K` in `NormedContDiffMapSupportedIn _ _ 1 K_amb` via `ScalarHilbert`.
    obtain ⟨b, hb⟩ := exists_seq_tendsto_scalarHilbertReading_one K_amb f_K
    refine ⟨b, fun ε hε ↦ ?_⟩
    have hCpos : 0 < C + 1 := by linarith
    filter_upwards [Metric.tendsto_nhds.1 hb (ε / (C + 1)) (div_pos hε hCpos)] with n hn z hzΩ
    rw [← hDirEq z, ← map_sub]
    let d_f : SmoothScalar K_amb := scalarHilbertMap K_amb (b n) - f_K
    let P_df : ContinuationHamiltonian I M :=
      ⟨fun q ↦ χ_src q.1 * χ_target q.2 * d_f (q.1, ι q.2),
        ((hχS_smooth.contMDiff.comp contMDiff_fst).mul (hχT.comp contMDiff_snd)).mul
          (d_f.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space (hι.comp contMDiff_snd)))⟩
    have hdiff_dir :
        continuationHamiltonianDirection D₀ u (pert (b n)) (ρ z) -
          continuationHamiltonianDirection D₀ u P_fK (ρ z) =
        continuationHamiltonianDirection D₀ u P_df (ρ z) := by
      unfold continuationHamiltonianDirection
      rw [← map_sub]
      congr 1
      have hsub_fun : (fun x : M ↦ P_df (ρ z, x)) =
          (fun x ↦ pert (b n) (ρ z, x)) - (fun x ↦ P_fK (ρ z, x)) := by
        funext x
        change χ_src (ρ z) * χ_target x * (scalarHilbertMap K_amb (b n) (ρ z, ι x) - f_K (ρ z, ι x)) =
          χ_src (ρ z) * χ_target x * scalarHilbertMap K_amb (b n) (ρ z, ι x) -
          χ_src (ρ z) * χ_target x * f_K (ρ z, ι x)
        ring
      have hd1 : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ pert (b n) (ρ z, x)) (stripMap u (ρ z)) :=
        ((pert (b n)).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      have hd2 : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ P_fK (ρ z, x)) (stripMap u (ρ z)) :=
        (P_fK.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
      rw [hsub_fun, form.hamiltonianVectorField_sub hd1 hd2]
    rw [hdiff_dir]
    have hbound := (hUnif d_f P_df (fun _ _ ↦ rfl) z).2 hzΩ
    have hnorm_eq : scalarFiniteReading K_amb 1 d_f =
        scalarHilbertReading K_amb 1 (b n) - scalarFiniteReading K_amb 1 f_K := by
      change scalarFiniteReading K_amb 1 (scalarHilbertMap K_amb (b n) - f_K) = _
      rw [map_sub]
      rfl
    rw [hnorm_eq] at hbound
    rw [dist_eq_norm] at hn
    calc ‖frame z (continuationHamiltonianDirection D₀ u P_df (ρ z))‖
        ≤ C * ‖scalarHilbertReading K_amb 1 (b n) - scalarFiniteReading K_amb 1 f_K‖ := hbound
      _ ≤ (C + 1) * ‖scalarHilbertReading K_amb 1 (b n) - scalarFiniteReading K_amb 1 f_K‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hn hCpos
      _ = ε := mul_div_cancel₀ ε hCpos.ne'

end Construction

end JainFirst.Unconditional.ContinuationData
