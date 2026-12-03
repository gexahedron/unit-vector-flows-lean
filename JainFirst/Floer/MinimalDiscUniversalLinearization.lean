module

public import JainFirst.Floer.MinimalDiscLocalizedVariation
public import JainFirst.StripLpCokernel
public import TauCeti.Analysis.Fredholm.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Supported universal surjectivity at a simple native disc

With a fixed state operator and an actual parameter action in compatible
coordinates, every common continuous annihilator vanishes. The proof uses
interior weak adjoint regularity, localized intrinsic target variations, and
adjoint unique continuation from the nonempty moving part of the disc.

The hypotheses explicitly identify the two operators: the state operator
must realize all interior test sections, and the parameter operator must
realize (or approximate) the indicated localized geometric directions.
This does not construct the nonlinear boundary-preserving Sobolev charts
or a global Banach space of auxiliary data.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Floer

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 850000

private theorem minimalDisc_coprod_surjective_of_annihilator
    {X P F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : X →L[ℝ] F} {B : P →L[ℝ] F} (hA : A.IsFredholm)
    (h : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (A x) = 0) → (∀ p, ℓ (B p) = 0) → ℓ = 0) :
    Surjective (A.coprod B) := by
  let : IsClosed (A.range : Set F) := hA.isClosed_range
  let : FiniteDimensional ℝ (F ⧸ A.range) := hA.finite_coker
  let q : F →L[ℝ] F ⧸ A.range := A.range.mkQL
  let C : P →ₗ[ℝ] F ⧸ A.range := (q.comp B).toLinearMap
  have hC : C.range = ⊤ := by
    apply (Subspace.dualAnnihilator_inj).1
    rw [Submodule.dualAnnihilator_top]
    apply (Submodule.eq_bot_iff _).2
    intro φ hφ
    have hzero : (LinearMap.toContinuousLinearMap φ).comp q = 0 := by
      apply h
      · intro x
        change φ (A.range.mkQ (A x)) = 0
        have hx : A.range.mkQ (A x) = 0 :=
          (Submodule.Quotient.mk_eq_zero A.range).2 (LinearMap.mem_range_self A.toLinearMap x)
        rw [hx, map_zero]
      · intro p
        exact ((Submodule.mem_dualAnnihilator φ).1 hφ) _ (LinearMap.mem_range_self C p)
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := A.range.mkQ_surjective y
    exact DFunLike.congr_fun hzero v
  intro y
  obtain ⟨p, hp⟩ := (LinearMap.range_eq_top.1 hC) (q y)
  have hy : A.range.mkQ (y - B p) = 0 := by
    change q (y - B p) = 0
    rw [map_sub, show q (B p) = q y from hp, sub_self]
  obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero A.range).1 hy
  exact ⟨(x, p), (eq_sub_iff_add_eq).1 hx⟩

/-- The actual open source disc as an open domain for compactly supported tests. -/
abbrev openDiscDomain : Opens ℂ := ⟨openDisc, isOpen_ball⟩

variable {E H M X V P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [FiniteDimensional ℝ E] {L : Set M} {u : Disc I L}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

/-- The actual Lebesgue measure on the open native disc, in ambient coordinates. -/
abbrev nativeDiscLpMeasure : Measure ℂ := (volume : Measure ℂ).restrict openDisc

/-- Relative surjectivity of the combined state and parameter linearization.
The target variations may be required to vanish on the entire closed frozen set.
Interior regularity and unique continuation for the adjoint are conclusions,
not assumptions on the annihilator. -/
theorem Disc.Simple.surjective_coprod_of_native_test_and_variation (hu : u.Simple)
    (hJσ : σ.Invariant J) (hJ : σ.Tames J) {K : Set M} (hK : IsClosed K)
    (hEscape : ∃ z ∈ closedDisc, u z ∉ K)
    (frame : (z : ℂ) → TangentSpace I (u z) ≃L[ℝ] V)
    (hframe : ∀ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η openDisc →
      Continuous (fun z : openDisc ↦
        (⟨u z, (η z).comp (frame z).toContinuousLinearMap⟩ : CotangentBundle I M)))
    (A : X →L[ℝ] Lp V p nativeDiscLpMeasure) (B : P →L[ℝ] Lp V p nativeDiscLpMeasure) (hA : A.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V}
    (hJcr : ContDiffOn ℝ 3 Jcr openDisc) (hScr : ContDiffOn ℝ 2 Scr openDisc)
    (hJcr2 : ∀ z ∈ openDisc, Jcr z * Jcr z = -1)
    (hp : 1 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hqt : q ≠ (∞ : ℝ≥0∞))
    (htest : ∀ φ : 𝓓(openDiscDomain, V), ∃ x : X,
      A x =ᵐ[nativeDiscLpMeasure] fun z ↦ fderiv ℝ (φ : ℂ → V) z 1 +
        Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z))
    (hvariation : ∀ Y : Cₛ^∞⟮I; E →L[ℝ] E,
        fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯,
      IsCompact Y.tsupport → Y.tsupport ⊆ Kᶜ →
      (∀ x, (Y x : Module.End ℝ (TangentSpace I x)) ∈
        (hJ.isNondegenerate.symplecticFormAt x).compatibleTangentSpace
          (J.almostComplexStructureAt x)) →
      ∃ y ∈ closure (range B), y =ᵐ[nativeDiscLpMeasure] fun z ↦
        frame z (Y (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I))) :
    Surjective (A.coprod B) := by
  apply minimalDisc_coprod_surjective_of_annihilator hA
  intro ℓ hℓA hℓB
  have hzeroB : closure (range B) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨b, rfl⟩; exact hℓB b) (isClosed_eq ℓ.continuous continuous_const)
  obtain ⟨η, hη, hηq, hrep⟩ := exists_continuousOn_Lp_cokernel
    (Ω := openDiscDomain) (J := Jcr) (S := Scr) A
    (hJcr.of_le (show (2 : WithTop ℕ∞) ≤ 3 by norm_num))
    (hScr.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)) hJcr2 hp hpt hq hqt htest ℓ hℓA
  let ξ (z : openDisc) : TangentSpace I (u z) →L[ℝ] ℝ :=
    (η z).comp (frame z).toContinuousLinearMap
  have hξ : ∀ z : openDisc, u z ∉ K → ξ z = 0 := by
    apply hu.eq_zero_outside_frozen_of_annihilates hJσ hJ hK (hframe η hη)
    intro Y hYc hYK hYJ
    obtain ⟨y, hyB, hy⟩ := hvariation Y hYc hYK hYJ
    calc
      (∫ z : openDisc, ξ z (Y (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)) ∂openDiscVolume)
          = ∫ z in openDisc, η z (frame z (Y (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I))) :=
        by
          simpa only [ξ, openDiscVolume, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe] using
            (integral_subtype_comap (μ := (volume : Measure ℂ))
              (s := openDisc) isOpen_ball.measurableSet
              (fun z ↦ η z (frame z (Y (u z) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I)))))
      _ = ∫ z in openDisc, η z (y z) :=
        integral_congr_ae (hy.mono fun z hz ↦ congrArg (η z) hz.symm)
      _ = ℓ y := (hrep y).symm
      _ = 0 := hzeroB hyB
  let U : Set ℂ := openDisc ∩ (u : ℂ → M) ⁻¹' Kᶜ
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzD : z ∈ openDisc := hz.1
    have hn : openDisc ∈ 𝓝 z := isOpen_ball.mem_nhds hzD
    have hc : ContinuousAt (u : ℂ → M) z :=
      (u.smooth.continuousOn.mono ball_subset_closedBall z hzD).continuousAt hn
    exact inter_mem hn (hc.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hz.2))
  have hUne : U.Nonempty := by
    obtain ⟨z, hz⟩ := u.exists_interior_outside_of_closed hK hEscape
    exact ⟨z, z.property, hz⟩
  have hηU : EqOn η 0 U := by
    intro z hz
    let w : openDisc := ⟨z, hz.1⟩
    ext v
    obtain ⟨e, he⟩ := (frame z).surjective v
    calc
      η z v = ξ w e := by simp only [ξ, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, w, he]
      _ = 0 := DFunLike.congr_fun (hξ w hz.2) e
      _ = (0 : ℂ → V →L[ℝ] ℝ) z v := rfl
  have hweak := integral_apply_CR_eq_zero_of_Lp_cokernel (Ω := openDiscDomain) A htest ℓ hℓA hrep
  have hconn : IsPreconnected openDisc := (convex_ball (0 : ℂ) 1).isPreconnected
  have hzero := ae_zero_of_covector_annihilator_on_open hconn hJcr hScr hJcr2
    hq hqt hηq.memLpLoc hweak hU hUne inter_subset_left
      (ae_restrict_of_forall_mem hU.measurableSet hηU)
  ext y
  change ℓ y = 0
  trans ∫ z in openDisc, η z (y z)
  · exact hrep y
  have hpairzero : (fun z ↦ η z (y z)) =ᵐ[nativeDiscLpMeasure] 0 :=
    hzero.mono fun z hz ↦ by simp [hz]
  rw [integral_congr_ae hpairzero]
  simp

end JainFirst.Floer
