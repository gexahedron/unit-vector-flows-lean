module

public import JainFirst.Native.BlockF2AdjointBoundary
public import JainFirst.Native.BlockF2HolomorphicBound
import all JainFirst.Native.BlockF2AdjointBoundary
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Smooth representatives from the Lagrangian scalar coordinates

A compatible Lagrangian plane and its complex image give orthogonal real
coordinates. The scalar Schwarz representatives reconstruct a smooth solution
of the classical adjoint equation near the corresponding strip edge.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped BigOperators ComplexConjugate ContDiff ENNReal RealInnerProductSpace

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private abbrev Point := ℝ × ℝ
private abbrev nativeStripMeasure : Measure Point := volume.restrict Floer.openStrip
private abbrev complexStripMeasure : Measure ℂ :=
  volume.restrict {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}
private abbrev lowerClosedPart : Set ℂ :=
  (stripLowerBoundaryOpen : Set ℂ) ∩ {z | 0 ≤ z.im}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {form : SymplecticForm V} {J : AlmostComplexStructure V} {L : Submodule ℝ V}

private theorem sum_reconstruct_lagrangianCoordinates
    (hg : ∀ x y, form x (J y) = ⟪x, y⟫) (hL : form.IsLagrangian L) (w : V) :
    ∑ i : Fin (Module.finrank ℝ L),
      complexTestLine J ((stdOrthonormalBasis ℝ L i : L) : V)
        (conj (adjointCoordinateL J ((stdOrthonormalBasis ℝ L i : L) : V) w)) = w := by
  let b := stdOrthonormalBasis ℝ L
  let v (i : Fin (Module.finrank ℝ L)) : V := b i
  have hTames : form.Tames J := fun x hx ↦ by rw [hg]; exact real_inner_self_pos.mpr hx
  have hOrth (a b : L) : ⟪(a : V), J (b : V)⟫ = 0 := by
    rw [real_inner_comm, SymplecticForm.inner_apply_left_eq_of_apply_apply_eq_inner hg]
    have hIso : L ≤ form.orthogonal L := SymplecticForm.isIsotropic_iff_le.mp hL.isIsotropic
    exact (form.mem_orthogonal_iff'.mp (hIso b.property)) a a.property
  have hJ : ∀ x y, ⟪J x, J y⟫ = ⟪x, y⟫ :=
    ({ J.toLinearMap with norm_map' :=
      form.norm_apply_eq_norm_of_apply_apply_self_eq_inner (fun x ↦ hg x x) } : V →ₗᵢ[ℝ] V).inner_map_map
  obtain ⟨⟨a, y⟩, hAdd, -⟩ := hL.existsUnique_add_of_tames hTames w
  obtain ⟨a', ha', hYa⟩ := y.property
  let a₂ : L := ⟨a', ha'⟩
  have hw : (a : V) + J (a₂ : V) = w := by
    change (a : V) + (y : V) = w at hAdd
    rw [show J (a₂ : V) = (y : V) from hYa]
    exact hAdd
  have h₁ (i : Fin (Module.finrank ℝ L)) : ⟪v i, w⟫ = ⟪b i, a⟫ := by
    rw [← hw, inner_add_right, hOrth (b i) a₂, add_zero]
    rfl
  have h₂ (i : Fin (Module.finrank ℝ L)) : ⟪J (v i), w⟫ = ⟪b i, a₂⟫ := by
    rw [← hw, inner_add_right, real_inner_comm (a : V) (J (v i)), hOrth a (b i), zero_add, hJ]
    rfl
  have hsum (a₀ : L) : (∑ i, ⟪b i, a₀⟫ • v i) = (a₀ : V) := by
    have h := congrArg (L.subtype : L → V) (b.sum_repr' a₀)
    simpa only [map_sum, map_smul, Submodule.subtype_apply, v] using h
  change (∑ i, complexTestLine J (v i) (conj (adjointCoordinateL J (v i) w))) = w
  simp only [complexTestLine_apply, Complex.conj_re, Complex.conj_im, adjointCoordinate_re,
    adjointCoordinate_im, neg_neg, h₁, h₂, Finset.sum_add_distrib, ← J.apply_smul, hsum]
  change (a : V) + ∑ i, J.toLinearMap (⟪b i, a₂⟫ • v i) = w
  rw [← map_sum, hsum]
  exact hw

omit [FiniteDimensional ℝ V] in
private theorem complexAdjointLine_derivatives {u : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℂ u z)
    (v : V) :
    let f : ℂ → V := fun w ↦ complexTestLine J v (conj (u w))
    DifferentiableAt ℝ f z ∧ fderiv ℝ f z 1 = J (fderiv ℝ f z I) := by
  let A := complexTestLine J v
  let κ := conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  let B := (fderiv ℂ u z).restrictScalars ℝ
  have h₁ : HasFDerivAt u B z := hu.hasFDerivAt.restrictScalars ℝ
  have h₂ : HasFDerivAt (fun w ↦ A (conj (u w))) (A.comp (κ.comp B)) z :=
    A.hasFDerivAt.comp z (κ.hasFDerivAt.comp z h₁)
  refine ⟨h₂.differentiableAt, ?_⟩
  rw [h₂.fderiv]
  change complexTestLine J v (conj (fderiv ℂ u z 1)) =
    J (complexTestLine J v (conj (fderiv ℂ u z I)))
  have hI : fderiv ℂ u z I = I * fderiv ℂ u z 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ u z).map_smul I (1 : ℂ)
  rw [hI, map_mul, conj_I, ← complexTestLine_mul_I]
  congr 1
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]

private theorem closedBall_subset_lowerBoundary {z : ℂ} (h₀ : 0 ≤ z.im) (h₁ : z.im ≤ 1 / 2) :
    closedBall z (1 / 4) ⊆ stripLowerBoundaryOpen := by
  intro w hw
  have hΔ : |w.im - z.im| ≤ 1 / 4 := by
    simpa only [Complex.sub_im] using (Complex.abs_im_le_norm (w - z)).trans
      (by simpa only [← dist_eq_norm] using mem_closedBall.mp hw)
  change -1 < w.im ∧ w.im < 1
  have h := abs_le.mp hΔ
  constructor <;> linarith [h.1, h.2]

/-- Reconstruct a smooth adjoint field near one edge from its actual scalar
Schwarz representatives, including the uniform bound on its half-strip collar. -/
theorem exists_adjointRepresentative_of_scalarSchwarz
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hg : ∀ x y, form x (J y) = ⟪x, y⟫) (hL : form.IsLagrangian L)
    (η : (ℝ × ℝ) → V) (hη : MemLp η q (volume.restrict Floer.openStrip))
    (hs : ∀ v ∈ L, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h stripLowerBoundaryOpen ∧
      (∀ z ∈ stripLowerBoundaryOpen, h (conj z) = conj (h z)) ∧
      (∀ r : ℝ, (r : ℂ) ∈ stripLowerBoundaryOpen → star (h r) = h r) ∧
      stripAdjointCoordinate J v η =ᵐ[volume.restrict
        ((stripLowerBoundaryOpen : Set ℂ) ∩ {z | 0 ≤ z.im})] h) :
    ∃ (w : ℂ → V) (K : ℝ), ContDiffOn ℝ (⊤ : ℕ∞) w stripLowerBoundaryOpen ∧
      (∀ r : ℝ, w r ∈ L) ∧
      (∀ z ∈ stripLowerBoundaryOpen, fderiv ℝ w z 1 = J (fderiv ℝ w z I)) ∧
      (∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 / 2 → ‖w z‖ ≤ K) ∧
      w =ᵐ[volume.restrict ((stripLowerBoundaryOpen : Set ℂ) ∩ {z | 0 ≤ z.im})]
        (fun z ↦ η (Complex.equivRealProdCLM z)) := by
  let ι := Fin (Module.finrank ℝ L)
  let b (i : ι) : V := (stdOrthonormalBasis ℝ L i : L)
  have hb (i : ι) : b i ∈ L := (stdOrthonormalBasis ℝ L i).property
  have hExists (i : ι) := hs (b i) (hb i)
  choose h hHol hSym hReal hAE using hExists
  let f (i : ι) (z : ℂ) : V := complexTestLine J (b i) (conj (h i z))
  let w (z : ℂ) : V := ∑ i, f i z
  have hf (i : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (f i) stripLowerBoundaryOpen := by
    have hh : ContDiffOn ℝ (⊤ : ℕ∞) (h i) stripLowerBoundaryOpen :=
      ((hHol i).analyticOnNhd stripLowerBoundaryOpen.isOpen).contDiffOn_of_completeSpace.restrict_scalars ℝ
    exact ((complexTestLine J (b i)).contDiff.comp
      conjLIE.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).comp_contDiffOn hh
  have hdiff (z : ℂ) (hz : z ∈ stripLowerBoundaryOpen) (i : ι) :
      DifferentiableAt ℝ (f i) z ∧ fderiv ℝ (f i) z 1 = J (fderiv ℝ (f i) z I) := by
    exact complexAdjointLine_derivatives
      ((hHol i z hz).differentiableAt (stripLowerBoundaryOpen.isOpen.mem_nhds hz)) (b i)
  have hUp : lowerClosedPart ⊆ {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1} :=
    fun _ hz ↦ ⟨hz.2, hz.1.2.le⟩
  have hMem (i : ι) : MemLp (h i) q (volume.restrict (stripLowerBoundaryOpen : Set ℂ)) := by
    have him : MemLp (stripAdjointCoordinate J (b i) η) q complexStripMeasure :=
      (adjointCoordinateL J (b i)).comp_memLp'
        (hη.comp_measurePreserving measurePreserving_complexStrip_native)
    have hSub := him.mono_measure (Measure.restrict_mono_set volume hUp)
    exact memLp_of_memLp_upper_of_conjSymmetry stripLowerBoundaryOpen_conj (hSym i)
      (MemLp.ae_eq (hAE i) hSub)
  have hBounds (i : ι) : ∃ C ≥ (0 : ℝ), ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 / 2 → ‖h i z‖ ≤ C := by
    obtain ⟨C, hC, hineq⟩ := exists_norm_bound_at_ball_centers_of_holomorphic_memLp
      hq hq_top (hHol i) (hMem i) (r := 1 / 4) (by norm_num)
    exact ⟨C, hC, fun z hz₀ hz₁ ↦ hineq z (closedBall_subset_lowerBoundary hz₀ hz₁)⟩
  choose M hM hMbound using hBounds
  refine ⟨w, ∑ i, ‖complexTestLine J (b i)‖ * M i, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffOn.sum fun i _ ↦ hf i
  · intro r
    apply L.sum_mem
    intro i _
    have hr : (r : ℂ) ∈ stripLowerBoundaryOpen := by
      change -1 < (r : ℂ).im ∧ (r : ℂ).im < 1
      simp
    have hi := congrArg Complex.im (hReal i r hr)
    have hi₀ : (h i r).im = 0 := by
      simp at hi
      linarith
    simp only [f, complexTestLine_apply, Complex.conj_re, Complex.conj_im, hi₀, neg_zero,
      zero_smul, add_zero]
    exact L.smul_mem _ (hb i)
  · intro z hz
    have hd : fderiv ℝ w z = ∑ i, fderiv ℝ (f i) z := fderiv_fun_sum fun i _ ↦ (hdiff z hz i).1
    rw [hd, sum_apply, sum_apply]
    change (∑ i, fderiv ℝ (f i) z 1) = J.toLinearMap (∑ i, fderiv ℝ (f i) z I)
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hdiff z hz i).2
  · intro z hz₀ hz₁
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine ((complexTestLine J (b i)).le_opNorm (conj (h i z))).trans ?_
    rw [Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (hMbound i z hz₀ hz₁) (norm_nonneg (complexTestLine J (b i)))
  · filter_upwards [Filter.eventually_all.2 hAE] with z hz
    change (∑ i, complexTestLine J (b i) (conj (h i z))) = _
    simp only [← hz, stripAdjointCoordinate]
    exact sum_reconstruct_lagrangianCoordinates hg hL (η (Complex.equivRealProdCLM z))

end JainFirst.Native.Slice.Block
