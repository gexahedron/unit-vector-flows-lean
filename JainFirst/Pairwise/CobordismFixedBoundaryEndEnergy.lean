module

public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Floer.V4.PairExistence.ChordTailEnergy
public import JainFirst.Floer.V4.PairExistence.ChordTailReflection
public import JainFirst.StripEndscDarboux
import all JainFirst.Floer.StripDomain
import all JainFirst.StripEnergyClass
import all JainFirst.StripEndsc
import all JainFirst.StripEndEnergy

/-!
# Quantitative energy at the actual fixed-boundary strip ends

The transverse intersection of the actual boundary embeddings produces
an adapted Darboux chart. The time-dependent equation, with its original
fixed boundary values, gives exponential area tails in this chart on both
ends and controls the complete first coordinate derivative in energy.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti Topology
open scoped ContDiff Manifold RealInnerProductSpace

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1

/-- The original real direction at an input or output end. -/
def cobordismFixedBoundary_endRay (out : Bool) (a : ℝ) : Set ℝ :=
  if out then Iic a else Ici a

private theorem isClosed_fixedBoundary_endRay (out : Bool) (a : ℝ) :
    IsClosed (cobordismFixedBoundary_endRay out a) := by
  cases out <;> simp [cobordismFixedBoundary_endRay, isClosed_Iic, isClosed_Ici]

private theorem uniqueDiffOn_fixedBoundary_endRay (out : Bool) (a : ℝ) :
    UniqueDiffOn ℝ (cobordismFixedBoundary_endRay out a) := by
  cases out <;> simp [cobordismFixedBoundary_endRay, uniqueDiffOn_Iic, uniqueDiffOn_Ici]

section DerivativeBound

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem fixedBoundary_norm_fderiv_le (D : Point →L[ℝ] V) :
    ‖D‖ ≤ ‖D ds‖ + ‖D dt‖ := by
  refine D.opNorm_le_bound (by positivity) fun z ↦ ?_
  have he : z = z.1 • ds + z.2 • dt := by ext <;> simp
  have h₀ : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h₁ : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  calc
    ‖D z‖ = ‖z.1 • D ds + z.2 • D dt‖ := by rw [← map_smul, ← map_smul, ← map_add, ← he]
    _ ≤ ‖z.1‖ * ‖D ds‖ + ‖z.2‖ * ‖D dt‖ := by simpa only [norm_smul] using norm_add_le (z.1 • D ds) (z.2 • D dt)
    _ ≤ ‖z‖ * ‖D ds‖ + ‖z‖ * ‖D dt‖ := add_le_add
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _)) (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    _ = _ := by ring

end DerivativeBound

variable {E H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
  {input output : HamiltonianChord A (range j₀) (range j₁)}

/-- Exponential decay of the actual area on either transverse zero-H end.
The map, chart, energy, end trace planes and their quantitative coercivity
are the literal native ones. The varying family need not be autonomous,
and the two fixed-time structures need not agree. -/
theorem exists_cobordismFixedBoundary_nativeEndEnergy
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (u : Strip A input output) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁}
    (h₀ : j₀ p = (if out then output else input).val chordStart)
    (h₁ : j₁ q = (if out then output else input).val chordStart)
    (htrans : IsCompl (LinearMap.range (mfderiv I₀ I j₀ p).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ q).toLinearMap)) :
    let n := finrank ℝ B₀
    let v := stripMap u.map
    let e := stripSymplecticAreaDensity form v
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
        (P₁ : Submodule ℝ (BoundaryCoordinates n)) (K : Set (BoundaryCoordinates n)) (a α C : ℝ),
      j₀ p ∈ ψ.source ∧ ψ (j₀ p) = 0 ∧ IsCompact K ∧ K ⊆ ψ.target ∧
      ψ.toOpenPartialHomeomorph.IsImage (range j₀) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage (range j₁) P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      0 < α ∧ 0 < C ∧
      let Q := cobordismFixedBoundary_endRay out a ×ˢ Width
      MapsTo v Q ψ.source ∧ MapsTo (ψ ∘ v) Q K ∧
      (∀ z ∈ Q, C * ‖fderivWithin ℝ (ψ ∘ v) Q z‖ ^ 2 ≤ e z) ∧
      (∀ s ∈ cobordismFixedBoundary_endRay out a,
        (∫ z in cobordismFixedBoundary_endRay out s ×ˢ Width, e z) ≤
          (∫ z in Q, e z) * Real.exp (-(α * |s - a|))) := by
  let n := finrank ℝ B₀
  let V := BoundaryCoordinates n
  let σ := stripEndSymplecticForm n
  let v := stripMap u.map
  let e := stripSymplecticAreaDensity form v
  let g := if out then output else input
  obtain ⟨ψ, P₁, hx, hcenter, hdisj, hP₀, hP₁, hside₀, hside₁, hψ, _⟩ :=
    exists_stripEndDarbouxChart hω hJ₀ hL₀ hL₁ (h₀.trans h₁.symm) htrans
  have hzero : (0 : V) ∈ ψ.target := hcenter ▸ ψ.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzero)
  let U := ψ.source ∩ ψ ⁻¹' ball (0 : V) (r / 2)
  let K := closedBall (0 : V) (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKψ : K ⊆ ψ.target := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hU : IsOpen U := ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hxU : j₀ p ∈ U := ⟨hx, hcenter ▸ mem_ball_self (half_pos hr)⟩
  have hEnd (t : ℝ) (_ : t ∈ Width) : g.val (chordParameter t) ∈ U := by
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero g, ← h₀]
    exact hxU
  obtain ⟨R, _, hNear⟩ := u.exists_end_mapsTo_of_isOpen out isCompact_Icc hU hEnd
  let a := if out then -R else R
  let X := cobordismFixedBoundary_endRay out a
  let Q := X ×ˢ Width
  have ha (s : ℝ) (hs : s ∈ X) : if out then s ≤ -R else R ≤ s := by
    cases out <;> exact hs
  have hMap (z : Point) (hz : z ∈ Q) : v z ∈ U := hNear z.1 z.2 hz.2 (ha z.1 hz.1)
  have hmap : MapsTo v Q ψ.source := fun z hz ↦ (hMap z hz).1
  have hcoord : MapsTo (ψ ∘ v) Q K := fun z hz ↦ ball_subset_closedBall (hMap z hz).2
  let J := cobordismFixedBoundary_endComplex A ψ
  let D := fderivWithin ℝ (ψ ∘ v) Q
  have hX' : UniqueDiffOn ℝ X := uniqueDiffOn_fixedBoundary_endRay out a
  have hQ : UniqueDiffOn ℝ Q := hX'.prod uniqueDiffOn_Icc_zero_one
  obtain ⟨hf, hCR⟩ := cobordismFixedBoundary_endCoordinateEquation u hZero ψ
    (isClosed_fixedBoundary_endRay out a) hX' hmap
  have hf₂ : ContDiffOn ℝ 2 (ψ ∘ v) Q := hf.of_le (by simp)
  have ha₀ (s : ℝ) (hs : s ∈ X) : (ψ ∘ v) (s, 0) ∈ boundaryPlane n := by
    apply (hside₀ (hmap (show (s, (0 : ℝ)) ∈ Q from ⟨hs, by simp⟩))).2
    simpa [v, stripMap, chordParameter, chordStart] using u.atLower (stripParameter s)
  have ha₁ (s : ℝ) (hs : s ∈ X) : (ψ ∘ v) (s, 1) ∈ P₁ := by
    apply (hside₁ (hmap (show (s, (1 : ℝ)) ∈ Q from ⟨hs, by simp⟩))).2
    simpa [v, stripMap, chordParameter, chordFinish] using u.atUpper (stripParameter s)
  have hsub : Q ⊆ closedStrip := fun _ hz ↦ hz.2
  have he : IntegrableOn e Q := (integrableOn_cobordismFixedBoundary_area_of_zeroHamiltonian u hZero).mono_set hsub
  have hArea (z : Point) (hz : z ∈ Q) : e z = σ (D z ds) (D z dt) := by
    have hd := cobordismFixedBoundary_endCoordinateDerivative u ψ hQ hsub hmap hz
    let D' := mfderivWithin Iₚ I v closedStrip z
    have hₛ : D z ds = mfderiv I 𝓘(ℝ, V) ψ (v z) (D' ds) := hd ds
    have hₜ : D z dt = mfderiv I 𝓘(ℝ, V) ψ (v z) (D' dt) := hd dt
    let DE := mfderivWithin Iₚ I v ((univ : Set ℝ) ×ˢ Width) z
    have heq : DE = D' := congrArg (fun S : Set Point ↦ mfderivWithin Iₚ I v S z)
      (Set.ext (fun w ↦ by simp [closedStrip]))
    have hd' : e z = form.eval₂ (v z) (D' ds) (D' dt) := by
      calc
        e z = form.eval₂ (v z) (DE ds) (DE dt) := (form.eval₂_apply (v z) (DE ds) (DE dt)).symm
        _ = _ := by rw [heq]
    calc
      e z = form.eval₂ (v z) (D' ds) (D' dt) := hd'
      _ = σ (mfderiv I 𝓘(ℝ, V) ψ (v z) (D' ds)) (mfderiv I 𝓘(ℝ, V) ψ (v z) (D' dt)) :=
        hψ _ (hmap hz) _ _
      _ = σ (D z ds) (D z dt) := congrArg₂ (fun x y : V ↦ σ x y) hₛ.symm hₜ.symm
  have hJ : ContinuousOn J (Width ×ˢ K) := (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.mono
    (prod_mono (subset_univ _) hKψ)
  obtain ⟨c, hc, hco⟩ := exists_uniform_tameFamily_coercive σ (isCompact_Icc.prod hK) hJ
    (fun p hp w hw ↦ cobordismFixedBoundary_endComplex_tame (A := A) ψ σ hψ p.1 (hKψ hp.2) w hw)
  have heq (z : Point) (hz : z ∈ Q) : D z ds = -J (z.2, (ψ ∘ v) z) (D z dt) := hCR z hz
  have hcoQ (z : Point) (hz : z ∈ Q) : c * ‖D z dt‖ ^ 2 ≤ e z := by
    let b := D z dt
    let w := J (z.2, (ψ ∘ v) z) b
    have h := hco (z.2, (ψ ∘ v) z) ⟨hz.2, hcoord hz⟩ b
    change c * ‖b‖ ^ 2 ≤ σ b w at h
    refine h.trans_eq ?_
    rw [hArea z hz, heq z hz]
    change σ b w = σ (-w) b
    exact (σ.neg_eq _ _).symm.trans (DFunLike.congr_fun (map_neg σ.toBilinForm w) b).symm
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hJ.norm).bddAbove
  let M := max M₀ 0
  let C := c / (M + 1) ^ 2
  have hM : 0 ≤ M := le_max_right _ _
  have hC : 0 < C := div_pos hc (pow_pos (by linarith) _)
  have hD (z : Point) (hz : z ∈ Q) : C * ‖D z‖ ^ 2 ≤ e z := by
    have hJb : ‖J (z.2, (ψ ∘ v) z)‖ ≤ M :=
      (hM₀ (mem_image_of_mem _ (show (z.2, (ψ ∘ v) z) ∈ Width ×ˢ K from ⟨hz.2, hcoord hz⟩))).trans
        (le_max_left _ _)
    have hb : ‖D z ds‖ ≤ M * ‖D z dt‖ := by
      rw [heq z hz, norm_neg]
      exact ((J (z.2, (ψ ∘ v) z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hJb (norm_nonneg _))
    have hop : ‖D z‖ ≤ (M + 1) * ‖D z dt‖ := by
      calc
        _ ≤ ‖D z ds‖ + ‖D z dt‖ := fixedBoundary_norm_fderiv_le _
        _ ≤ M * ‖D z dt‖ + ‖D z dt‖ := add_le_add hb le_rfl
        _ = _ := by ring
    have hpow : ‖D z‖ ^ 2 ≤ ((M + 1) * ‖D z dt‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    calc
      C * ‖D z‖ ^ 2 ≤ C * ((M + 1) * ‖D z dt‖) ^ 2 := mul_le_mul_of_nonneg_left hpow hC.le
      _ = c * ‖D z dt‖ ^ 2 := by dsimp only [C]; field_simp [show M + 1 ≠ 0 by linarith]
      _ ≤ e z := hcoQ z hz
  have hExp : ∃ α > 0, ∀ s ∈ X,
      (∫ z in cobordismFixedBoundary_endRay out s ×ˢ Width, e z) ≤
        (∫ z in Q, e z) * Real.exp (-(α * |s - a|)) := by
    cases out
    · obtain ⟨γ, hgap⟩ := exists_isStripSpectralGap (J₀ := boundaryStandardComplex n)
        norm_boundaryStandardComplex hdisj
      have hb := stripEnd_areaTail_le_exp_of_coercive hc norm_boundaryStandardComplex
        (fun v w ↦ stripEndSymplecticForm_eq_neg_inner v w) hgap hP₀ hP₁ hf₂ ha₀ ha₁ he hArea hcoQ
      refine ⟨2 * (c * γ), mul_pos (by norm_num) (mul_pos hc hgap.1), fun s hs ↦ ?_⟩
      have has : a ≤ s := hs
      simpa only [Q, X, cobordismFixedBoundary_endRay, Bool.false_eq_true, ite_false,
        abs_of_nonneg (sub_nonneg.mpr has), neg_mul] using hb s has
    · obtain ⟨γ, hgap⟩ := exists_isStripSpectralGap (J₀ := boundaryStandardComplex n)
        norm_boundaryStandardComplex hdisj.symm
      have hb := stripEnd_negativeAreaTail_le_exp_of_coercive hc norm_boundaryStandardComplex
        (fun v w ↦ stripEndSymplecticForm_eq_neg_inner v w) hgap hP₀ hP₁ hf₂ ha₀ ha₁ he hArea hcoQ
      refine ⟨2 * (c * γ), mul_pos (by norm_num) (mul_pos hc hgap.1), fun s hs ↦ ?_⟩
      have hsa : s ≤ a := hs
      simpa only [Q, X, cobordismFixedBoundary_endRay, ite_true, abs_sub_comm s a,
        abs_of_nonneg (sub_nonneg.mpr hsa), neg_mul] using hb s hsa
  obtain ⟨α, hα, hExp⟩ := hExp
  exact ⟨ψ, P₁, K, a, α, C, hx, hcenter, hK, hKψ, hside₀, hside₁, hdisj, hα, hC,
    hmap, hcoord, hD, hExp⟩

end JainFirst.Pairwise
