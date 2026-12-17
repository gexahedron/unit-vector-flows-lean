module

public import JainFirst.Unconditional.ContinuationWeight.ZeroHEndRates
public import JainFirst.Pairwise.CobordismFixedBoundaryLocalMeanValue
public import JainFirst.Pairwise.CobordismFixedBoundaryEnergyToFirstJet
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
public import JainFirst.Pairwise.CobordismFixedBoundaryRateChartTransfer
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientEndJets
public import JainFirst.Floer.V4.PairExistence.ChordStripWindowDomains
public import JainFirst.StripEndConvergence
public import Mathlib.Geometry.Manifold.BumpFunction
import all JainFirst.Pairwise.CobordismFixedBoundaryStripMeanValue
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeWindowJets
import all JainFirst.Pairwise.CobordismFixedBoundaryEndEnergy
import all JainFirst.Floer.V4.PairExistence.ChordEndWindowRates
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.StripDomain
import all JainFirst.StripBubble2Native
import all JainFirst.StripEnergyClass
import all JainFirst.StripEndsc
import all JainFirst.StripEndEnergy
import all JainFirst.BoundaryBootstrapRemoval
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# General zero-Hamiltonian half-strip tail all-order end-jet engine

Proves all-order exponential end jets at the pre-chosen rate `W.rate` from a
`ZeroHEndRateWitness` for ANY smooth map `v : ℝ × ℝ → M` (on any compact or noncompact
symplectic manifold `M`) that satisfies the zero-Hamiltonian CR equation, Lagrangian boundary
conditions and finite symplectic area ONLY on a half-strip tail ray `s ≥ s₀` (`out = false`) or
`s ≤ s₀` (`out = true`).

Also proves `exists_globalClosedStrip_jetBound_of_twoEndJets`: exponential (or bounded) end jets
at both ends plus smoothness on the compact middle strip `[-R, R] × [0, 1]` give a global uniform
`k`-th jet bound (and in particular the geometric first-jet bound `hB` required by finite-feature
continuation sections) on all of `closedStrip`.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace WithLp
open scoped ContDiff Manifold Pointwise Topology

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationWeight JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Iₚ" => 𝓘(ℝ, Point)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) Width
local notation "F" out => ite (out = true) (atBot : Filter ℝ) atTop

section Helpers

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_fderiv_le_axes (D : Point →L[ℝ] V) :
    ‖D‖ ≤ ‖D ds‖ + ‖D dt‖ := by
  refine D.opNorm_le_bound (by positivity) fun z ↦ ?_
  have he : z = z.1 • ds + z.2 • dt := by ext <;> simp
  have h₀ : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have h₁ : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  calc
    ‖D z‖ = ‖z.1 • D ds + z.2 • D dt‖ := by rw [← map_smul, ← map_smul, ← map_add, ← he]
    _ ≤ ‖z.1‖ * ‖D ds‖ + ‖z.2‖ * ‖D dt‖ := by
      simpa only [norm_smul] using norm_add_le (z.1 • D ds) (z.2 • D dt)
    _ ≤ ‖z‖ * ‖D ds‖ + ‖z‖ * ‖D dt‖ := add_le_add
      (mul_le_mul_of_nonneg_right h₀ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    _ = (‖D ds‖ + ‖D dt‖) * ‖z‖ := by ring

private theorem isClosed_endRay (out : Bool) (a : ℝ) :
    IsClosed (cobordismFixedBoundary_endRay out a) := by
  cases out <;> simp [cobordismFixedBoundary_endRay, isClosed_Iic, isClosed_Ici]

private theorem uniqueDiffOn_endRay (out : Bool) (a : ℝ) :
    UniqueDiffOn ℝ (cobordismFixedBoundary_endRay out a) := by
  cases out <;> simp [cobordismFixedBoundary_endRay, uniqueDiffOn_Iic, uniqueDiffOn_Ici]

private theorem closedStrip_eq_S : closedStrip = S :=
  Set.ext fun _z ↦ ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩

private theorem eventually_mem_endRay (out : Bool) (a : ℝ) :
    ∀ᶠ s : ℝ in F out, s ∈ cobordismFixedBoundary_endRay out a := by
  cases out
  · exact eventually_ge_atTop a
  · exact eventually_le_atBot a

private theorem endRay_subset_endRay (out : Bool) {a b : ℝ}
    (hb : b ∈ cobordismFixedBoundary_endRay out a) :
    cobordismFixedBoundary_endRay out b ⊆ cobordismFixedBoundary_endRay out a := by
  cases out
  · exact Ici_subset_Ici.mpr hb
  · exact Iic_subset_Iic.mpr hb

end Helpers

section TailEquationAndEnergy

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
  {form : SmoothTwoForm I M} {A : StripData form}

private theorem zeroHTail_coordDerivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {Q : Set Point} (hQ : UniqueDiffOn ℝ Q) (hsub : Q ⊆ closedStrip)
    (hmap : MapsTo v Q ψ.source) {z : Point} (hz : z ∈ Q) (w : Point) :
    fderivWithin ℝ (ψ ∘ v) Q z w =
      mfderiv I 𝓘(ℝ, V) ψ (v z) (mfderivWithin Iₚ I v closedStrip z w) := by
  have hdψ := ψ.mdifferentiableAt (by simp) (hmap hz)
  have hdv := hv.mdifferentiableOn (by simp) z (hsub hz)
  have hD := (hdψ.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (hdv.hasMFDerivWithinAt.mono hsub)).mfderivWithin (hQ.uniqueMDiffOn z hz)
  rw [mfderivWithin_eq_fderivWithin] at hD
  exact DFunLike.congr_fun hD w

private theorem zeroHTail_coordEquation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    {X : Set ℝ} (hX : IsClosed X) (hX' : UniqueDiffOn ℝ X)
    (hmap : MapsTo v (X ×ˢ Width) ψ.source)
    (hcr : ∀ z ∈ X ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0) :
    let Q := X ×ˢ Width
    let f := ψ ∘ v
    let J := cobordismFixedBoundary_endComplex A ψ
    ContDiffOn ℝ ∞ f Q ∧ ∀ z ∈ Q,
      fderivWithin ℝ f Q z ds = -J (z.2, f z) (fderivWithin ℝ f Q z dt) := by
  let Q := X ×ˢ Width
  let f := ψ ∘ v
  let J := cobordismFixedBoundary_endComplex A ψ
  have hQ : UniqueDiffOn ℝ Q := hX'.prod uniqueDiffOn_Icc_zero_one
  have hsub : Q ⊆ closedStrip := fun _ hz ↦ hz.2
  have hf : ContDiffOn ℝ ∞ f Q :=
    contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp (hv.mono hsub) hmap)
  refine ⟨hf, ?_⟩
  let D := fderivWithin ℝ f Q
  have hCD : ContinuousOn D Q := hf.continuousOn_fderivWithin hQ (by simp)
  have hJ : ContinuousOn (fun z : Point ↦ J (z.2, f z)) Q :=
    (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ).continuousOn.comp
      (continuous_snd.continuousOn.prodMk hf.continuousOn)
      (fun _ hz ↦ ⟨mem_univ _, ψ.map_source (hmap hz)⟩)
  have ha : Q ⊆ closure (X ×ˢ Ioo (0 : ℝ) 1) := by
    rw [closure_prod_eq, hX.closure_eq, closure_Ioo zero_ne_one]
  refine Set.EqOn.of_subset_closure ?_ (hCD.clm_apply continuousOn_const)
    ((hJ.clm_apply (hCD.clm_apply continuousOn_const)).neg)
    (prod_mono le_rfl Ioo_subset_Icc_self) ha
  intro z hz
  have hzQ : z ∈ Q := ⟨hz.1, Ioo_subset_Icc_self hz.2⟩
  have hzO : z ∈ openStrip := hz.2
  have hNear : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hzO)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hd (w : Point) : D z w = mfderiv I 𝓘(ℝ, V) ψ (v z) (mfderiv Iₚ I v z w) := by
    rw [← mfderivWithin_of_mem_nhds hNear]
    exact zeroHTail_coordDerivative hv ψ hQ hsub hmap hzQ w
  have hEq' := eq_neg_of_add_eq_zero_left (hcr z hz)
  change D z ds = -J (z.2, f z) (D z dt)
  rw [hd ds, hd dt, show J (z.2, f z) = cobordismFixedBoundary_endComplex A ψ (z.2, ψ (v z))
    from rfl, cobordismFixedBoundary_endComplex_derivative ψ z.2 (hmap hzQ), hEq', map_neg]

private theorem zeroHTail_area_nonneg {v : Point → M}
    {z : Point} (hz : z ∈ openStrip)
    (hcr : mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
      (mfderiv Iₚ I v z dt) = 0) :
    0 ≤ stripSymplecticAreaDensity form v z := by
  have hNear : S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ ⟨mem_univ _, Ioo_subset_Icc_self hw⟩)
  have hD : mfderivWithin Iₚ I v S z = mfderiv Iₚ I v z := mfderivWithin_of_mem_nhds hNear
  rw [stripSymplecticAreaDensity, hD]
  have hEq := eq_neg_of_add_eq_zero_left hcr
  let b := mfderiv Iₚ I v z dt
  let Jb := A.complexStructure.tangentEndomorphism (z.2, v z) b
  rw [← form.eval₂_apply]
  change 0 ≤ (form.eval₂ (v z) (mfderiv Iₚ I v z ds) b : ℝ)
  rw [hEq]
  have hneg : form.eval₂ (v z) (-Jb) b = form.eval₂ (v z) b Jb := by
    rw [SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_swap, neg_neg]
  rw [hneg]
  by_cases hb : b = 0
  · rw [hb, SmoothBundleForm.eval₂_zero_left]
  · exact (A.tame z.2 (v z) b hb).le

private theorem zeroHTail_intrinsic_equation {v : Point → M}
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0) {z : Point}
    (hcr : mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
      (mfderiv Iₚ I v z dt) = 0) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (A.domainStructure z (v z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun w x ↦ A.hamiltonian (w.2, x)) v z).toLinearMap := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  have hEq : mfderiv Iₚ I v z dt =
      A.complexStructure.tangentEndomorphism (z.2, v z) (mfderiv Iₚ I v z ds) := by
    have h1 := eq_neg_of_add_eq_zero_right hcr
    have h2 := congrArg (A.complexStructure.tangentEndomorphism (z.2, v z)) h1
    rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, map_neg] at h2
    exact neg_injective h2
  have hhz : (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 := funext (hZero z.2)
  simpa only [ContinuousLinearMap.coe_coe,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag,
    SmoothTwoForm.perturbedMFDeriv_apply, hhz,
    Pi.zero_apply, zero_smul, one_smul,
    SmoothTwoForm.hamiltonianVectorField_const, sub_zero, stdComplexLineReal_eq,
    stdComplexLineImag_eq, StripData.domainStructure,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freeze_apply] using hEq

private theorem zeroHTail_density_eq_intrinsic {v : Point → M}
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0) {z : Point} (hz : z ∈ openStrip) :
    form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ A.hamiltonian (w.2, x)) v z =
      stripSymplecticAreaDensity form v z := by
  have hNear : S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ ⟨mem_univ _, Ioo_subset_Icc_self hw⟩)
  have hD : mfderivWithin Iₚ I v S z = mfderiv Iₚ I v z := mfderivWithin_of_mem_nhds hNear
  have hhz : (fun x ↦ A.hamiltonian (z.2, x)) = fun _ ↦ 0 := funext (hZero z.2)
  rw [SmoothTwoForm.floerEnergyDensity_def, stripSymplecticAreaDensity, hD, ← form.eval₂_apply]
  simp only [SmoothTwoForm.perturbedMFDeriv_apply, hhz, Pi.zero_apply, zero_smul, one_smul,
    SmoothTwoForm.hamiltonianVectorField_const, sub_zero, stdComplexLineReal_eq,
    stdComplexLineImag_eq]

/-- Tail-ray local small-energy readback for a raw smooth map `v` satisfying the zero-H equation
and boundary conditions only on `cobordismFixedBoundary_endRay out s₀`. -/
private theorem zeroHTail_meanValue_readback {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    {ι : M → W'} (hι : ContMDiff I 𝓘(ℝ, W') 1 ι)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip)
    {out : Bool} {s₀ : ℝ}
    {L₀ L₁ : Set M}
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ L₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ L₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    (heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width))
    (upper : Bool) (s t r : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (hr : 0 < r) (hr₄ : r ≤ 1 / 4)
    (hBallInRay : ∀ y ∈ ball ((s, if upper then 1 else 0) + (if upper then -1 else (1 : ℝ)) • (0, t)) r ∩
        closedStrip, y.1 ∈ cobordismFixedBoundary_endRay out s₀)
    {O L : Set M} (hL : (if upper then L₁ else L₀) ⊆ L)
    {δ C : ℝ}
    (hSE : ∀ w : Point → M,
      let Q := ball ((0 : ℝ), t) r ∩ upperHalf
      let Kt := cobordismFixedBoundary_halfReadKt A upper
      let J := cobordismFixedBoundary_halfReadJ A upper
      let e := form.floerEnergyDensity (fun _ _ ↦ 0) Kt w
      ContMDiffOn Iₚ I 3 w Q →
      (∀ y ∈ ball ((0 : ℝ), t) r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J y (w y)) (form.perturbedMFDeriv (fun _ _ ↦ 0) Kt w y).toLinearMap) →
      (∀ y ∈ ball ((0 : ℝ), t) r, y.2 = 0 → w y ∈ L) →
      IntegrableOn e Q → MapsTo w Q O →
      0 ≤ r ^ 2 + ∫ y in Q, e y → r ^ 2 + ∫ y in Q, e y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) upperHalf (0, t)‖ ^ 2 ≤ C * (r ^ 2 + ∫ y in Q, e y)) :
    let ε : ℝ := if upper then -1 else 1
    let c : Point := (s, if upper then 1 else 0)
    let z := c + ε • ((0 : ℝ), t)
    let B := ball z r ∩ closedStrip
    let m := r ^ 2 + ∫ y in B, stripSymplecticAreaDensity form v y
    MapsTo v B O → m < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ^ 2 ≤ C * m := by
  let ε : ℝ := if upper then -1 else 1
  let c : Point := (s, if upper then 1 else 0)
  let z' : Point := (0, t)
  let z := c + ε • z'
  let B := ball z r ∩ closedStrip
  let Q := ball z' r ∩ upperHalf
  let T (q : Point) := c + ε • q
  let J := cobordismFixedBoundary_halfReadJ A upper
  let Kt := cobordismFixedBoundary_halfReadKt A upper
  let w := v ∘ T
  let e := stripSymplecticAreaDensity form v
  let e' := form.floerEnergyDensity (fun _ _ ↦ 0) Kt w
  change MapsTo v B O → r ^ 2 + ∫ y in B, e y < δ → _
  intro hcon hE
  have hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1) := by cases upper <;> simp [ε, c]
  have hε1 : |ε| = 1 := by cases upper <;> simp [ε]
  have hε0 : ε ≠ 0 := by cases upper <;> simp [ε]
  have hε2 : ε ^ 2 = 1 := by cases upper <;> norm_num [ε]
  have hεpm : ε = 1 ∨ ε = -1 := hcε.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hpre : T ⁻¹' closedStrip = closedStrip := preimage_affine_closedStrip hcε
  have hS : T ⁻¹' B = Q := by
    change T ⁻¹' (ball (c + ε • z') r ∩ closedStrip) = Q
    rw [preimage_inter, preimage_affine_ball c hε1, hpre, ball_inter_closedStrip ht.2 hr₄]
  have hmap : MapsTo T Q B := fun q hq ↦ (show q ∈ T ⁻¹' B from hS ▸ hq)
  have hmap' : MapsTo T Q closedStrip := fun q hq ↦ (hmap hq).2
  have hJ (q : Point) : J q = A.domainStructure (T q) := by
    cases upper
    · exact domainStructure_congr _ (by simp [T, ε, c])
    · exact domainStructure_congr _ (by simp [T, ε, c, stripTop])
  have hKt : Kt = fun q x ↦ ε * A.hamiltonian ((T q).2, x) := by
    funext q x
    cases upper <;> simp [Kt, cobordismFixedBoundary_halfReadKt, T, ε, c, stripLowerKt, stripUpperKt, stripTop]
  have hlt : ∀ q ∈ ball z' r, q.2 < 1 := by
    intro q hq
    have hd := mem_ball.1 hq
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have h2 := (le_max_right _ _).trans_lt hd
    change |q.2 - t| < r at h2
    linarith [(abs_lt.1 h2).2, ht.2]
  have hTsm : ContMDiff Iₚ Iₚ (⊤ : ℕ∞) T := by
    apply ContDiff.contMDiff
    change ContDiff ℝ _ (fun q : Point ↦ c + ε • q)
    fun_prop
  have hw : ContMDiffOn Iₚ I 3 w Q := (hv.of_le (by simp)).comp (hTsm.of_le (by simp)).contMDiffOn hmap'
  have heq : ∀ q ∈ ball z' r, 0 < q.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J q (w q)) (form.perturbedMFDeriv (fun _ _ ↦ 0) Kt w q).toLinearMap := by
    intro q hq hq2
    rw [hJ q, hKt]
    have hqQ : q ∈ Q := ⟨hq, hq2.le⟩
    have hTqO : T q ∈ openStrip := affine_mem_openStrip hcε hq2 (hlt q hq)
    have hTqRay : (T q).1 ∈ cobordismFixedBoundary_endRay out s₀ := hBallInRay (T q) (hmap hqQ)
    dsimp only [T, w, Function.comp_def]
    simpa only [mul_zero] using
      (form.isComplexLinearMap_perturbedMFDeriv_rescale_iff
        (Ks := fun _ _ ↦ 0) (Kt := fun p x ↦ A.hamiltonian (p.2, x)) hε0).2
        (zeroHTail_intrinsic_equation hZero (hcr (T q) ⟨hTqRay, hTqO⟩))
  have htrace : ∀ q ∈ ball z' r, q.2 = 0 → w q ∈ L := by
    intro q hq hq0
    have hqQ : q ∈ Q := ⟨hq, hq0.ge⟩
    have hTqRay : (T q).1 ∈ cobordismFixedBoundary_endRay out s₀ := hBallInRay (T q) (hmap hqQ)
    apply hL
    cases upper
    · have h2 : (T q).2 = 0 := by simp [T, ε, c, hq0]
      change v (T q) ∈ L₀
      rw [show T q = ((T q).1, 0) from Prod.ext rfl h2]
      exact hlo (T q).1 hTqRay
    · have h2 : (T q).2 = 1 := by simp [T, ε, c, hq0]
      change v (T q) ∈ L₁
      rw [show T q = ((T q).1, 1) from Prod.ext rfl h2]
      exact hup (T q).1 hTqRay
  have hBsub : B ⊆ cobordismFixedBoundary_endRay out s₀ ×ˢ Width := fun y hy ↦
    ⟨hBallInRay y hy, hy.2⟩
  have hintB : IntegrableOn e B := heInt.mono_set hBsub
  have hmp := measurePreserving_affine c hεpm
  have hme := measurableEmbedding_affine c hε0
  have hBmeas : MeasurableSet B :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hQmeas : MeasurableSet Q :=
    measurableSet_ball.inter (isClosed_Ici.preimage continuous_snd).measurableSet
  have hdens_ae : e' =ᵐ[volume.restrict Q] e ∘ T := by
    have hopen : ∀ᵐ y ∂volume.restrict B, y ∈ openStrip :=
      (ae_restrict_iff' hBmeas).2 (by
        filter_upwards [closedStrip_ae_le_openStrip (inter_subset_right : B ⊆ closedStrip)] with y hy hB'
        exact hy hB')
    have hQopen : ∀ᵐ q ∂volume.restrict Q, T q ∈ openStrip := by
      have h1 := (hmp.restrict_preimage_emb hme B).quasiMeasurePreserving.ae hopen
      rwa [hS] at h1
    filter_upwards [hQopen] with q hqO
    change form.floerEnergyDensity (fun _ _ ↦ 0) Kt w q = e (T q)
    rw [hKt]
    have hsc := form.floerEnergyDensity_rescale
      (Ks := fun _ _ ↦ 0) (Kt := fun p x ↦ A.hamiltonian (p.2, x)) (u := v) (c := c) (ε := ε) (w := q)
    simp only [mul_zero, hε2, one_mul] at hsc
    exact hsc.trans (zeroHTail_density_eq_intrinsic hZero hqO)
  have hint_comp : IntegrableOn (e ∘ T) Q := by
    rw [← hS]
    exact (hmp.integrableOn_comp_preimage hme).2 hintB
  have hint : IntegrableOn e' Q := hint_comp.congr hdens_ae.symm
  have hEeq : (∫ q in Q, e' q) = ∫ y in B, e y := by
    rw [integral_congr_ae hdens_ae, ← hS]
    exact hmp.setIntegral_preimage_emb hme _ _
  have hnon : 0 ≤ ∫ y in B, e y := by
    refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hBmeas).2 ?_)
    filter_upwards [closedStrip_ae_le_openStrip (inter_subset_right : B ⊆ closedStrip)] with y hy hB'
    exact zeroHTail_area_nonneg (hy hB') (hcr y ⟨hBallInRay y hB', hy hB'⟩)
  have hg := hSE w hw heq htrace hint (hcon.comp hmap) (by rw [hEeq]; positivity) (by rwa [hEeq])
  have hN : {q : Point | q.2 < 1} ∈ 𝓝 z' :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (show z'.2 < 1 by linarith [ht.2])
  have hsets : upperHalf ∩ {q : Point | q.2 < 1} = T ⁻¹' closedStrip ∩ {q | q.2 < 1} := by
    rw [hpre]
    ext q
    simp only [mem_inter_iff, mem_upperHalf, mem_ofPred_eq, Floer.closedStrip, mem_Icc]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hz'S : z' ∈ closedStrip := ⟨ht.1, by linarith [ht.2]⟩
  have huniq : UniqueDiffWithinAt ℝ (T ⁻¹' closedStrip) z' := by
    rw [hpre]; exact uniqueDiffOn_closedStrip z' hz'S
  have hzS : z ∈ closedStrip := hmap' ⟨mem_ball_self hr, mem_upperHalf.2 ht.1⟩
  have hdiff : DifferentiableWithinAt ℝ (ι ∘ v) closedStrip z :=
    ((contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (hv.of_le (by simp)))).differentiableOn
      one_ne_zero) _ hzS
  have hfd : fderivWithin ℝ (ι ∘ w) upperHalf z' = ε • fderivWithin ℝ (ι ∘ v) closedStrip z := by
    rw [fderivWithin_congr_set_nhds hN hsets]
    exact fderivWithin_comp_affine (g := ι ∘ v) hdiff huniq
  change r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) upperHalf z'‖ ^ 2 ≤ C * (r ^ 2 + ∫ y in Q, e' y) at hg
  rw [hfd, norm_smul, Real.norm_eq_abs, hε1, one_mul, hEeq] at hg
  exact hg

/-- Uniform ambient first jet on the tail ray for a raw smooth map `v`. -/
private theorem exists_zeroHTail_uniformAmbientFirstJet {W' : Type} [NormedAddCommGroup W']
    [NormedSpace ℝ W'] {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hω : form.IsNondegenerate) (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    {ι : M → W'} (hι : ContMDiff I 𝓘(ℝ, W') 1 ι)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip) {s₀ : ℝ}
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (j₀ p)))
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ range j₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ range j₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    (heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width)) :
    ∃ R ≥ (0 : ℝ), ∃ B > (0 : ℝ), ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
      ‖fderivWithin ℝ (ι ∘ v) closedStrip (s, t)‖ ≤ B := by
  obtain ⟨O₀, δ₀, C₀, ρ₀, hO₀, hx₀, hδ₀, hC₀, hρ₀, hρ₀₄, hSE₀⟩ :=
    exists_cobordismFixedBoundary_localHalfMeanValue (A := A) hω hL₀ p hι false
  obtain ⟨O₁, δ₁, C₁, ρ₁, hO₁, hx₁, hδ₁, hC₁, hρ₁, hρ₁₄, hSE₁⟩ :=
    exists_cobordismFixedBoundary_localHalfMeanValue (A := A) hω hL₁ q hι true
  let O := O₀ ∩ O₁
  let e := stripSymplecticAreaDensity form v
  let δ := min δ₀ δ₁
  let r := min (min ρ₀ ρ₁) (δ / 4)
  let C := max C₀ C₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  have hr : 0 < r := lt_min (lt_min hρ₀ hρ₁) (by positivity)
  have hr₀ : r ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ ρ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₄ : r ≤ 1 / 4 := hr₀.trans hρ₀₄
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  have hrsq : r ^ 2 < δ / 2 := by
    have hh := mul_nonneg hr.le (sub_nonneg.mpr (show r ≤ 1 from hr₄.trans (by norm_num)))
    nlinarith
  have hxO : j₀ p ∈ O := ⟨hx₀, hxEq ▸ hx₁⟩
  have hnear' := eventually_prod_principal_iff.mp (hlim.eventually ((hO₀.inter hO₁).mem_nhds hxO))
  obtain ⟨R₀, hR₀, hNear⟩ := fixedBoundaryWindow_tail_eventually_exists out hnear'
  let Ray0 := cobordismFixedBoundary_endRay out s₀ ×ˢ Width
  have hRay0_meas : MeasurableSet Ray0 := by
    cases out
    · exact measurableSet_Ici.prod measurableSet_Icc
    · exact measurableSet_Iic.prod measurableSet_Icc
  let eExt : Point → ℝ := Ray0.indicator e
  have heExt : IntegrableOn eExt S := by
    have hSmeas : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Icc
    have h2 : Set.indicator S eExt = Ray0.indicator e := by
      funext z
      by_cases hz : z ∈ Ray0
      · rw [indicator_of_mem (show z ∈ S from ⟨mem_univ _, hz.2⟩)]
      · by_cases hzS : z ∈ S
        · rw [indicator_of_mem hzS, indicator_of_notMem hz]
          exact indicator_of_notMem hz e
        · rw [indicator_of_notMem hzS, indicator_of_notMem hz]
    exact (integrable_indicator_iff hSmeas).1 (h2 ▸ (integrable_indicator_iff hRay0_meas).2 heInt)
  have hTail := tendsto_stripTailIntegrals_zero heExt
  let X (s : ℝ) : Set ℝ := if out then Iic s else Ici s
  have hSmall : ∃ R₁ ≥ (0 : ℝ), ∀ s : ℝ, (if out then s ≤ -R₁ else R₁ ≤ s) →
      (∫ y in X s ×ˢ Width, eExt y) < δ / 2 := by
    have hsmall := gt_mem_nhds (half_pos hδ)
    cases out
    · obtain ⟨b, hb⟩ := eventually_atTop.1 (hTail.1.eventually hsmall)
      exact ⟨max 0 b, le_max_left _ _, fun s hs ↦ hb s ((le_max_right _ _).trans hs)⟩
    · obtain ⟨b, hb⟩ := eventually_atBot.1 (hTail.2.eventually hsmall)
      exact ⟨max 0 (-b), le_max_left _ _, fun s hs ↦ hb s
        (hs.trans (by simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-b))))⟩
  obtain ⟨R₁, hR₁, hSmall⟩ := hSmall
  let R' := max (max R₀ R₁) |s₀|
  let R := R' + 1
  let B := C * δ / r ^ 2 + 1
  have hR' : 0 ≤ R' := (hR₀.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hB : 0 < B := add_pos_of_nonneg_of_pos (by positivity) zero_lt_one
  refine ⟨R, by dsimp [R]; positivity, B, hB, fun s t ht hs ↦ ?_⟩
  let z : Point := (s, t)
  let BallS := ball z r ∩ closedStrip
  let a := if out then -R' else R'
  have hSub : BallS ⊆ X a ×ˢ Width := by
    intro y hy
    have hd := mem_ball.1 hy.1
    have hd' := (le_max_left _ _).trans_lt (show max (dist y.1 s) (dist y.2 t) < r from hd)
    rw [Real.dist_eq] at hd'
    refine ⟨?_, hy.2⟩
    cases out
    · change R ≤ s at hs
      change R' ≤ y.1
      dsimp only [R] at hs
      linarith [(abs_lt.1 hd').1]
    · change s ≤ -R at hs
      change y.1 ≤ -R'
      dsimp only [R] at hs
      linarith [(abs_lt.1 hd').2]
  have ha_ray : a ∈ cobordismFixedBoundary_endRay out s₀ := by
    cases out
    · change s₀ ≤ R'
      exact (le_abs_self s₀).trans (le_max_right _ _)
    · change -R' ≤ s₀
      have : -|s₀| ≤ s₀ := neg_abs_le s₀
      linarith [le_max_right (max R₀ R₁) |s₀|]
  have hXa_sub : X a ×ˢ Width ⊆ Ray0 :=
    prod_mono (endRay_subset_endRay out ha_ray) Subset.rfl
  have hBallInRay : ∀ y ∈ BallS, y.1 ∈ cobordismFixedBoundary_endRay out s₀ := fun y hy ↦
    (hXa_sub (hSub hy)).1
  have hmaps : MapsTo v BallS O := by
    intro y hy
    refine hNear y.1 ?_ y.2 hy.2
    have hY := (hSub hy).1
    cases out
    · exact ((le_max_left R₀ R₁).trans (le_max_left _ _)).trans hY
    · exact hY.trans (neg_le_neg ((le_max_left R₀ R₁).trans (le_max_left _ _)))
  have ha : if out then a ≤ -R₁ else R₁ ≤ a := by
    cases out
    · exact (le_max_right R₀ R₁).trans (le_max_left _ _)
    · exact neg_le_neg ((le_max_right R₀ R₁).trans (le_max_left _ _))
  have hTailmeas : MeasurableSet (X a ×ˢ Width) := by
    cases out
    · exact measurableSet_Ici.prod measurableSet_Icc
    · exact measurableSet_Iic.prod measurableSet_Icc
  have hIn : X a ×ˢ Width ⊆ closedStrip := fun _ hz ↦ hz.2
  have hPos : ∀ᵐ y ∂volume.restrict (X a ×ˢ Width), 0 ≤ e y := by
    refine (ae_restrict_iff' hTailmeas).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hIn] with y hy hY
    exact zeroHTail_area_nonneg (hy hY) (hcr y ⟨(hXa_sub hY).1, hy hY⟩)
  have hEeq_tail : (∫ y in X a ×ˢ Width, e y) = ∫ y in X a ×ˢ Width, eExt y :=
    setIntegral_congr_fun hTailmeas fun y hy ↦ (indicator_of_mem (hXa_sub hy) e).symm
  have hE : r ^ 2 + ∫ y in BallS, e y < δ := by
    have hh := setIntegral_mono_set (heInt.mono_set hXa_sub) hPos (Eventually.of_forall hSub)
    rw [hEeq_tail] at hh
    linarith [hh.trans_lt (hSmall a ha)]
  have hSmeas : MeasurableSet BallS :=
    measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
  have hEn : 0 ≤ r ^ 2 + ∫ y in BallS, e y := by
    have hEn' : 0 ≤ ∫ y in BallS, e y := by
      apply setIntegral_nonneg_of_ae_restrict
      refine (ae_restrict_iff' hSmeas).2 ?_
      filter_upwards [closedStrip_ae_le_openStrip (inter_subset_right : BallS ⊆ closedStrip)] with y hy hY
      exact zeroHTail_area_nonneg (hy hY) (hcr y ⟨hBallInRay y hY, hy hY⟩)
    exact add_nonneg (sq_nonneg r) hEn'
  have hbound : r ^ 2 * ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ^ 2 ≤ C * δ := by
    by_cases hside : t ≤ 1 / 2
    · have hz : ((s, (if false then 1 else 0)) : Point) + (if false then -1 else (1 : ℝ)) • ((0 : ℝ), t) = z := by
        simp [z]
      have hread := zeroHTail_meanValue_readback hι hZero hv hlo hup hcr heInt false s t r
        ⟨ht.1, hside⟩ hr hr₄ (by simpa only [hz] using hBallInRay)
        (O := O₀) (L := range j₀) Subset.rfl (δ := δ₀) (C := C₀)
        (fun w hsm hcr' htr hi hm hmn hs' ↦ hSE₀ w ⟨ht.1, hside⟩ hr hr₀ hsm hcr' htr hi hm hmn hs')
      dsimp only at hread
      rw [hz] at hread
      have hh := hread (fun y hy ↦ (hmaps hy).1) (hE.trans_le (min_le_left _ _))
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) hEn).trans
        (mul_le_mul_of_nonneg_left hE.le hC))
    · have hside' : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [le_of_not_ge hside]⟩
      have hz : ((s, (if true then 1 else 0)) : Point) + (if true then -1 else (1 : ℝ)) • ((0 : ℝ), 1 - t) = z := by
        ext <;> simp [z]
      have hread := zeroHTail_meanValue_readback hι hZero hv hlo hup hcr heInt true s (1 - t) r
        hside' hr hr₄ (by rw [hz]; exact hBallInRay)
        (O := O₁) (L := range j₁) Subset.rfl (δ := δ₁) (C := C₁)
        (fun w hsm hcr' htr hi hm hmn hs' ↦ hSE₁ w hside' hr hr₁ hsm hcr' htr hi hm hmn hs')
      dsimp only at hread
      rw [hz] at hread
      have hh := hread (fun y hy ↦ (hmaps hy).2) (hE.trans_le (min_le_right _ _))
      exact hh.trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) hEn).trans
        (mul_le_mul_of_nonneg_left hE.le hC))
  have hsquare : ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ^ 2 ≤ C * δ / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).2 (by simpa only [mul_comm] using hbound)
  change ‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ ≤ B
  dsimp only [B]
  nlinarith [sq_nonneg (‖fderivWithin ℝ (ι ∘ v) closedStrip z‖ - 1 / 2)]

/-- Bootstrap all-order window jets on a tail ray for a raw smooth map `v`. -/
private theorem exists_zeroHTail_windowJets {W' V : Type} [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {x : M} {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {χ : PartialDiffeomorph I 𝓘(ℝ, W') M W' ∞}
    (hxψ : x ∈ ψ.source) (hxχ : x ∈ χ.source) (hzψ : ψ x = 0) (hzχ : χ x = 0)
    (out : Bool) {s₀ : ℝ} {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip)
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 x))
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    {rate C : ℝ} (hrate : 0 ≤ rate) (hC : 0 ≤ C)
    (hC1 : ∀ᶠ s : ℝ in F out, ∀ t ∈ Width,
      ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-rate * |s|))
    (kind : Option Bool) {R : W' ≃ₗᵢ[ℝ] W'} (hR : Involutive R)
    (htrace : kind ≠ none → ∀ s ∈ cobordismFixedBoundary_endRay out s₀,
      v (s, chordWindowBase kind) ∈ χ.source →
      let w := χ (v (s, chordWindowBase kind))
      let B := cobordismFixedBoundary_endComplex A χ (chordWindowBase kind, w)
      R w = w ∧ ∀ y, R (B y) = -B (R y)) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ chordWindowTimes kind,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ v) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let c := chordWindowBase kind
  have hu : ContMDiffOn Iₚ I ∞ v S := closedStrip_eq_S ▸ hv
  let f := χ ∘ v
  let B := cobordismFixedBoundary_endComplex A χ
  have hB : ContDiffOn ℝ ∞ B (univ ×ˢ χ.target) := contDiffOn_cobordismFixedBoundary_endComplex χ
  obtain ⟨d, hd, hdχ⟩ := Metric.mem_nhds_iff.1 (χ.open_target.mem_nhds (hzχ ▸ χ.map_source hxχ))
  let K₀ := closedBall (0 : W') (d / 2)
  have hK₀ : K₀ ⊆ χ.target := (closedBall_subset_ball (half_lt_self hd)).trans hdχ
  obtain ⟨ρ, hρ, _, hρone, _, hρt⟩ :=
    (isCompact_closedBall (0 : W') (d / 2)).exists_contDiff_cutoff_eventuallyEq_one χ.open_target hK₀
  let B' (p : ℝ × W') := ρ p.2 • B p
  have hB' : ContDiff ℝ ∞ B' := hB.contDiff_smul_of_tsupport_subset
    (isOpen_univ.prod χ.open_target) (hρ.comp contDiff_snd).contDiffOn
    (fun p hp ↦ ⟨mem_univ _, hρt (tsupport_comp_subset_preimage ρ continuous_snd hp)⟩)
  have hB'eq (t : ℝ) (w : W') (hw : w ∈ K₀) : B' (t, w) = B (t, w) := by
    change ρ w • B (t, w) = B (t, w)
    rw [(hρone w hw).self_of_nhds, one_smul]
  let U := χ.source ∩ χ ⁻¹' ball (0 : W') (d / 2)
  have hU : IsOpen U := χ.contMDiffOn.continuousOn.isOpen_inter_preimage χ.open_source isOpen_ball
  have hxU : x ∈ U := ⟨hxχ, hzχ ▸ mem_ball_self (half_pos hd)⟩
  have hnear' := eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
  obtain ⟨r₀, _, hnear0⟩ := tail_eventually_exists out hnear'
  let r := max r₀ |s₀|
  have hray_sub : stripEndRay out r ⊆ cobordismFixedBoundary_endRay out s₀ := by
    intro s hs
    cases out
    · change s₀ ≤ s
      exact ((le_abs_self s₀).trans (le_max_right r₀ |s₀|)).trans hs
    · change s ≤ s₀
      have : -|s₀| ≤ s₀ := neg_abs_le s₀
      change s ≤ -r at hs
      linarith [le_max_right r₀ |s₀|]
  have hnear (s : ℝ) (hs : s ∈ stripEndRay out r) (t : ℝ) (ht : t ∈ Width) : v (s, t) ∈ U := by
    apply hnear0 s _ t ht
    cases out
    · exact (le_max_left r₀ |s₀|).trans hs
    · exact hs.trans (neg_le_neg (le_max_left r₀ |s₀|))
  let Q := (stripEndRay out r) ×ˢ Width
  have hQ : Q ⊆ S := fun _ h ↦ ⟨mem_univ _, h.2⟩
  have hmap : MapsTo v Q χ.source := fun z hz ↦ (hnear z.1 hz.1 z.2 hz.2).1
  have hf : ContDiffOn ℝ ∞ f Q := contMDiffOn_iff_contDiffOn.1 (χ.contMDiffOn.comp (hu.mono hQ) hmap)
  have hnearQ : ∀ᶠ s : ℝ in F out, s ∈ stripEndRay out r := by
    cases out
    · exact eventually_ge_atTop r
    · exact eventually_le_atBot (-r)
  have hJsq (z : Point) (hz : z ∈ Q) (w : W') : B' (z.2, f z) (B' (z.2, f z) w) = -w := by
    have hsrc := hmap hz
    have htar : f z ∈ χ.target := χ.map_source hsrc
    have hK : f z ∈ K₀ := ball_subset_closedBall (hnear z.1 hz.1 z.2 hz.2).2
    rw [hB'eq z.2 _ hK]
    let J := A.complexStructure.freezeSmooth z.2
    have h := (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply χ.toOpenPartialHomeomorph htar
      (χ.mdifferentiableAt (by simp) (χ.map_target htar)) (χ.symm.mdifferentiableAt (by simp) htar) w
    simpa only [B, cobordismFixedBoundary_endComplex, SmoothAlmostComplexStructure.toContMDiff_chartPushforward]
      using h
  have hRayClosed : IsClosed (stripEndRay out r) := by cases out <;> simp [stripEndRay, isClosed_Iic, isClosed_Ici]
  have hRayUnique : UniqueDiffOn ℝ (stripEndRay out r) := by
    cases out <;> simp [stripEndRay, uniqueDiffOn_Iic, uniqueDiffOn_Ici]
  have hClosed : ∀ z ∈ Q, fderivWithin ℝ f Q z ds = -B (z.2, f z) (fderivWithin ℝ f Q z dt) :=
    (zeroHTail_coordEquation (A := A) hv χ hRayClosed hRayUnique hmap
      (fun z hz ↦ hcr z ⟨hray_sub hz.1, hz.2⟩)).2
  have hN : ∀ᶠ s : ℝ in F out, stripEndRay out r ∈ 𝓝 s := by
    cases out
    · exact (eventually_gt_atTop r).mono fun _ hs ↦ Ici_mem_nhds hs
    · exact (eventually_lt_atBot (-r)).mono fun _ hs ↦ Iic_mem_nhds hs
  have hcr' : ∀ᶠ s : ℝ in F out, ∀ t ∈ Width,
      fderivWithin ℝ f S (s, t) ds + B' (t, f (s, t)) (fderivWithin ℝ f S (s, t) dt) = 0 := by
    filter_upwards [hnearQ, hN] with s hs hN' t ht
    have hz : (s, t) ∈ Q := ⟨hs, ht⟩
    have hw : f (s, t) ∈ K₀ := ball_subset_closedBall (hnear s hs t ht).2
    have hset : Q = S ∩ Prod.fst ⁻¹' stripEndRay out r := by
      ext z
      exact ⟨fun hz ↦ ⟨⟨mem_univ _, hz.2⟩, hz.1⟩, fun hz ↦ ⟨hz.2, hz.1.2⟩⟩
    have hDerivative : fderivWithin ℝ f Q (s, t) = fderivWithin ℝ f S (s, t) := by
      rw [hset, fderivWithin_inter (continuous_fst.continuousAt.preimage_mem_nhds hN')]
    have h := hClosed (s, t) hz
    change fderivWithin ℝ f Q (s, t) ds = -B (t, f (s, t)) (fderivWithin ℝ f Q (s, t) dt) at h
    rw [hDerivative] at h
    rw [hB'eq t _ hw, h]
    exact neg_add_cancel _
  have h0 : ∀ i ≤ (1 : ℕ), ∃ C' : ℝ, 0 ≤ C' ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ i (ψ ∘ v) S (s, t)‖ ≤ C' * Real.exp (-rate * |s|) := by
    intro i hi
    refine ⟨C, hC, hC1.mono fun s hs t ht ↦ ?_⟩
    rcases i with _ | i
    · rw [norm_iteratedFDerivWithin_zero]
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)
    · have hzero : i = 0 := by omega
      subst i
      have hd : UniqueDiffWithinAt ℝ S (s, t) :=
        (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩
      change ‖iteratedFDerivWithin ℝ 1 (ψ ∘ v) S (s, t)‖ ≤ _
      rw [norm_iteratedFDerivWithin_one _ hd]
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht)
  obtain ⟨C₀, hC₀, hb₀⟩ := exists_cobordismFixedBoundary_centeredEndChartJets hxψ hxχ hzψ hzχ hu out hlim
    hrate (show Width ⊆ Width from Subset.rfl) 0 (fun i hi ↦ h0 i (hi.trans zero_le_one))
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_cobordismFixedBoundary_centeredEndChartJets hxψ hxχ hzψ hzχ hu out hlim
    hrate (show Width ⊆ Width from Subset.rfl) 1 h0
  have hC' : ∀ᶠ s : ℝ in F out, ∀ t ∈ Width,
      ‖f (s, t)‖ + ‖fderivWithin ℝ f S (s, t)‖ ≤ (C₀ + C₁) * Real.exp (-rate * |s|) := by
    filter_upwards [hb₀, hb₁] with s hz hd t ht
    have h₀ := hz t ht
    have h₁ := hd t ht
    rw [norm_iteratedFDerivWithin_zero] at h₀
    have huq : UniqueDiffWithinAt ℝ S (s, t) :=
      (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩
    rw [norm_iteratedFDerivWithin_one (χ ∘ v) huq] at h₁
    rw [add_mul]
    exact add_le_add h₀ h₁
  obtain ⟨Ω, K, hK, hKU, hΩ, hwidth, hshape, hcover, hreal⟩ := exists_chordStripWindow_geometry kind
  have hc : c ∈ Width := by cases kind with | none => simp [c, chordWindowBase] | some b => cases b <;> simp [c, chordWindowBase]
  have htrace' : ∀ᶠ s : ℝ in F out, ∀ y : ℝ, (y : ℂ) ∈ Ω →
      R (f (s, c)) = f (s, c) ∧ ∀ w, R (B' (c, f (s, c)) w) = -B' (c, f (s, c)) (R w) := by
    filter_upwards [hnearQ] with s hs y hy
    have hw : f (s, c) ∈ K₀ := ball_subset_closedBall (hnear s hs c hc).2
    rw [hB'eq c (f (s, c)) hw]
    exact htrace (hreal y hy) s (hray_sub hs) (hmap (show (s, c) ∈ Q from ⟨hs, hc⟩))
  have hj (i : ℕ) := exists_cobordismFixedBoundary_timeDependentWindowJets hK hKU hΩ hwidth
    (kind.getD false) c hshape hcover hR hB' out hf hcr'
    (hnearQ.mono fun s hs t ht ↦ ContinuousLinearMap.ext (hJsq (s, t) ⟨hs, ht⟩))
    htrace' hrate (add_nonneg hC₀ hC₁) hC' i
  have htSub : chordWindowTimes kind ⊆ Width := by
    cases kind with
    | none => exact Icc_subset_Icc (by norm_num) (by norm_num)
    | some b => cases b <;> exact Icc_subset_Icc (by norm_num) (by norm_num)
  exact exists_cobordismFixedBoundary_centeredEndChartJets hxχ hxψ hzχ hzψ hu out hlim hrate htSub k (fun i _ ↦ hj i)

/-- Full all-order bootstrap on a tail ray from C¹ (or uniform C¹ with `rate = 0`) bounds. -/
private theorem exists_zeroHTail_allOrders_of_C1 {W' : Type} [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hω : form.IsNondegenerate) (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W') M W' ∞} (hx : j₀ p ∈ ψ.source) (hzero : ψ (j₀ p) = 0)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip) {s₀ : ℝ}
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (j₀ p)))
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ range j₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ range j₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    {rate C : ℝ} (hrate : 0 ≤ rate) (hC : 0 ≤ C)
    (hC1 : ∀ᶠ s : ℝ in F out, ∀ t ∈ Width,
      ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-rate * |s|))
    (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ v) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
  let x := j₀ p
  have hl {n : ℕ} (χ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
      (hs : x ∈ χ.source) (hχ : χ x = 0) (upper : Bool) {L : Set M}
      (himg : χ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
      (hstd : ∀ w ∈ χ.target ∩ (boundaryPlane n : Set _),
        cobordismFixedBoundary_endComplex A χ (chordWindowBase (some upper), w) =
          boundaryStandardComplex n)
      (htr : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, chordWindowBase (some upper)) ∈ L) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℝ in F out, ∀ t ∈ chordWindowTimes (some upper),
        ‖iteratedFDerivWithin ℝ k (ψ ∘ v) S (s, t)‖ ≤ B * Real.exp (-rate * |s|) := by
    let R := boundaryReflection n
    have hR : Involutive R := fun w ↦ by
      apply ofLp_injective (p := 2)
      simp only [R, boundaryReflection_ofLp, neg_neg]
    apply exists_zeroHTail_windowJets (A := A) hx hs hzero hχ out hv hlim hcr hrate hC hC1
      (some upper) hR ?_ k
    intro _ s hsRay hs'
    let w := χ (v (s, chordWindowBase (some upper)))
    have hw : w ∈ boundaryPlane n := (himg hs').2 (htr s hsRay)
    have ht : w ∈ χ.target := χ.map_source hs'
    change R w = w ∧ ∀ y, R (cobordismFixedBoundary_endComplex A χ (chordWindowBase (some upper), w) y) =
      -cobordismFixedBoundary_endComplex A χ (chordWindowBase (some upper), w) (R y)
    rw [hstd w ⟨ht, hw⟩]
    refine ⟨?_, fun y ↦ ?_⟩
    · apply ofLp_injective (p := 2)
      rw [mem_boundaryPlane] at hw
      simp only [R, boundaryReflection_ofLp, hw, neg_zero]
      exact Prod.ext rfl hw.symm
    · apply ofLp_injective (p := 2)
      simp only [R, boundaryReflection_ofLp, boundaryStandardComplex_ofLp, ofLp_neg,
        Prod.neg_mk, neg_neg]
  have hTame (t : ℝ) : form.Tames (A.complexStructure.freezeSmooth t) := A.freezeSmooth_tames t
  obtain ⟨χ₀, hχ₀, hz₀, him₀, _, hstd₀⟩ := exists_lagrangianBoundaryChart hω (hTame 0) hL₀ p
  obtain ⟨χ₁, hχ₁, hz₁, him₁, _, hstd₁⟩ := exists_lagrangianBoundaryChart hω (hTame 1) hL₁ q
  obtain ⟨B₀, hB₀, hlow⟩ := hl χ₀ hχ₀ hz₀ false him₀ (by simpa [chordWindowBase, cobordismFixedBoundary_endComplex] using hstd₀)
    (fun s hs ↦ by simpa [chordWindowBase] using hlo s hs)
  have hx1 : x ∈ χ₁.source := by dsimp only [x]; rwa [hxEq]
  have hz1 : χ₁ x = 0 := by dsimp only [x]; rwa [hxEq]
  obtain ⟨B₁, hB₁, hupp⟩ := hl χ₁ hx1 hz1 true him₁
    (by simpa [chordWindowBase, cobordismFixedBoundary_endComplex] using hstd₁)
    (fun s hs ↦ by simpa [chordWindowBase] using hup s hs)
  obtain ⟨Bm, hBm, hmid⟩ := exists_zeroHTail_windowJets (A := A) hx hx hzero hzero out hv hlim hcr
    hrate hC hC1 none (R := LinearIsometryEquiv.refl ℝ W') (fun _ ↦ rfl) (fun hn ↦ (hn rfl).elim) k
  let B := B₀ + B₁ + Bm
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [hlow, hupp, hmid] with s hs₀ hs₁ hsm t ht
  obtain ⟨side, hh⟩ := chordWindowTimes_cover t ht
  cases side with
  | none =>
    exact (hsm t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))
  | some b =>
    cases b
    · exact (hs₀ t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))
    · exact (hs₁ t hh).trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (Real.exp_nonneg _))

/-- Uniform chart jets (rate `0`) on the tail ray for a raw smooth map `v`. -/
private theorem exists_zeroHTail_uniformChartJet {W' : Type} [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W']
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hω : form.IsNondegenerate) (hL₀ : hω.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, W') M W' ∞} (hx : j₀ p ∈ ψ.source) (hzero : ψ (j₀ p) = 0)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip) {s₀ : ℝ}
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (j₀ p)))
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ range j₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ range j₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    (heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width)) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (ψ ∘ v) S (s, t)‖ ≤ B := by
  let x := j₀ p
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (ψ.open_source.mem_nhds hx)
  let re (y : M) := b y • ψ y
  have hre : ContMDiff I 𝓘(ℝ, W') ∞ re := by
    apply contMDiff_of_tsupport
    intro y hy
    have hsrc : y ∈ ψ.source := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hsrc))
  have heq : re =ᶠ[𝓝 x] ψ := b.eventuallyEq_one.mono fun y hy ↦ by
    have hy' : b y = (1 : ℝ) := hy
    change b y • ψ y = ψ y
    rw [hy', one_smul]
  obtain ⟨R, _, C, hC, hbound⟩ := exists_zeroHTail_uniformAmbientFirstJet (A := A) hω hL₀ hL₁
    (hre.of_le (by simp)) hZero out hxEq hv hlim hlo hup hcr heInt
  have hevent : ∀ᶠ s in F out, ∀ t ∈ Width, ‖fderivWithin ℝ (re ∘ v) closedStrip (s, t)‖ ≤ C := by
    cases out
    · exact (eventually_ge_atTop R).mono fun s hs t ht ↦ hbound s t ht hs
    · exact (eventually_le_atBot (-R)).mono fun s hs t ht ↦ hbound s t ht hs
  obtain ⟨U, hUre, hU, hxU⟩ := _root_.mem_nhds_iff.1 (show {y | re y = ψ y} ∈ 𝓝 x from heq)
  have hnear : ∀ᶠ s in F out, ∀ t ∈ Width, v (s, t) ∈ U :=
    eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
  have hlimψ : Tendsto (ψ ∘ v) ((F out) ×ˢ 𝓟 Width) (𝓝 (0 : W')) := by
    have hc := (ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hx)).tendsto.comp hlim
    rwa [hzero] at hc
  have hval : ∀ᶠ s in F out, ∀ t ∈ Width, ‖ψ (v (s, t))‖ < 1 :=
    eventually_prod_principal_iff.mp (hlimψ.eventually (Metric.ball_mem_nhds (0 : W') zero_lt_one)) |>.mono
      (fun s hs t ht ↦ by simpa only [Metric.mem_ball, dist_zero_right, comp_apply] using hs t ht)
  have hC1_zero : ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ (1 + C) * Real.exp (-(0 : ℝ) * |s|) := by
    filter_upwards [hevent, hnear, hval] with s hD hs hv' t ht
    have hz : (s, t) ∈ closedStrip := ht
    have hcont := hv.continuousOn (s, t) hz
    have hloc : re ∘ v =ᶠ[𝓝[closedStrip] (s, t)] ψ ∘ v :=
      (hcont.tendsto.eventually (hU.mem_nhds (hs t ht))).mono (fun y hy ↦ hUre hy)
    have hd := hloc.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
    have hEnd : ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C := by
      rw [← closedStrip_eq_S, ← hd]
      exact hD t ht
    simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using add_le_add (hv' t ht).le hEnd
  obtain ⟨B, hB, hjet⟩ := exists_zeroHTail_allOrders_of_C1 (A := A) hω hL₀ hL₁ out hxEq hx hzero
    hv hlim hlo hup hcr (rate := 0) le_rfl (by positivity) hC1_zero k
  exact ⟨B, hB, hjet.mono fun _ hs _ ht ↦ by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hs _ ht⟩

/-- **Master zero-H tail-ray theorem**: given a pre-chosen `ZeroHEndRateWitness W`, ANY smooth map
`v` satisfying the zero-H CR equation, Lagrangian boundary conditions and finite symplectic area
on a half-strip tail `cobordismFixedBoundary_endRay out s₀` has all-order centered Darboux chart
jets at the exact pre-chosen rate `W.rate`. -/
theorem exists_zeroHTail_allOrders_of_witness
    (hω : form.IsSymplectic) (A : StripData form) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    (W : ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out p q)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip) {s₀ : ℝ}
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (j₀ p)))
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ range j₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ range j₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    (heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width)) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (W.ψ ∘ v) S (s, t)‖ ≤ B * Real.exp (-W.rate * |s|) := by
  let n := finrank ℝ B₀
  let V := BoundaryCoordinates n
  let σ := stripEndSymplecticForm n
  let e := stripSymplecticAreaDensity form v
  let f := W.ψ ∘ v
  let X := cobordismFixedBoundary_endRay out
  let U := W.ψ.source ∩ W.ψ ⁻¹' ball (0 : V) (W.r / 2)
  have hU : IsOpen U := W.ψ.contMDiffOn.continuousOn.isOpen_inter_preimage W.ψ.open_source isOpen_ball
  have hxU : j₀ p ∈ U := ⟨W.hx, W.hcenter ▸ mem_ball_self (half_pos W.hr)⟩
  have hnear' := eventually_prod_principal_iff.mp (hlim.eventually (hU.mem_nhds hxU))
  obtain ⟨R₀, _, hNear⟩ := fixedBoundaryWindow_tail_eventually_exists out hnear'
  let a : ℝ := if out then -(max R₀ |s₀|) else max R₀ |s₀|
  have ha_ray : a ∈ X s₀ := by
    cases out
    · change s₀ ≤ max R₀ |s₀|
      exact (le_abs_self s₀).trans (le_max_right _ _)
    · change -(max R₀ |s₀|) ≤ s₀
      have : -|s₀| ≤ s₀ := neg_abs_le s₀
      linarith [le_max_right R₀ |s₀|]
  have hXa_sub : X a ⊆ X s₀ := endRay_subset_endRay out ha_ray
  let Q₀ := X a ×ˢ Width
  have hQ₀sub : Q₀ ⊆ closedStrip := fun _ hz ↦ hz.2
  have hX₀ : UniqueDiffOn ℝ (X a) := uniqueDiffOn_endRay out a
  have hQ₀ : UniqueDiffOn ℝ Q₀ := hX₀.prod uniqueDiffOn_Icc_zero_one
  have hMap₀ : MapsTo v Q₀ U := by
    intro z hz
    apply hNear z.1 _ z.2 hz.2
    cases out
    · exact (le_max_left R₀ |s₀|).trans hz.1
    · exact hz.1.trans (neg_le_neg (le_max_left R₀ |s₀|))
  have hmap₀ : MapsTo v Q₀ W.ψ.source := fun z hz ↦ (hMap₀ hz).1
  have hcoord₀ : MapsTo f Q₀ (closedBall (0 : V) (W.r / 2)) :=
    fun z hz ↦ ball_subset_closedBall (hMap₀ hz).2
  obtain ⟨hf₀, hCR₀⟩ := zeroHTail_coordEquation (A := A) hv W.ψ (isClosed_endRay out a) hX₀ hmap₀
    (fun z hz ↦ hcr z ⟨hXa_sub hz.1, hz.2⟩)
  have hf₂ : ContDiffOn ℝ 2 f Q₀ := hf₀.of_le (by simp)
  have ha₀ (s : ℝ) (hs : s ∈ X a) : f (s, 0) ∈ boundaryPlane n :=
    (W.hside₀ (hmap₀ (show (s, (0 : ℝ)) ∈ Q₀ from ⟨hs, by simp⟩))).2 (hlo s (hXa_sub hs))
  have ha₁ (s : ℝ) (hs : s ∈ X a) : f (s, 1) ∈ W.P₁ :=
    (W.hside₁ (hmap₀ (show (s, (1 : ℝ)) ∈ Q₀ from ⟨hs, by simp⟩))).2 (hup s (hXa_sub hs))
  have heQ₀ : IntegrableOn e Q₀ := heInt.mono_set (prod_mono hXa_sub Subset.rfl)
  let D₀ := fderivWithin ℝ f Q₀
  have hArea (z : Point) (hz : z ∈ Q₀) : e z = σ (D₀ z ds) (D₀ z dt) := by
    have hd := zeroHTail_coordDerivative hv W.ψ hQ₀ hQ₀sub hmap₀ hz
    let D' := mfderivWithin Iₚ I v closedStrip z
    have hₛ : D₀ z ds = mfderiv I 𝓘(ℝ, V) W.ψ (v z) (D' ds) := hd ds
    have hₜ : D₀ z dt = mfderiv I 𝓘(ℝ, V) W.ψ (v z) (D' dt) := hd dt
    have hd' : e z = form.eval₂ (v z) (D' ds) (D' dt) := by
      dsimp only [e, stripSymplecticAreaDensity]
      rw [← closedStrip_eq_S]
      exact (form.eval₂_apply (v z) (D' ds) (D' dt)).symm
    calc
      e z = form.eval₂ (v z) (D' ds) (D' dt) := hd'
      _ = σ (mfderiv I 𝓘(ℝ, V) W.ψ (v z) (D' ds)) (mfderiv I 𝓘(ℝ, V) W.ψ (v z) (D' dt)) :=
        W.hψ _ (hmap₀ hz) _ _
      _ = σ (D₀ z ds) (D₀ z dt) := congrArg₂ (fun x y : V ↦ σ x y) hₛ.symm hₜ.symm
  have hcoQ (z : Point) (hz : z ∈ Q₀) : W.c * ‖D₀ z dt‖ ^ 2 ≤ e z := by
    let b := D₀ z dt
    let Jb := cobordismFixedBoundary_endComplex A W.ψ (z.2, f z) b
    have h := W.hco (z.2, f z) ⟨hz.2, hcoord₀ hz⟩ b
    refine h.trans_eq ?_
    rw [hArea z hz, hCR₀ z hz]
    change σ b Jb = σ (-Jb) b
    exact (σ.neg_eq _ _).symm.trans (DFunLike.congr_fun (map_neg σ.toBilinForm Jb) b).symm
  have hcoe₀ (z : Point) (hz : z ∈ Q₀) : W.derivConst * ‖D₀ z‖ ^ 2 ≤ e z := by
    have hJb : ‖cobordismFixedBoundary_endComplex A W.ψ (z.2, f z)‖ ≤ W.Mbound :=
      W.hJbound (z.2, f z) ⟨hz.2, hcoord₀ hz⟩
    have hb : ‖D₀ z ds‖ ≤ W.Mbound * ‖D₀ z dt‖ := by
      rw [hCR₀ z hz, norm_neg]
      exact ((cobordismFixedBoundary_endComplex A W.ψ (z.2, f z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hJb (norm_nonneg _))
    have hop : ‖D₀ z‖ ≤ (W.Mbound + 1) * ‖D₀ z dt‖ := by
      calc
        ‖D₀ z‖ ≤ ‖D₀ z ds‖ + ‖D₀ z dt‖ := norm_fderiv_le_axes _
        _ ≤ W.Mbound * ‖D₀ z dt‖ + ‖D₀ z dt‖ := add_le_add hb le_rfl
        _ = (W.Mbound + 1) * ‖D₀ z dt‖ := by ring
    have hpow : ‖D₀ z‖ ^ 2 ≤ ((W.Mbound + 1) * ‖D₀ z dt‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    calc
      W.derivConst * ‖D₀ z‖ ^ 2 ≤ W.derivConst * ((W.Mbound + 1) * ‖D₀ z dt‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hpow W.derivConst_pos.le
      _ = W.c * ‖D₀ z dt‖ ^ 2 := by
        dsimp only [ZeroHEndRateWitness.derivConst]
        field_simp [show W.Mbound + 1 ≠ 0 by linarith [W.hM]]
      _ ≤ e z := hcoQ z hz
  have hEnergy₀ (s : ℝ) (hs : s ∈ X a) :
      (∫ z in X s ×ˢ Width, e z) ≤ (∫ z in Q₀, e z) * Real.exp (-(W.alpha * |s - a|)) := by
    cases out
    · have hb := stripEnd_areaTail_le_exp_of_coercive W.hc norm_boundaryStandardComplex
        (fun x y ↦ stripEndSymplecticForm_eq_neg_inner x y) W.hGap W.hP₀ W.hP₁ hf₂ ha₀ ha₁
        heQ₀ hArea hcoQ
      have has : a ≤ s := hs
      simpa only [Q₀, X, ZeroHEndRateWitness.alpha, cobordismFixedBoundary_endRay,
        Bool.false_eq_true, ite_false, abs_of_nonneg (sub_nonneg.mpr has), neg_mul] using hb s has
    · have hb := stripEnd_negativeAreaTail_le_exp_of_coercive W.hc norm_boundaryStandardComplex
        (fun x y ↦ stripEndSymplecticForm_eq_neg_inner x y) W.hGap W.hP₀ W.hP₁ hf₂ ha₀ ha₁
        heQ₀ hArea hcoQ
      have hsa : s ≤ a := hs
      simpa only [Q₀, X, ZeroHEndRateWitness.alpha, cobordismFixedBoundary_endRay,
        ite_true, abs_sub_comm s a, abs_of_nonneg (sub_nonneg.mpr hsa), neg_mul] using hb s hsa
  obtain ⟨B₁, _, hjet₁⟩ := exists_zeroHTail_uniformChartJet (A := A) hω.isNondegenerate hL₀ hL₁
    hZero out hxEq W.hx W.hcenter hv hlim hlo hup hcr heInt 1
  obtain ⟨B₂, _, hjet₂⟩ := exists_zeroHTail_uniformChartJet (A := A) hω.isNondegenerate hL₀ hL₁
    hZero out hxEq W.hx W.hcenter hv hlim hlo hup hcr heInt 2
  have ha_lt : ∀ᶠ s : ℝ in F out, if out then s < a else a < s := by
    cases out
    · exact eventually_gt_atTop a
    · exact eventually_lt_atBot a
  obtain ⟨b₀, _, hfar⟩ := fixedBoundaryWindow_tail_eventually_exists out ((ha_lt.and hjet₁).and hjet₂)
  let b := if out then -b₀ else b₀
  have hb (s : ℝ) (hs : s ∈ X b) : s ∈ stripEndRay out b₀ := by cases out <;> exact hs
  have hTail (s : ℝ) (hs : s ∈ X b) : s ∈ X a := by
    have he' := (hfar s (hb s hs)).1.1
    cases out <;> exact he'.le
  have hba : b ∈ X a := hTail b (by cases out <;> simp [X, cobordismFixedBoundary_endRay])
  let Q := X b ×ˢ Width
  have hsub : Q ⊆ Q₀ := fun z hz ↦ ⟨hTail z.1 hz.1, hz.2⟩
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_endRay out b).prod uniqueDiffOn_Icc_zero_one
  have hf : ContDiffOn ℝ 2 f Q := (hf₀.mono hsub).of_le (by simp)
  have hs₀ (s : ℝ) (hs : s ∈ X b) : f (s, 0) ∈ boundaryPlane n := ha₀ s (hTail s hs)
  have hs₁ (s : ℝ) (hs : s ∈ X b) : f (s, 1) ∈ W.P₁ := ha₁ s (hTail s hs)
  have hJ (m : ℕ) (z : Point) (hz : z ∈ Q) :
      iteratedFDerivWithin ℝ m f Q z = iteratedFDerivWithin ℝ m f S z := by
    have hN : X a ∈ 𝓝 z.1 := by
      have he' := (hfar z.1 (hb z.1 hz.1)).1.1
      cases out
      · exact Ici_mem_nhds he'
      · exact Iic_mem_nhds he'
    have he' : Q₀ =ᶠ[𝓝 z] S := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hN] with w hw
      exact ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hw, h.2⟩⟩
    exact (iteratedFDerivWithin_subset hsub hQ hQ₀ (hf₀.of_le (by simp)) hz).trans
      (iteratedFDerivWithin_congr_set he' m)
  have hjet (m : ℕ) (z : Point) (hz : z ∈ Q) : m = 1 ∨ m = 2 →
      ‖iteratedFDerivWithin ℝ m f Q z‖ ≤ if m = 1 then B₁ else B₂ := by
    intro hm
    rw [hJ m z hz]
    rcases hm with rfl | rfl
    · simpa only [ite_true] using (hfar z.1 (hb z.1 hz.1)).1.2 z.2 hz.2
    · simpa using (hfar z.1 (hb z.1 hz.1)).2 z.2 hz.2
  have hDer (z : Point) (hz : z ∈ Q) : fderivWithin ℝ f Q z = D₀ z :=
    (((hf₀.differentiableOn (by simp)) z (hsub hz)).hasFDerivWithinAt.mono hsub).fderivWithin (hQ z hz)
  have hcoe (z : Point) (hz : z ∈ Q) : W.derivConst * ‖fderivWithin ℝ f Q z‖ ^ 2 ≤ e z := by
    rw [hDer z hz]
    exact hcoe₀ z (hsub hz)
  have hQm : MeasurableSet Q₀ := by
    cases out
    · exact measurableSet_Ici.prod measurableSet_Icc
    · exact measurableSet_Iic.prod measurableSet_Icc
  let β := (∫ z in Q₀, e z) * Real.exp (-(W.alpha * |b - a|))
  have hβ : 0 ≤ β := mul_nonneg (setIntegral_nonneg hQm (fun z hz ↦
    (mul_nonneg W.derivConst_pos.le (sq_nonneg _)).trans (hcoe₀ z hz))) (Real.exp_nonneg _)
  have hEnergy (s : ℝ) (hs : s ∈ X b) :
      (∫ z in X s ×ˢ Width, e z) ≤ β * Real.exp (-(W.alpha * |s - b|)) := by
    have H := hEnergy₀ s (hTail s hs)
    have hn : |s - a| = |s - b| + |b - a| := by
      cases out
      · have hb' : a ≤ b := hba
        have hs' : b ≤ s := hs
        rw [abs_of_nonneg (sub_nonneg.mpr (hb'.trans hs')), abs_of_nonneg (sub_nonneg.mpr hs'),
          abs_of_nonneg (sub_nonneg.mpr hb')]
        ring
      · have hb' : b ≤ a := hba
        have hs' : s ≤ b := hs
        rw [abs_of_nonpos (sub_nonpos.mpr (hs'.trans hb')), abs_of_nonpos (sub_nonpos.mpr hs'),
          abs_of_nonpos (sub_nonpos.mpr hb')]
        ring
    refine H.trans_eq ?_
    dsimp only [β]
    rw [mul_assoc, ← Real.exp_add, hn]
    congr 2
    ring
  obtain ⟨C₁, hC₁, hC1⟩ := exists_cobordismFixedBoundary_C1_of_endEnergy_and_uniformSecond W.hdisj out
    W.alpha_pos W.derivConst_pos hβ hf hs₀ hs₁ (heQ₀.mono_set hsub)
    (fun z hz ↦ by simpa using hjet 1 z hz (Or.inl rfl))
    (fun z hz ↦ by simpa using hjet 2 z hz (Or.inr rfl)) hcoe hEnergy
  exact exists_zeroHTail_allOrders_of_C1 (A := A) hω.isNondegenerate hL₀ hL₁ out hxEq
    W.hx W.hcenter hv hlim hlo hup hcr W.rate_pos.le hC₁.le hC1 k

/-- All-order smooth ambient readout jets at `W.rate` for any smooth readout `ι : M → W'`. -/
theorem exists_zeroHTail_readoutJets_of_witness
    (hω : form.IsSymplectic) (A : StripData form) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    (W : ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out p q)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip) {s₀ : ℝ}
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (j₀ p)))
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ range j₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ range j₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    (heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width))
    {W' : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (ι : M → W') (hι : ContMDiff I 𝓘(ℝ, W') ∞ ι) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ s in F out, ∀ t ∈ Width,
      ‖iteratedFDerivWithin ℝ k (fun z ↦ ι (v z) - ι (j₀ p)) closedStrip (s, t)‖ ≤
        B * Real.exp (-W.rate * |s|) := by
  have hs := exists_cobordismFixedBoundary_centeredReadoutJets (ψ := W.ψ) ι hι W.hx W.hcenter
    (closedStrip_eq_S ▸ hv) out hlim W.rate_pos.le (Subset.rfl : Width ⊆ Width) k
    (fun i _ ↦ exists_zeroHTail_allOrders_of_witness hω A hZero hL₀ hL₁ out hxEq W hv hlim hlo hup hcr heInt i)
  rwa [closedStrip_eq_S]

/-- All-order native `extChartAt` exponential end jets at `W.rate` for a zero-H tail map `v`. -/
theorem exists_zeroHTail_extChartJets_of_witness
    (hω : form.IsSymplectic) (A : StripData form) (hZero : ∀ t y, A.hamiltonian (t, y) = 0)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (out : Bool) {p : N₀} {q : N₁} (hxEq : j₀ p = j₁ q)
    (W : ZeroHEndRateWitness (finrank ℝ B₀) A j₀ j₁ out p q)
    {v : Point → M} (hv : ContMDiffOn Iₚ I ∞ v closedStrip) {s₀ : ℝ}
    (hlim : Tendsto v ((F out) ×ˢ 𝓟 Width) (𝓝 (j₀ p)))
    (hlo : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 0) ∈ range j₀)
    (hup : ∀ s ∈ cobordismFixedBoundary_endRay out s₀, v (s, 1) ∈ range j₁)
    (hcr : ∀ z ∈ cobordismFixedBoundary_endRay out s₀ ×ˢ Ioo (0 : ℝ) 1,
      mfderiv Iₚ I v z ds + A.complexStructure.tangentEndomorphism (z.2, v z)
        (mfderiv Iₚ I v z dt) = 0)
    (heInt : IntegrableOn (stripSymplecticAreaDensity form v)
      (cobordismFixedBoundary_endRay out s₀ ×ˢ Width))
    (x₀ : M) (hx₀ : j₀ p ∈ (extChartAt I x₀).source) (k : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
      v (s, t) ∈ (extChartAt I x₀).source ∧
      ‖iteratedFDerivWithin ℝ k (fun z ↦ extChartAt I x₀ (v z) - extChartAt I x₀ (j₀ p))
        closedStrip (s, t)‖ ≤ C * Real.exp (-W.rate * |s|) := by
  let x := j₀ p
  let χ := extChartAt I x₀
  obtain ⟨b, _, hb⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 ((isOpen_extChartAt_source x₀).mem_nhds hx₀)
  let ι (y : M) : E := b y • χ y
  have hι : ContMDiff I 𝓘(ℝ, E) ∞ ι := by
    apply contMDiff_of_tsupport
    intro y hy
    have hsrc : y ∈ χ.source := hb (tsupport_smul_subset_left _ _ hy)
    exact b.contMDiffAt.smul ((contMDiffOn_extChartAt (I := I) (x := x₀)).contMDiffAt
      (extChartAt_source I x₀ ▸ (isOpen_extChartAt_source x₀).mem_nhds hsrc))
  have heq : ι =ᶠ[𝓝 x] χ := b.eventuallyEq_one.mono fun y hy ↦ by
    have hy' : b y = (1 : ℝ) := hy
    change b y • χ y = χ y
    rw [hy', one_smul]
  have hιx : ι x = χ x := heq.self_of_nhds
  obtain ⟨U, hUeq, hU, hxU⟩ := _root_.mem_nhds_iff.1 (show {y | ι y = χ y} ∈ 𝓝 x from heq)
  let U' := U ∩ χ.source
  have hU' : IsOpen U' := hU.inter (isOpen_extChartAt_source x₀)
  have hxU' : x ∈ U' := ⟨hxU, hx₀⟩
  have hnear : ∀ᶠ s in F out, ∀ t ∈ Width, v (s, t) ∈ U' :=
    eventually_prod_principal_iff.mp (hlim.eventually (hU'.mem_nhds hxU'))
  obtain ⟨C, hC, hjet⟩ := exists_zeroHTail_readoutJets_of_witness hω A hZero hL₀ hL₁ out hxEq W
    hv hlim hlo hup hcr heInt ι hι k
  obtain ⟨R, hR, hall⟩ := fixedBoundaryWindow_tail_eventually_exists out (hnear.and hjet)
  refine ⟨C, R, hC, hR, fun s t ht hs ↦ ?_⟩
  have hst := hall s (by cases out <;> exact hs)
  refine ⟨(hst.1 t ht).2, ?_⟩
  have hz : (s, t) ∈ closedStrip := ht
  have hcont := hv.continuousOn (s, t) hz
  have hloc : (fun z ↦ χ (v z) - χ x) =ᶠ[𝓝[closedStrip] (s, t)] (fun z ↦ ι (v z) - ι x) :=
    (hcont.tendsto.eventually (hU.mem_nhds (hst.1 t ht).1)).mono fun y hy ↦ by
      dsimp only
      rw [hUeq hy, hιx]
  rw [hloc.iteratedFDerivWithin_eq (hloc.eq_of_nhdsWithin hz)]
  exact hst.2 t ht

end TailEquationAndEnergy

section GlobalBounds

variable {E H M W' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- Global uniform `k`-th jet bound on ALL of `closedStrip` from smooth readout bounds on both
ends (`atTop` and `atBot`), using compactness of the middle strip `[-R, R] × [0, 1]`. -/
theorem exists_globalClosedStrip_jetBound_of_twoEndBounds
    {u : Point → M} (hu : ContMDiffOn Iₚ I ∞ u closedStrip)
    {ι : M → W'} (hι : ContMDiff I 𝓘(ℝ, W') ∞ ι) (k : ℕ)
    {B_pos R_pos B_neg R_neg : ℝ} (_hBpos : 0 ≤ B_pos) (_hBneg : 0 ≤ B_neg)
    (hpos : ∀ s t : ℝ, t ∈ Width → R_pos ≤ s →
      ‖iteratedFDerivWithin ℝ k (ι ∘ u) closedStrip (s, t)‖ ≤ B_pos)
    (hneg : ∀ s t : ℝ, t ∈ Width → s ≤ -R_neg →
      ‖iteratedFDerivWithin ℝ k (ι ∘ u) closedStrip (s, t)‖ ≤ B_neg) :
    ∃ B ≥ (0 : ℝ), ∀ w ∈ closedStrip,
      ‖iteratedFDerivWithin ℝ k (ι ∘ u) closedStrip w‖ ≤ B := by
  let f := ι ∘ u
  have hf : ContDiffOn ℝ ∞ f closedStrip :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hu)
  have hU : UniqueDiffOn ℝ closedStrip := by
    rw [closedStrip_eq_S]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hcont : ContinuousOn (fun w ↦ ‖iteratedFDerivWithin ℝ k f closedStrip w‖) closedStrip :=
    (hf.continuousOn_iteratedFDerivWithin (by simp) hU).norm
  let R := max (max R_pos R_neg) 0
  let K : Set Point := Icc (-R) R ×ˢ Width
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKsub : K ⊆ closedStrip := fun _ hw ↦ hw.2
  obtain ⟨B_mid, hBmid⟩ := (hK.image_of_continuousOn (hcont.mono hKsub)).bddAbove
  let B := max (max B_pos B_neg) (max B_mid 0)
  refine ⟨B, (le_max_right B_mid 0).trans (le_max_right _ _), fun w hw ↦ ?_⟩
  by_cases h1 : R_pos ≤ w.1
  · exact (hpos w.1 w.2 hw h1).trans ((le_max_left _ _).trans (le_max_left _ _))
  · by_cases h2 : w.1 ≤ -R_neg
    · exact (hneg w.1 w.2 hw h2).trans ((le_max_right _ _).trans (le_max_left _ _))
    · have hwK : w ∈ K := by
        refine ⟨⟨?_, ?_⟩, hw⟩
        · have hlt : -R_neg < w.1 := lt_of_not_ge h2
          have hR2 : R_neg ≤ R := (le_max_right R_pos R_neg).trans (le_max_left _ _)
          linarith
        · have hlt : w.1 < R_pos := lt_of_not_ge h1
          have hR1 : R_pos ≤ R := (le_max_left R_pos R_neg).trans (le_max_left _ _)
          linarith
      have hm : ‖iteratedFDerivWithin ℝ k f closedStrip w‖ ≤ B_mid :=
        hBmid (mem_image_of_mem _ hwK)
      exact hm.trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Global uniform `k`-th jet bound on ALL of `closedStrip` from exponential decay toward smooth
time-only end paths `c_pos, c_neg : ℝ → W'` at both ends. In particular, `k = 1` supplies the
global geometric first-jet bound `hB` required by finite-feature continuation sections. -/
theorem exists_globalClosedStrip_jetBound_of_twoEndExpDecay
    {u : Point → M} (hu : ContMDiffOn Iₚ I ∞ u closedStrip)
    {ι : M → W'} (hι : ContMDiff I 𝓘(ℝ, W') ∞ ι) (k : ℕ)
    {c_pos c_neg : ℝ → W'} (hc_pos : ContDiffOn ℝ ∞ c_pos Width) (hc_neg : ContDiffOn ℝ ∞ c_neg Width)
    {rate_pos rate_neg C_pos C_neg R_pos R_neg : ℝ}
    (hrp : 0 ≤ rate_pos) (hrn : 0 ≤ rate_neg) (hCp : 0 ≤ C_pos) (hCn : 0 ≤ C_neg)
    (hpos : ∀ s t : ℝ, t ∈ Width → R_pos ≤ s →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (u z) - c_pos z.2) closedStrip (s, t)‖ ≤
        C_pos * Real.exp (-rate_pos * |s|))
    (hneg : ∀ s t : ℝ, t ∈ Width → s ≤ -R_neg →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (u z) - c_neg z.2) closedStrip (s, t)‖ ≤
        C_neg * Real.exp (-rate_neg * |s|)) :
    ∃ B ≥ (0 : ℝ), ∀ w ∈ closedStrip,
      ‖iteratedFDerivWithin ℝ k (ι ∘ u) closedStrip w‖ ≤ B := by
  have hU : UniqueDiffOn ℝ closedStrip := by
    rw [closedStrip_eq_S]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hf : ContDiffOn ℝ ∞ (ι ∘ u) closedStrip :=
    contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hu)
  have hbound_c (c : ℝ → W') (hc : ContDiffOn ℝ ∞ c Width) :
      ∃ M ≥ (0 : ℝ), ∀ s t : ℝ, t ∈ Width →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ c z.2) closedStrip (s, t)‖ ≤ M := by
    have hcomp : ContDiffOn ℝ ∞ (fun z : Point ↦ c z.2) closedStrip :=
      hc.comp contDiffOn_snd (fun _ hz ↦ hz)
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ c z.2) closedStrip (0, t)‖) Width :=
      (hcomp.continuousOn_iteratedFDerivWithin (by simp) hU).norm.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ht)
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
    refine ⟨max M₀ 0, le_max_right _ _, fun s t ht ↦ ?_⟩
    have hshift : iteratedFDerivWithin ℝ k (fun z : Point ↦ c z.2) closedStrip (s, t) =
        iteratedFDerivWithin ℝ k (fun z : Point ↦ c z.2) closedStrip (0, t) := by
      have hset : (fun z : Point ↦ (s, (0 : ℝ)) + z) ⁻¹' closedStrip = closedStrip := by
        ext z; simp [closedStrip]
      have hfun : (fun z : Point ↦ c z.2) = (fun z : Point ↦ c z.2) ∘ (fun z : Point ↦ (s, (0 : ℝ)) + z) := by
        funext z; simp
      have h1 := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) k ((s, (0 : ℝ)) : Point) ((0, t) : Point)
        (f := fun z : Point ↦ c z.2) (s := closedStrip)
      have htr : ((s, (0 : ℝ)) : Point) +ᵥ closedStrip = closedStrip := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa [closedStrip] using hw
        · intro hz; exact ⟨(z.1 - s, z.2), hz, by ext <;> simp⟩
      rw [htr] at h1
      have h2 : (s, (0 : ℝ)) + (0, t) = (s, t) := by ext <;> simp
      rw [h2] at h1
      rw [← h1]
      exact congrArg (fun g : Point → W' ↦ iteratedFDerivWithin ℝ k g closedStrip (0, t)) hfun.symm
    rw [hshift]
    exact (hM₀ (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  obtain ⟨Mp, hMp, hbp⟩ := hbound_c c_pos hc_pos
  obtain ⟨Mn, hMn, hbn⟩ := hbound_c c_neg hc_neg
  have hcomp_p : ContDiffOn ℝ ∞ (fun z : Point ↦ c_pos z.2) closedStrip :=
    hc_pos.comp contDiffOn_snd (fun _ hz ↦ hz)
  have hcomp_n : ContDiffOn ℝ ∞ (fun z : Point ↦ c_neg z.2) closedStrip :=
    hc_neg.comp contDiffOn_snd (fun _ hz ↦ hz)
  refine exists_globalClosedStrip_jetBound_of_twoEndBounds hu hι k
    (B_pos := C_pos + Mp) (R_pos := R_pos) (B_neg := C_neg + Mn) (R_neg := R_neg)
    (add_nonneg hCp hMp) (add_nonneg hCn hMn) ?_ ?_
  · intro s t ht hs
    have hsplit : (ι ∘ u) = (fun z : Point ↦ ι (u z) - c_pos z.2) + (fun z : Point ↦ c_pos z.2) := by
      funext z; simp
    have hst : (s, t) ∈ closedStrip := ht
    have hadd := iteratedFDerivWithin_add_apply (f := fun z : Point ↦ ι (u z) - c_pos z.2)
      (g := fun z : Point ↦ c_pos z.2) (i := k)
      ((hf.sub hcomp_p).of_le (by simp) |>.contDiffWithinAt hst)
      (hcomp_p.of_le (by simp) |>.contDiffWithinAt hst) hU hst
    rw [hsplit, hadd]
    have hexp : Real.exp (-rate_pos * |s|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrp) (abs_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add
      ((hpos s t ht hs).trans (by nlinarith)) (hbp s t ht))
  · intro s t ht hs
    have hsplit : (ι ∘ u) = (fun z : Point ↦ ι (u z) - c_neg z.2) + (fun z : Point ↦ c_neg z.2) := by
      funext z; simp
    have hst : (s, t) ∈ closedStrip := ht
    have hadd := iteratedFDerivWithin_add_apply (f := fun z : Point ↦ ι (u z) - c_neg z.2)
      (g := fun z : Point ↦ c_neg z.2) (i := k)
      ((hf.sub hcomp_n).of_le (by simp) |>.contDiffWithinAt hst)
      (hcomp_n.of_le (by simp) |>.contDiffWithinAt hst) hU hst
    rw [hsplit, hadd]
    have hexp : Real.exp (-rate_neg * |s|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrn) (abs_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add
      ((hneg s t ht hs).trans (by nlinarith)) (hbn s t ht))

/-- Specialization of `exists_globalClosedStrip_jetBound_of_twoEndExpDecay` to `k = 1`, giving the
exact global geometric first-jet bound `∀ w ∈ closedStrip, ‖fderivWithin ℝ (ι ∘ u) closedStrip w‖ ≤ B`. -/
theorem exists_globalClosedStrip_firstJetBound_of_twoEndExpDecay
    {u : Point → M} (hu : ContMDiffOn Iₚ I ∞ u closedStrip)
    {ι : M → W'} (hι : ContMDiff I 𝓘(ℝ, W') ∞ ι)
    {c_pos c_neg : ℝ → W'} (hc_pos : ContDiffOn ℝ ∞ c_pos Width) (hc_neg : ContDiffOn ℝ ∞ c_neg Width)
    {rate_pos rate_neg C_pos C_neg R_pos R_neg : ℝ}
    (hrp : 0 ≤ rate_pos) (hrn : 0 ≤ rate_neg) (hCp : 0 ≤ C_pos) (hCn : 0 ≤ C_neg)
    (hpos : ∀ s t : ℝ, t ∈ Width → R_pos ≤ s →
      ‖iteratedFDerivWithin ℝ 1 (fun z : Point ↦ ι (u z) - c_pos z.2) closedStrip (s, t)‖ ≤
        C_pos * Real.exp (-rate_pos * |s|))
    (hneg : ∀ s t : ℝ, t ∈ Width → s ≤ -R_neg →
      ‖iteratedFDerivWithin ℝ 1 (fun z : Point ↦ ι (u z) - c_neg z.2) closedStrip (s, t)‖ ≤
        C_neg * Real.exp (-rate_neg * |s|)) :
    ∃ B ≥ (0 : ℝ), ∀ w ∈ closedStrip,
      ‖fderivWithin ℝ (ι ∘ u) closedStrip w‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_globalClosedStrip_jetBound_of_twoEndExpDecay hu hι 1
    hc_pos hc_neg hrp hrn hCp hCn hpos hneg
  have hU : UniqueDiffOn ℝ closedStrip := by
    rw [closedStrip_eq_S]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  refine ⟨B, hB, fun w hw ↦ ?_⟩
  rw [← norm_iteratedFDerivWithin_one (ι ∘ u) (hU w hw)]
  exact hbound w hw

end GlobalBounds

end JainFirst.Unconditional.ContinuationEndJets
