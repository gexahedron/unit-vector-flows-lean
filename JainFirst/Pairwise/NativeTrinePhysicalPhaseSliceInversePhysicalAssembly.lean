module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalKernel
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalColumns
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlicedAlgebra
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhaseBound
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseMiddleWitness
import all JainFirst.Pairwise.TrineHeightGluingLocalModels

/-! The exact original trine physical sliced inverse, with the original
two phases, literal centres, common retained growing weight, and a
uniform bound, first at each retained branch. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => ℝ × ℝ
local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem augmented_of_rescaled_phase_invertible
    {X' Y' H' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup H'] [NormedSpace ℝ H'] [CompleteSpace H']
    (D' : X' →L[ℝ] Y') (Λ : X' →L[ℝ] H') {a : ℝ} (ha : a ≠ 0)
    (h : (D'.prod (a • Λ)).IsInvertible) : (D'.prod Λ).IsInvertible := by
  let A := D'.prod Λ
  have hh : Bijective A := by
    constructor
    · intro x y he
      have hd : D' x = D' y := congrArg Prod.fst he
      have hΛ : Λ x = Λ y := congrArg Prod.snd he
      apply h.injective
      change (D' x, a • Λ x) = (D' y, a • Λ y)
      exact Prod.ext hd (congrArg (fun z : H' ↦ a • z) hΛ)
    · intro x
      obtain ⟨v,hv⟩ := h.surjective (x.1, a • x.2)
      have hd : D' v = x.1 := congrArg Prod.fst hv
      have hv' : a • Λ v = a • x.2 := congrArg Prod.snd hv
      have hv'' := congrArg (fun z : H' ↦ a⁻¹ • z) hv'
      refine ⟨v,?_⟩
      change (D' v, Λ v) = x
      apply Prod.ext hd
      change Λ v = x.2
      simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using hv''
  refine ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hh.1)
    (LinearMap.range_eq_top.mpr hh.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (S₀ : TrineHeightIsolatedPairSplice L R)
  (I : TrineHeightGluingInverseFamily L R S₀.chart S₀.planes)
  (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)
  (Φ : TrinePhysicalTwoPhaseSlices I S hδ)

local notation "ψ" => S₀.chart
local notation "B" => S₀.planes
local notation "eL" => I.left_alignment
local notation "eR" => I.right_alignment
local notation "Packet" => TrineGluingNonlinearTubeData
  L.component R.component ψ B eL eR I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius
local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube eL eR B
local notation "X" => fun ℓ : ℝ ↦ StripW1p δ (Planes ℓ) 4
local notation "phaseL" => fun ℓ : ℝ ↦ Φ.left.test.sourceFunctional (planes := Planes ℓ) hδ ℓ eL
local notation "phaseR" => fun ℓ : ℝ ↦ Φ.right.test.sourceFunctional (planes := Planes ℓ) hδ (-ℓ) eR

/-- This is the kernel of the two literal physical covectors on the
old complete source, without making a different slice or smaller tube. -/
def retainedInversePhysicalSlice (ℓ : ℝ) : Submodule ℝ (X ℓ) :=
  (phaseL ℓ).ker ⊓ (phaseR ℓ).ker

/-- Exact per-branch quantitative slice theorem. The middle certificate is
the one retained by the original before-datum selector; the conclusion
keeps the existing phase objects and every admissible original packet. -/
theorem exists_trinePhysicalSliceInverse_on_retainedBranch
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hL : L.directional_radius = δ) (hR : R.directional_radius = δ)
    (hMid : RetainedTrineMiddleInvertible L R S₀) :
    ∃ M > (0 : ℝ), ∃ T : ℝ, Φ.neck ≤ T ∧ ∀ ℓ ≥ T, ∀ C : Packet ℓ,
      let Dδ := stripJetOperator δ (Planes ℓ) 4 C.coefficient
      ∃ Q : Y →L[ℝ] X ℓ, Dδ.comp Q = ContinuousLinearMap.id ℝ Y ∧
        Q.range = retainedInversePhysicalSlice L R S₀ I S hδ Φ ℓ ∧
        InjOn Dδ (retainedInversePhysicalSlice L R S₀ I S hδ Φ ℓ : Set (X ℓ)) ∧
        (Dδ.prod ((phaseL ℓ).prod (phaseR ℓ))).IsInvertible ∧
        FiniteDimensional ℝ Dδ.ker ∧ Module.finrank ℝ Dδ.ker = 2 ∧ ‖Q‖ ≤ M := by
  classical
  obtain ⟨K,hK,hPatches⟩ := exists_retainedPhaseInverse_patches L R ψ B I
    ε hε hπ hH hRound hδ S₀.center_mem S₀.centered
  obtain ⟨Q₀,hQ₀⟩ := exists_retainedPhaseInverse_threeLocalRights L R ψ B hδ hL hR hMid
  obtain ⟨B₀,hB₀,hLB⟩ := Φ.left.test.exists_uniform_neckScaled_source_bound δ hδ eL
  obtain ⟨B₁,hB₁,hRB⟩ := Φ.right.test.exists_uniform_neckScaled_source_bound δ hδ eR
  obtain ⟨R₀,hR₀,hSupp₀⟩ := exists_phaseTest_longitudinal_radius Φ.left.test
  obtain ⟨R₁,hR₁,hSupp₁⟩ := exists_phaseTest_longitudinal_radius Φ.right.test
  let Rc := max R₀ R₁
  let Bc := B₀ + B₁
  let m := (∫ z, |componentPhaseDensity L Φ.left z| ∂ν) +
      (∫ z, |componentPhaseDensity R Φ.right z| ∂ν)
  have hm : 0 ≤ m := add_nonneg
    (integral_nonneg (fun _ ↦ abs_nonneg _)) (integral_nonneg (fun _ ↦ abs_nonneg _))
  have hα₀ : |-δ| ≤ δ := by rw [abs_neg, abs_of_nonneg hδ]
  have hα₁ : |δ| ≤ δ := by rw [abs_of_nonneg hδ]
  let o := ‖directionalOrbit L (-δ) hα₀‖ + ‖directionalOrbit R δ hα₁‖
  let C₀ := (Real.exp |δ| * (1 + |δ|)) * K * o
  let C₁ := Real.exp |δ| * o
  let M₀ := I.inverse_bound
  have hM₀ : 0 < M₀ := I.inverse_bound_pos
  let c₀ := K * ∑ i : Fin 3, ‖Q₀ i‖
  let c₁ := Bc * (M₀ * C₁)
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁,Bc,C₁,o]; positivity
  let t := 1 + c₀ + c₁
  have ht : 0 < t := by dsimp [t]; positivity
  let η := (8*t)⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hηT : t * η = 1/8 := by dsimp [η]; field_simp [ht.ne']
  have hη₀ : c₀ * η ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by dsimp [t]; linarith : c₀ ≤ t) hη.le).trans_eq hηT
  have hη₁ : c₁ * η ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by dsimp [t]; linarith : c₁ ≤ t) hη.le).trans_eq hηT
  have hη₁' : η ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_right (by dsimp [t]; linarith : 1 ≤ t) hη.le).trans_eq hηT
    linarith
  let M := (1 + (2 * (C₀ + M₀ * C₁)) * Bc) * M₀
  have hBc : 0 ≤ Bc := add_nonneg hB₀.le hB₁.le
  have ho : 0 ≤ o := by dsimp [o]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((hPatches η hη).and (I.eventual_inverse.and
      (eventually_ge_atTop (max (2 * Rc) (4 * δ * m)))))
  refine ⟨M,hM,max Φ.neck T,le_max_left _ _,fun ℓ hℓ C ↦ ?_⟩
  have hh := hT ℓ ((le_max_right _ _).trans hℓ)
  obtain ⟨⟨hℓ₀,hWp⟩,⟨_,hBase⟩,hWindow⟩ := hh
  have hℓ' : 0 < ℓ := by linarith
  obtain ⟨W⟩ := hWp C
  obtain ⟨Q,hQ,hQBound⟩ := hBase C
  let Dδ := stripJetOperator δ (Planes ℓ) 4 C.coefficient
  have hDQ : Dδ.comp Q = ContinuousLinearMap.id ℝ Y := by
    rw [C.tube.spatialLinearization_eq_centreJetOperator] at hQ
    exact hQ
  have hSmallCut : (∑ i : Fin 3, K * (‖Q₀ i‖ * η)) ≤ 1/2 := by
    have he : (∑ i : Fin 3, K * (‖Q₀ i‖ * η)) = c₀ * η := by
      dsimp [c₀]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      ring
    rw [he]
    exact hη₀.trans (by norm_num)
  obtain ⟨hFin,hDim⟩ := finite_finrank_ker_retainedPhaseInverse_physical L R ψ B I
    C W hδ hη.le hL hR hMid Q₀ hQ₀ hSmallCut
  obtain ⟨U,hU,hDU,hPhase⟩ := exists_retainedPhaseInverse_physicalColumns L R ψ B I
    C W Φ.left Φ.right hδ hℓ' hη.le hα₀ hα₁ (le_max_left _ _ |>.trans hWindow)
    (fun z hz ↦ (hSupp₀ z hz).trans (le_max_left _ _))
    (fun z hz ↦ (hSupp₁ z hz).trans (le_max_right _ _))
  let a := Real.exp (δ * ℓ)
  let Λ : X ℓ →L[ℝ] Point := (phaseL ℓ).prod (phaseR ℓ)
  let Λ' : X ℓ →L[ℝ] Point := (a • phaseL ℓ).prod (a • phaseR ℓ)
  have hΛ' : Λ' = a • Λ := ContinuousLinearMap.ext fun _ ↦ rfl
  have ha : a ≠ 0 := (Real.exp_pos _).ne'
  have hΛker : Λ'.ker = retainedInversePhysicalSlice L R S₀ I S hδ Φ ℓ := by
    ext x
    change ((a * phaseL ℓ x, a * phaseR ℓ x) = (0,0)) ↔
      (phaseL ℓ x = 0 ∧ phaseR ℓ x = 0)
    simp only [Prod.mk.injEq, mul_eq_zero, ha, false_or]
  have hΛ : ‖Λ'‖ ≤ Bc := by
    apply ContinuousLinearMap.opNorm_le_bound _ hBc
    intro x
    change max ‖(a • phaseL ℓ) x‖ ‖(a • phaseR ℓ) x‖ ≤ _
    have h₀ : ‖a • phaseL ℓ‖ ≤ B₀ := by
      simpa only [abs_of_pos hℓ'] using hLB ℓ (Planes ℓ)
    have h₁ : ‖a • phaseR ℓ‖ ≤ B₁ := by
      simpa only [abs_neg,abs_of_pos hℓ'] using hRB (-ℓ) (Planes ℓ)
    exact max_le
      (((a • phaseL ℓ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h₀.trans (le_add_of_nonneg_right hB₁.le)) (norm_nonneg _)))
      (((a • phaseR ℓ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h₁.trans (le_add_of_nonneg_left hB₀.le)) (norm_nonneg _)))
  have hErr : ‖Λ'.comp U - ContinuousLinearMap.id ℝ Point‖ ≤ 1/4 := by
    refine hPhase.trans ?_
    have ht' : 4 * δ * m ≤ ℓ := (le_max_right _ _).trans hWindow
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hℓ').mpr (by linarith)
  have hDU' : ‖Dδ.comp U‖ ≤ C₁ * η := hDU.trans_eq (by dsimp [C₁, o]; ring)
  have hS : ‖Λ'.comp U - ContinuousLinearMap.id ℝ Point‖ +
      ‖Λ'‖ * (‖Q‖ * ‖Dδ.comp U‖) ≤ 1/2 := by
    have hh' : ‖Λ'‖ * (‖Q‖ * ‖Dδ.comp U‖) ≤ c₁ * η := by
      calc
        _ ≤ Bc * (M₀ * (C₁ * η)) := by gcongr
        _ = _ := by dsimp [c₁]; ring
    exact (add_le_add hErr (hh'.trans hη₁)).trans (by norm_num)
  let : CompleteSpace (X ℓ) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨V,hV,hVr,hInj,hAug,hDimEq,hM'⟩ :=
    exists_quantitative_physicalSliceInverse Dδ Q Λ' U hDQ hFin hDim hS
  have hAug' : (Dδ.prod Λ).IsInvertible :=
    augmented_of_rescaled_phase_invertible Dδ Λ ha (hΛ' ▸ hAug)
  have hVBound : ‖V‖ ≤ M := by
    refine hM'.trans ?_
    have hDU'' : ‖Dδ.comp U‖ ≤ C₁ :=
      hDU'.trans (mul_le_of_le_one_right hC₁ hη₁')
    dsimp [M]
    gcongr
  exact ⟨V,hV,hVr.trans hΛker,hΛker ▸ hInj,hAug',hFin,hDimEq,hVBound⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
