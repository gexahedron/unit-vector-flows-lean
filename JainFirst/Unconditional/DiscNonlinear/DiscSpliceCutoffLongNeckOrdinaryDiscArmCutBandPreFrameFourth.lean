module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmCutBandDisplacement
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckCutBandConformalMass

/-! The cutoff derivative and the nodal-subtracted old disc value give a
small pre-frame fourth-power estimate in the original conformal measure.
No full-fibre frame bound, matching of completed node evaluations, or
inverse is asserted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue PlateauChoice TrineFace
open ConformalRetainedDiscSection (DiscSpliceScalarCut)
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight DiscRightInverse
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
set_option quotPrecheck false in
local notation "markOne" => (⟨1, by simp [Floer.closedDisc]⟩ : Floer.closedDisc)

/-- The literal cutoff derivative can be nonzero only between the two
regularized level sets. No assumption on the physical radial lower bound. -/
private theorem oldDiscPreFrame_cutDerivative_band
    (upper : Bool) (node ε ℓ : ℝ) (hε : 0 < ε) (hℓ : 0 < ℓ)
    (cD : DiscSpliceScalarCut)
    (hD : cD.cutoff = longNeckInteriorCutoff upper node ε ℓ)
    {p : Point} (hp : fderiv ℝ cD.cutoff p ≠ 0) :
    Real.exp (-2 * ℓ) ≤ radialRadius ε (sideCoordinate upper node p) ∧
      radialRadius ε (sideCoordinate upper node p) ≤ Real.exp (-ℓ) := by
  let ρ (z : Point) := radialRadius ε (sideCoordinate upper node z)
  have hc : Continuous ρ :=
    (contDiff_radialRadius hε).continuous.comp (sideCoordinate_contDiff upper node).continuous
  constructor
  · by_contra! h
    have hh : ∀ᶠ z in 𝓝 p, ρ z < Real.exp (-2 * ℓ) :=
      (isOpen_lt hc continuous_const).mem_nhds h
    have hEq : cD.cutoff =ᶠ[𝓝 p] (fun _ : Point ↦ (1 : ℝ)) :=
      hh.mono fun z hz ↦ by
        rw [hD,longNeckInteriorCutoff,
          longNeckExteriorCutoff_zero upper node hε hℓ hz.le,sub_zero]
    exact hp (hEq.fderiv_eq.trans (fderiv_const_apply (1 : ℝ)))
  · by_contra! h
    have hh : ∀ᶠ z in 𝓝 p, Real.exp (-ℓ) < ρ z :=
      (isOpen_lt continuous_const hc).mem_nhds h
    have hEq : cD.cutoff =ᶠ[𝓝 p] (fun _ : Point ↦ (0 : ℝ)) :=
      hh.mono fun z hz ↦ by
        rw [hD,longNeckInteriorCutoff,
          longNeckExteriorCutoff_one upper node hε hℓ hz.le,sub_self]
    exact hp (hEq.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

variable (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
set_option quotPrecheck false in
local notation "side" => c.2.1

variable (d : DiscFaceChart
  (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
  (μL := ordinaryFaceMaslov G φ s c.2.1)
  (p₀ := sideChordPoint c.1 c.2.1)
  (faceBrane G φ s c.2.1) (potentialProductStructure (Dart E))
  (c.2.2 : OrdinaryFaceFibre G φ P s c.1 c.2.1) (4 : ℝ≥0∞))

/-- The measured fourth power of the exact old reader's nodal-subtracted
scalar cutoff-gradient majorant. The end weight remains at the fixed
physical node. This estimate is before the actual disc fibre transport
and actual target principal; the old disc value at 1 is not identified
here with a completed common node lift. -/
theorem exists_ordinaryMarkedDiscArmReader_cutBand_preFrame_fourth
    (f : DiscAutomorphism) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (node ℓ : ℝ), Real.log 32 ≤ ℓ →
      let ε := Real.exp (-3 * ℓ)
      let q := ordinaryMarkedDiscArmSource s c f node ε
      ∀ (hq : MapsTo q Floer.closedStrip Floer.closedDisc),
        (∀ x : ℝ, q (x,if side then 0 else 1) = 1) →
        ∀ (cO cD : DiscSpliceScalarCut),
          cO.cutoff = longNeckExteriorCutoff side node ε ℓ →
          cD.cutoff = longNeckInteriorCutoff side node ε ℓ →
          ∀ (R : RealCompactDiscW1p (p := 4) d.planes →L[ℝ] C(Floer.closedDisc,Fibre)),
            ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) R →
            ∀ v : d.source,
              let Δ : Point → ℝ := fun p ↦ if hp : p ∈ Floer.closedStrip then
                ‖R v.val ⟨q p,hq hp⟩ - R v.val markOne‖ else 0
              let a := faceSourceFactor side node ε
              let e (p : Point) := Real.exp (δ * |p.1|)
              let K := (C / ℓ) * Real.exp (δ * (|node| + 1/8)) *
                Real.exp (-ℓ / 2) * ‖v‖
              (∫⁻ p in Floer.openStrip,
                ENNReal.ofReal ((e p * (a p * ‖fderiv ℝ cD.cutoff p‖) * Δ p) ^ 4)
                ∂faceConformalMeasure side node ε) ≤
                ENNReal.ofReal (K ^ 4) * ENNReal.ofReal (4 * Real.pi * ℓ + 16) := by
  obtain ⟨C,hC,hReader⟩ := exists_ordinaryMarkedDiscArmReader_cutBand_displacement s c d f
  obtain ⟨B,hB,hDer⟩ := exists_longNeckCutoff_derivative_bound
  refine ⟨2 * B * C,by positivity,?_⟩
  intro node ℓ hLen
  dsimp only
  intro hq hOpp cO cD hO hD R hR v
  let ε := Real.exp (-3 * ℓ)
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let ρ (p : Point) := radialRadius ε (sideCoordinate side node p)
  let T : Set Point := Floer.openStrip ∩ {p | Real.exp (-2 * ℓ) ≤ ρ p ∧ ρ p ≤ Real.exp (-ℓ)}
  let μ := faceConformalMeasure side node ε
  let a := faceSourceFactor side node ε
  let e (p : Point) := Real.exp (δ * |p.1|)
  let Δ : Point → ℝ := fun p ↦ if hp : p ∈ Floer.closedStrip then
    ‖R v.val ⟨q p,hq hp⟩ - R v.val markOne‖ else 0
  let A (p : Point) := e p * (a p * ‖fderiv ℝ cD.cutoff p‖) * Δ p
  let K := ((2 * B * C) / ℓ) * Real.exp (δ * (|node| + 1/8)) * Real.exp (-ℓ / 2) * ‖v‖
  change (∫⁻ p in Floer.openStrip, ENNReal.ofReal (A p ^ 4) ∂μ) ≤
    ENNReal.ofReal (K ^ 4) * ENNReal.ofReal (4 * Real.pi * ℓ + 16)
  have hε : 0 < ε := Real.exp_pos _
  have hℓ : 0 < ℓ := (Real.log_pos (by norm_num : (1 : ℝ) < 32)).trans_le hLen
  have hh : Real.exp (-ℓ) ≤ 1 / 8 := calc
    _ ≤ Real.exp (-Real.log 32) := Real.exp_le_exp.mpr (neg_le_neg hLen)
    _ = 1 / 32 := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0 : ℝ) < 32),one_div]
    _ ≤ _ := by norm_num
  have hOpen : MeasurableSet Floer.openStrip :=
    (isOpen_Ioo.preimage continuous_snd : IsOpen Floer.openStrip).measurableSet
  have hMajor : ∀ p ∈ Floer.openStrip, ENNReal.ofReal (A p ^ 4) ≤
      T.indicator (fun _ : Point ↦ ENNReal.ofReal (K ^ 4)) p := by
    intro p hp
    by_cases h0 : fderiv ℝ cD.cutoff p = 0
    · have hA : A p = 0 := by simp only [A,h0,norm_zero,mul_zero,zero_mul]
      rw [hA,zero_pow (by decide : (4 : ℕ) ≠ 0),ENNReal.ofReal_zero]
      exact zero_le
    · have hp₀ : p ∈ Floer.closedStrip := Ioo_subset_Icc_self hp
      have hb := oldDiscPreFrame_cutDerivative_band side node ε ℓ hε hℓ cD hD h0
      have hpT : p ∈ T := ⟨hp,hb⟩
      rw [indicator_of_mem hpT]
      have hRho : 0 < ρ p := radialRadius_pos hε _
      have hRad : ‖sideCoordinate side node p‖ ≤ ρ p := by
        apply (sq_le_sq₀ (norm_nonneg _) hRho.le).1
        change ‖sideCoordinate side node p‖ ^ 2 ≤
          radialRadius ε (sideCoordinate side node p) ^ 2
        rw [radialRadius_sq]
        linarith only [sq_nonneg ε]
      have hCore : ‖sideCoordinate side node p‖ ≤ 1 / 8 := hRad.trans (hb.2.trans hh)
      have ha : a p ≤ ρ p := scaleFactor_core_le_radius hε hCore
      have hD₁ : ‖fderiv ℝ cD.cutoff p‖ ≤ (2 * B / ℓ) * (ρ p)⁻¹ := by
        rw [hD,norm_longNeckInteriorCutoff_fderiv side node hε]
        exact hDer side node ε ℓ hε hℓ p
      have hD₂ : a p * ‖fderiv ℝ cD.cutoff p‖ ≤ 2 * B / ℓ := calc
        _ ≤ ρ p * ‖fderiv ℝ cD.cutoff p‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ ≤ ρ p * ((2 * B / ℓ) * (ρ p)⁻¹) := mul_le_mul_of_nonneg_left hD₁ hRho.le
        _ = _ := by field_simp [hRho.ne']
      have he : e p ≤ Real.exp (δ * (|node| + 1/8)) := by
        have hDist := (abs_longitudinal_le_norm_sideCoordinate side node p).trans hCore
        have hSum := abs_add_le (p.1-node) node
        rw [sub_add_cancel] at hSum
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hδ)
      have hSupp : p ∈ tsupport (fderiv ℝ cD.cutoff) := subset_closure h0
      have hΔ : Δ p ≤ C * Real.exp (-ℓ / 2) * ‖v‖ := by
        simpa only [Δ,dite_eq_left hp₀] using
          hReader node ℓ hLen hq hOpp cO cD hO hD R hR v p hp₀ (Or.inl hSupp)
      have hΔ₀ : 0 ≤ Δ p := by simp only [Δ,dite_eq_left hp₀,norm_nonneg]
      have ha₀ : 0 ≤ a p := (faceSourceFactor_pos side node hε p).le
      have hA₀ : 0 ≤ A p := mul_nonneg
        (mul_nonneg (Real.exp_pos _).le (mul_nonneg ha₀ (norm_nonneg _))) hΔ₀
      have hAK : A p ≤ K := calc
        _ ≤ (Real.exp (δ * (|node| + 1/8)) * (2 * B / ℓ)) *
            (C * Real.exp (-ℓ / 2) * ‖v‖) :=
          mul_le_mul (mul_le_mul he hD₂ (mul_nonneg ha₀ (norm_nonneg _)) (Real.exp_pos _).le)
            hΔ hΔ₀ (by positivity)
        _ = _ := by simp only [K,div_eq_mul_inv]; ring
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hA₀ hAK 4)
  have hMass : μ T ≤ ENNReal.ofReal (4 * Real.pi * ℓ + 16) :=
    canonicalLongNeckCutBand_conformal_mass_le side node ℓ hLen
  calc
    _ ≤ ∫⁻ p in Floer.openStrip, T.indicator (fun _ : Point ↦ ENNReal.ofReal (K ^ 4)) p ∂μ :=
      setLIntegral_mono' hOpen hMajor
    _ ≤ ∫⁻ p, T.indicator (fun _ : Point ↦ ENNReal.ofReal (K ^ 4)) p ∂μ :=
      setLIntegral_le_lintegral _ _
    _ ≤ ENNReal.ofReal (K ^ 4) * μ T := lintegral_indicator_const_le T _
    _ ≤ _ := mul_le_mul_right hMass _

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_cutBand_preFrame_fourth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArmReader_cutBand_preFrame_fourth
