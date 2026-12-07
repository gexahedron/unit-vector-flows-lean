module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactTailRealization
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TailSliceWidth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityNonnegative
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.HamiltonianImageStripData
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.StripCompactnessRescaling

/-! Compact autonomous strips have shrinking transverse slices in their
literal final-time Hamiltonian frame. The compact target supplies a uniform
Lipschitz bound for the actual time-one flow maps. No altered Hamiltonian or
differentiability of a hypothetical compactified strip is used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology NNReal

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Floer.V4 EquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4096

variable {E : Type} [Fintype E]

local notation "Dt" => Dart E
local notation "X" => (Dt → UnitSphere)
local notation "Y" => (Dt → Vec3)
local notation "IX" => sphereProductModel Dt
local notation "Ω" => sphereProductForm Dt
local notation "hΩ" => sphereProductForm_isSymplectic Dt
local notation "ι" => sphereProductInclusion Dt
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => (Dt → EuclideanSpace ℝ (Fin 2))

/-- Compactness gives a single Lipschitz constant for the complete actual
family of maps flowing from time t to time one. The local smooth extension
is by the genuine sphere normalization in the same ambient coordinates. -/
theorem compact_final_flow_uniform_lipschitz (P : StripData Ω) :
    ∃ B : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith B (chordFlow P t 1) := by
  let U : Set (ℝ × Y) := univ ×ˢ (sphereProductAmbientOpen Dt : Set Y)
  let K : Set (ℝ × Y) := Icc (0 : ℝ) 1 ×ˢ range ι
  let F : ℝ × Y → Y := fun q ↦ ι (chordFlow P q.1 1 (sphereProductNormalize Dt q.2))
  have hU : IsOpen U := isOpen_univ.prod (sphereProductAmbientOpen Dt).isOpen
  have hK : IsCompact K := isCompact_Icc.prod
    (isCompact_range (sphereProductInclusion_contMDiff Dt).continuous)
  have hKU : K ⊆ U := by
    rintro ⟨t,y⟩ ⟨ht,x,rfl⟩
    exact ⟨mem_univ _,sphereProductInclusion_mem_ambientOpen Dt x⟩
  have hN : ContMDiffOn 𝓘(ℝ, ℝ × Y) IX ∞
      (sphereProductNormalize Dt ∘ Prod.snd) U :=
    (contMDiffOn_sphereProductNormalize Dt).comp
      contDiff_snd.contMDiff.contMDiffOn (fun _ hz ↦ hz.2)
  have hS : ContMDiff 𝓘(ℝ, ℝ × Y) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun q : ℝ × Y ↦ (q.1, (1 : ℝ))) := by
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
    exact (contDiff_fst.prodMk contDiff_const).contMDiff
  have hF : ContDiffOn ℝ 1 F U := contMDiffOn_iff_contDiffOn.1
    (((sphereProductInclusion_contMDiff Dt).comp_contMDiffOn
      ((chordFlow_contMDiff P (hΩ).isNondegenerate).comp_contMDiffOn
        (hS.contMDiffOn.prodMk hN))).of_le (by simp))
  have hloc : LocallyLipschitzOn K F := by
    intro q hq
    obtain ⟨B,V,hV,hLip⟩ := ((hF q (hKU hq)).contDiffAt
      (hU.mem_nhds (hKU hq))).exists_lipschitzOnWith
    exact ⟨B,V,nhdsWithin_le_nhds hV,hLip⟩
  obtain ⟨B,hB⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨B,fun t ht ↦ LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  have hx : (t,ι x) ∈ K := ⟨ht,mem_range_self x⟩
  have hy : (t,ι y) ∈ K := ⟨ht,mem_range_self y⟩
  have hLip := hB.dist_le_mul (t,ι x) hx (t,ι y) hy
  have he : Isometry ι := sphereProductInclusion_isometry Dt
  simpa only [F,sphereProductNormalize_inclusion,he.dist_eq,Prod.dist_eq,
    dist_self,max_eq_right dist_nonneg] using hLip

/-- A horizontal Lipschitz bound of the original physical limit transfers
with one factor to the literal final-time lift, at the same transverse time
and on exactly the original far windows. -/
theorem compact_gauged_horizontal_tail_lipschitz
    (P : StripData Ω) (v : ℂ → X) {B R ρ : ℝ} (hB : 0 ≤ B)
    (hPhysical : ∀ s a : ℝ, R ≤ |s| → |a-s| ≤ ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (realRead v (a,t)) (realRead v (s,t)) ≤ B * |a-s|) :
    ∃ B' ≥ (0 : ℝ), ∀ s a : ℝ, R ≤ |s| → |a-s| ≤ ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (realRead (compactTailFinalGauge P v) (a,t))
        (realRead (compactTailFinalGauge P v) (s,t)) ≤ B' * |a-s| := by
  obtain ⟨C,hC⟩ := compact_final_flow_uniform_lipschitz P
  refine ⟨(C : ℝ)*B,mul_nonneg C.coe_nonneg hB,?_⟩
  intro s a hs ha t ht
  change dist (chordFlow P t 1 (realRead v (a,t))) (chordFlow P t 1 (realRead v (s,t))) ≤ _
  exact ((hC t ht).dist_le_mul _ _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hPhysical s a hs ha t ht) C.coe_nonneg)

/-- Combine the unchanged physical horizontal bound with integrable
transverse energy and the gauged slice coercivity inequality. This produces
exactly the hypothesis expected by compact native tail realization. -/
theorem compact_gauged_tail_width_of_slices
    (P : StripData Ω) (v : ℂ → X) {B C R ρ : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hρ : 0 < ρ)
    (hPhysical : ∀ s a : ℝ, R ≤ |s| → |a-s| ≤ ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (realRead v (a,t)) (realRead v (s,t)) ≤ B * |a-s|)
    {e : ℝ × ℝ → ℝ} (hE : IntegrableOn e closedStrip)
    (hne : ∀ z ∈ closedStrip, 0 ≤ e z)
    (hSlice : ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (realRead (compactTailFinalGauge P v) (s,t))
        (realRead (compactTailFinalGauge P v) (s,0)) ^ 2 ≤
        C * (∫ τ in Icc (0 : ℝ) 1, e (s,τ))) :
    CompactTailGaugedWidth P v := by
  obtain ⟨B',hB',hG⟩ := compact_gauged_horizontal_tail_lipschitz P v hB hPhysical
  have hw := tail_slice_width_of_slice_energy_radius (transverse_slice_energy_integrable hE)
    (transverse_slice_energy_nonneg hne) hC hB' hρ hG hSlice
  intro ε hε
  obtain ⟨R',hR'⟩ := hw ε hε
  refine ⟨R',fun s hs t ht ↦ ?_⟩
  simpa only [realRead,comp_apply,equivRealProdCLM_symm_eq_stripPoint,zero_smul,add_zero] using
    hR' s hs t ht

section RawCovariance

variable (P : StripData (sphereProductForm (Dart E))) {v : ℂ → Dart E → UnitSphere}
  (hv : ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ v complexStrip)

local notation "f" => realRead (compactTailFinalGauge P v)
local notation "p" => realRead v
local notation "A" => chordFinalFrameData P hΩ

include hv

/-- The actual inverse flow carries both gauged derivatives to the
physical longitudinal and Hamiltonian-corrected transverse derivatives.
This identity is on maps, prior to any end compactification. -/
theorem compact_final_gauge_raw_derivatives {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    let e := chordFinalFrameTransport (I := IX) P (hΩ).isNondegenerate (f q) q.2
    (mfderiv IR IX p q (1,0) : T) = e (mfderiv IR IX f q (1,0)) ∧
    (mfderiv IR IX p q (0,1) : T) - (chordVectorField P q.2 (p q) : T) =
      e (mfderiv IR IX f q (0,1)) := by
  let w := fun z : ℝ × ℝ ↦ chordFlow P 1 z.2 (f z)
  have heq : w = p := by
    funext z
    change chordFlow P 1 z.2 (chordFlow P z.2 1 (p z)) = p z
    rw [chordFlow_trans P (hΩ).isNondegenerate,chordFlow_self]
  have hSm : ContMDiffOn IR IX ∞ f closedStrip := (compactTailFinalGauge_smooth P hΩ hv).comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hn : closedStrip ∈ 𝓝 q := mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hfm : MDifferentiableAt IR IX f q := (hSm.contMDiffAt hn).mdifferentiableAt (by simp)
  have hτ : HasMFDerivAt IR 𝓘(ℝ) Prod.snd q (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd
  have hD := (hasMFDerivAt_timeDependentFlowOf_comp
    (chordVectorField_complete P (hΩ).isNondegenerate) ((chordVectorField_smooth P (hΩ).isNondegenerate).of_le (by simp))
    hτ hfm.hasMFDerivAt 1).mfderiv
  have hd (a : TangentSpace IR q) :
      (mfderiv IR IX p q a : T) =
        Add.add (α := T)
          (mfderiv IX IX (chordFlow P 1 q.2) (f q) (mfderiv IR IX f q a))
          ((show ℝ × ℝ from a).2 • (chordVectorField P q.2 (p q) : T)) := by
    have he := DFunLike.congr_fun hD a
    change (mfderiv IR IX w q a : T) =
      Add.add (α := T)
        (mfderiv IX IX (chordFlow P 1 q.2) (f q) (mfderiv IR IX f q a))
        ((show ℝ × ℝ from a).2 • (chordVectorField P q.2 (w q) : T)) at he
    rwa [heq] at he
  constructor
  · rw [chordFinalFrameTransport_apply]
    let a : T := mfderiv IX IX (chordFlow P 1 q.2) (f q) (mfderiv IR IX f q (1,0))
    let x : T := chordVectorField P q.2 (p q)
    have hh := hd (1,0)
    change (mfderiv IR IX p q (1,0) : T) = a + (0 : ℝ) • x at hh
    rwa [zero_smul,add_zero] at hh
  · rw [chordFinalFrameTransport_apply]
    let a : T := mfderiv IX IX (chordFlow P 1 q.2) (f q) (mfderiv IR IX f q (0,1))
    let x : T := chordVectorField P q.2 (p q)
    let b : T := mfderiv IR IX p q (0,1)
    have hh := hd (0,1)
    change b = a + (1 : ℝ) • x at hh
    change b - x = a
    rw [hh,one_smul,add_sub_cancel_right]

/-- At every interior point the original physical density is exactly the
gauged zero-H density; the endpoint equation is covariant by the same
actual symplectic differential. Neither fact assumes a realized strip. -/
theorem compact_final_gauge_raw_covariance {q : ℝ × ℝ} (hq : q ∈ openStrip) :
    (FloerEquationAt P v q ↔ FloerEquationAt A (compactTailFinalGauge P v) q) ∧
    continuationLimitDensity (ContinuationData.ofStripData P) p q =
      continuationLimitDensity (ContinuationData.ofStripData A) f q := by
  let e := chordFinalFrameTransport (I := IX) P (hΩ).isNondegenerate (f q) q.2
  have hp : chordFlow P 1 q.2 (f q) = p q := by
    change chordFlow P 1 q.2 (chordFlow P q.2 1 (p q)) = p q
    rw [chordFlow_trans P (hΩ).isNondegenerate,chordFlow_self]
  let a := mfderiv IR IX f q (1,0)
  let b := mfderiv IR IX f q (0,1)
  have ⟨hs,ht⟩ := compact_final_gauge_raw_derivatives P hv hq
  have hz : (fun x ↦ (chordFinalFrameData P hΩ).hamiltonian (q.2,x)) = fun _ ↦ (0 : ℝ) := rfl
  change (mfderiv IR IX p q (1,0) : T) = e a at hs
  change (mfderiv IR IX p q (0,1) : T) - (chordVectorField P q.2 (p q) : T) = e b at ht
  let J : T →L[ℝ] T := P.complexStructure.tangentEndomorphism
    (q.2,chordFlow P 1 q.2 (f q))
  have hJ : (P.complexStructure.tangentEndomorphism (q.2,p q) (e b) : T) = J (e b) :=
    congrArg (fun y : X ↦ (P.complexStructure.tangentEndomorphism (q.2,y) (e b) : T)) hp.symm
  have hpEq : FloerEquationAt P v q ↔ Add.add (α := T) (e a) (J (e b)) = 0 := by
    unfold FloerEquationAt
    change (mfderiv IR IX p q (1,0) : T) +
      P.complexStructure.tangentEndomorphism (q.2,p q)
        ((mfderiv IR IX p q (0,1) : T) - (chordVectorField P q.2 (p q) : T)) = 0 ↔ _
    rw [hs,ht]
    exact Iff.of_eq (congrArg (fun c : T ↦ Add.add (α := T) (e a) c = 0) hJ)
  have hpDensity : continuationLimitDensity (ContinuationData.ofStripData P) p q =
      (sphereProductForm Dt).eval₂ (chordFlow P 1 q.2 (f q)) (e a) (e b) := by
    rw [continuationLimitDensity_eq_native]
    change (sphereProductForm Dt).eval₂ (p q) (mfderiv IR IX p q (1,0))
      ((mfderiv IR IX p q (0,1) : T) - (chordVectorField P q.2 (p q) : T)) = _
    rw [hs,ht]
    exact congrArg (fun y : X ↦ (sphereProductForm Dt).eval₂ y (e a) (e b)) hp.symm
  constructor
  · rw [hpEq]
    unfold FloerEquationAt
    rw [hz,SmoothTwoForm.hamiltonianVectorField_const]
    change _ ↔ a + (chordFinalFrameFamily P (hΩ).isNondegenerate).tangentEndomorphism (q.2,f q) (b - 0) = 0
    rw [sub_zero,chordFinalFrameFamily_apply]
    change _ ↔ a + e.symm (J (e b)) = 0
    constructor
    · intro he
      apply e.injective
      rw [map_add,e.apply_symm_apply,map_zero]
      exact he
    · intro he
      have hh := congrArg e he
      rwa [map_add,e.apply_symm_apply,map_zero] at hh
  · rw [hpDensity,continuationLimitDensity_eq_native]
    change _ = (sphereProductForm Dt).eval₂ (f q) a
      (b - (sphereProductForm Dt).hamiltonianVectorField
        (fun x ↦ (chordFinalFrameData P hΩ).hamiltonian (q.2,x)) (f q))
    rw [hz,SmoothTwoForm.hamiltonianVectorField_const]
    change _ = (sphereProductForm Dt).eval₂ (f q) a (b - 0)
    rw [sub_zero]
    exact chordFinalFrameTransport_area P hΩ _ _ a b

private theorem compact_final_gauge_raw_cr {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (hEq : FloerEquationAt P v q) :
    mfderiv IR IX f q (0,1) =
      (chordFinalFrameData P hΩ).complexStructure.tangentEndomorphism (q.2,f q)
        (mfderiv IR IX f q (1,0)) := by
  let Q := chordFinalFrameData P hΩ
  have hh := (compact_final_gauge_raw_covariance P hv hq).1.mp hEq
  unfold FloerEquationAt at hh
  have hz : (fun x ↦ Q.hamiltonian (q.2,x)) = fun _ ↦ (0 : ℝ) := rfl
  change (mfderiv IR IX f q (1,0) : T) + Q.complexStructure.tangentEndomorphism (q.2,f q)
    (mfderiv IR IX f q (0,1) -
      (sphereProductForm Dt).hamiltonianVectorField (fun x ↦ Q.hamiltonian (q.2,x)) (f q)) = 0 at hh
  rw [hz,SmoothTwoForm.hamiltonianVectorField_const] at hh
  change (mfderiv IR IX f q (1,0) : T) + Q.complexStructure.tangentEndomorphism (q.2,f q)
    (mfderiv IR IX f q (0,1) - 0) = 0 at hh
  rw [sub_zero] at hh
  have hds := eq_neg_of_add_eq_zero_left hh
  change _ = Q.complexStructure.tangentEndomorphism (q.2,f q) _
  rw [hds,map_neg,ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]

omit hv in
/-- The gauged native density on the source interior (zero on the null
source edges), so no arbitrary outward extension determines its value. -/
def compactGaugedEnergyDensity : ℝ × ℝ → ℝ :=
  openStrip.indicator (continuationLimitDensity (ContinuationData.ofStripData A) f)

/-- The gauged density is integrable and nonnegative from original finite
physical energy and the true native autonomous equation. -/
theorem compact_final_gauge_raw_energy
    (hEq : ∀ q ∈ openStrip, FloerEquationAt P v q)
    (hInt : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P) p) closedStrip) :
    (∀ q ∈ openStrip, FloerEquationAt A (compactTailFinalGauge P v) q) ∧
    IntegrableOn (compactGaugedEnergyDensity P (v := v)) closedStrip ∧
    (∀ q ∈ closedStrip, 0 ≤ compactGaugedEnergyDensity P (v := v) q) := by
  let d := continuationLimitDensity (ContinuationData.ofStripData P) p
  have he : compactGaugedEnergyDensity P (v := v) = openStrip.indicator d := by
    funext q
    unfold compactGaugedEnergyDensity
    by_cases hq : q ∈ openStrip
    · simp only [indicator_of_mem hq]
      exact (compact_final_gauge_raw_covariance P hv hq).2.symm
    · simp only [indicator_of_notMem hq]
  refine ⟨fun q hq ↦ (compact_final_gauge_raw_covariance P hv hq).1.mp (hEq q hq),?_,?_⟩
  · rw [he]
    exact hInt.indicator (isOpen_Ioo.preimage continuous_snd).measurableSet
  · intro q _
    rw [he]
    by_cases hq : q ∈ openStrip
    · rw [indicator_of_mem hq]
      exact limiting_continuation_density_nonneg_of_equation
        (D := ContinuationData.ofStripData P) (hEq q hq)
    · rw [indicator_of_notMem hq]

/-- From the physical endpoint limit, its true original finite energy and
horizontal persistence, a gauged vertical coercivity inequality gives the
exact width required by metric compactification. Fubini discards only an
exceptional null set of longitudinal slices. -/
theorem compact_gauged_tail_width_of_native_vertical
    (hEq : ∀ q ∈ openStrip, FloerEquationAt P v q)
    (hInt : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P) p) closedStrip)
    {B C R ρ : ℝ} (hB : 0 ≤ B) (hC : 0 < C) (hρ : 0 < ρ)
    (hPhysical : ∀ s a : ℝ, R ≤ |s| → |a-s| ≤ ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (p (a,t)) (p (s,t)) ≤ B * |a-s|)
    (hVert : ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖fderivWithin ℝ (ι ∘ f) closedStrip (s,t) (0,1)‖ ^ 2 ≤
        C * compactGaugedEnergyDensity P (v := v) (s,t)) :
    CompactTailGaugedWidth P v := by
  obtain ⟨_,hEnergy,hpos⟩ := compact_final_gauge_raw_energy P hv hEq hInt
  let density := compactGaugedEnergyDensity P (v := v)
  have hS : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [closedStrip]
  have hProd : Integrable density ((volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    change Integrable density (volume.restrict closedStrip) at hEnergy
    rwa [hS,Measure.volume_eq_prod,← Measure.prod_restrict,Measure.restrict_univ] at hEnergy
  have hfMd : ContMDiffOn IR IX ∞ f closedStrip := (compactTailFinalGauge_smooth P hΩ hv).comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hf : ContDiffOn ℝ 1 (ι ∘ f) closedStrip := contMDiffOn_iff_contDiffOn.1
    (((sphereProductInclusion_contMDiff Dt).comp_contMDiffOn hfMd).of_le (by simp))
  obtain ⟨B',hB',hG⟩ := compact_gauged_horizontal_tail_lipschitz P v hB hPhysical
  have hw := tail_slice_width_of_vertical_density_ae (sphereProductInclusion_isometry Dt)
    hf hEnergy hpos hProd.prod_right_ae hC hB' hρ hG hVert
  intro ε hε
  obtain ⟨R',hR'⟩ := hw ε hε
  refine ⟨R',fun s hs t ht ↦ ?_⟩
  simpa only [realRead,comp_apply,equivRealProdCLM_symm_eq_stripPoint,zero_smul,add_zero] using
    hR' s hs t ht

/-- Exact shrinking of the final-gauged compact profile follows from the
original equation, finite physical energy and the physical far-window
horizontal estimate. There is no separate gauged estimate hypothesis. -/
theorem compact_gauged_tail_width_of_native
    (hEq : ∀ q ∈ openStrip, FloerEquationAt P v q)
    (hInt : IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P) p) closedStrip)
    {B R ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hPhysical : ∀ s a : ℝ, R ≤ |s| → |a-s| ≤ ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (p (a,t)) (p (s,t)) ≤ B * |a-s|) :
    CompactTailGaugedWidth P v := by
  let Q := chordFinalFrameData P hΩ
  have hfMd : ContMDiffOn IR IX ∞ f closedStrip := (compactTailFinalGauge_smooth P hΩ hv).comp
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffOn (fun _ hz ↦ hz)
  have hCR (q : ℝ × ℝ) (hq : q ∈ openStrip) :
      mfderiv IR IX f q (0,1) = Q.complexStructure.tangentEndomorphism (q.2,f q)
        (mfderiv IR IX f q (1,0)) :=
    compact_final_gauge_raw_cr P hv hq (hEq q hq)
  obtain ⟨C,hC,hVert⟩ := exists_compact_zeroH_vertical_density_bound Q
    (sphereProductInclusion_contMDiff Dt) (isCompact_univ : IsCompact (univ : Set X)) (fun _ _ ↦ rfl)
  apply compact_gauged_tail_width_of_native_vertical P hv hEq hInt hB hC hρ hPhysical
  intro s _ t ht
  have hq : (s,t) ∈ openStrip := ht
  rw [compactGaugedEnergyDensity,indicator_of_mem hq]
  exact hVert f hfMd (fun _ _ ↦ mem_univ _) hCR (s,t) hq

end RawCovariance

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_flow_uniform_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_flow_uniform_lipschitz

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_horizontal_tail_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_horizontal_tail_lipschitz

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_tail_width_of_slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_tail_width_of_slices

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_gauge_raw_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_gauge_raw_derivatives

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_gauge_raw_covariance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_gauge_raw_covariance

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_gauge_raw_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_final_gauge_raw_energy

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_tail_width_of_native_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_tail_width_of_native_vertical

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_tail_width_of_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.compact_gauged_tail_width_of_native
