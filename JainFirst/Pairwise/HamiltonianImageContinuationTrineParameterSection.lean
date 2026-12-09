module

public import JainFirst.Pairwise.HamiltonianImageContinuationTrineParameterColumns
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# An exact native joint state and Hamiltonian parameter chart

For the fixed trine/equator pair, the true weighted nonlinear state chart
also realizes every finite supported family of continuation Hamiltonians.
The derivative at its central zero is exactly the original frozen state
operator plus the actual geometric Hamiltonian columns. This is a local
chart theorem, not a regularity or continuation-invariance theorem.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 JainFirst.Analysis NativeInterface.V2 Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 150000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Feat" => TrineContinuationSpatialJets
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ρ" => Complex.equivRealProdCLM

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Feat := FiniteDimensional.proper ℝ Feat
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : ContinuationData trineProductForm} {input output : C(ChordInterval, TrineProduct)}
  (u : ContinuationStrip D (fun _ ↦ globalTrine) (fun _ ↦ globalEquators) input output)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "χ" => trineSpatialResidualFeatureMap u.map T
local notation "G" => trineContinuationSpatialPrincipal u.map D
local notation "F" => trineContinuationSpatialZeroth u.map D

variable {δ : ℝ}
local notation "Target" => StripLp (E := Fibre) 4

variable (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)))
  (background : Point →ᵇ Feat) (U : Set Feat)
  (hdom : U ×ˢ ball (0 : Fibre) S.radius ⊆
    trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain u.map)

def trineContinuationColumn_field (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)) 4) : Point →ᵇ (Feat × Fibre) :=
  fiberFeatureBackground (V := Fibre) background + fiberFeatureReader (Z := Feat) S.fullBoundedValue b

variable {R : ℝ} {W : Set ℂ} (K : ContinuationHamiltonianOver I₃ TrineProduct W)

include hdom in
/-- The actual weighted parameter direction throughout the completed chart. -/
def trineContinuationWeightedColumn (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)) 4) : Target :=
  continuationWindowColumn δ R (trineContinuationSpatialColumnFeature u.map D K.val)
    (U ×ˢ ball 0 S.radius)
    ((contDiffOn_trineContinuationSpatialColumnFeature u.map D K.val).mono hdom).continuousOn
    (trineContinuationColumn_field u T S background b)

include hdom in
theorem contDiffOn_trineContinuationWeightedColumn
    (hU : IsOpen U) (hBg : background ∈ boundedCompositionDomain U) :
    ContDiffOn ℝ ∞ (trineContinuationWeightedColumn u T S background U hdom (R := R) K) S.region := by
  have hc := contDiffOn_continuationWindowColumn (V := Feat × Fibre) (Y := Fibre) δ R
    (hU.prod isOpen_ball) ((contDiffOn_trineContinuationSpatialColumnFeature u.map D K.val).mono hdom)
  have hc' : ContDiff ℝ ∞ (trineContinuationColumn_field u T S background) :=
    contDiff_const.add (fiberFeatureReader (Z := Feat) S.fullBoundedValue).contDiff
  exact hc.comp hc'.contDiffOn (fun _ hb ↦ S.spatialFeatures_mem_domain background U hBg hb)

include hdom in
/-- The coordinate column realizes the actual weighted native variation on
every displaced map in the original region, in its very same tangent frame. -/
theorem trineContinuationWeightedColumn_ae
    {P Q : StripData trineProductForm} (hR : 0 ≤ R)
    (hP : D.ExactOnStripData P (Iic (-R))) (hQ : D.ExactOnStripData Q (Ici R))
    (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R)
    (hBg : background ∈ boundedCompositionDomain U)
    (hB : ∀ w ∈ closedStrip, background w = trineContinuationSpatialJetAt u T R w)
    (hTube : S.compactTube = trineSpatialCompactTube u.map T)
    {b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)) 4} (hb : b ∈ S.region) :
    trineContinuationWeightedColumn u T S background U hdom (R := R) K b =ᵐ[μStrip] fun w ↦
      Real.exp (δ * |w.1|) • S.frame b w (continuationHamiltonianDirection D (S.map b) K.val w) := by
  let p := trineContinuationColumn_field u T S background b
  let c := trineContinuationSpatialColumnFeature u.map D K.val
  have hp := S.spatialFeatures_mem_domain background U hBg hb
  have ha := continuationWindowColumn_ae δ R c (U ×ˢ ball 0 S.radius)
    ((contDiffOn_trineContinuationSpatialColumnFeature u.map D K.val).mono hdom).continuousOn (x := p) hp
  have hOn : ∀ᵐ w ∂μStrip, w ∈ openStrip := ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [ha, hOn] with w h hw
  change continuationWindowColumn δ R c (U ×ˢ ball 0 S.radius) _ p w = _
  rw [h]
  have hwc : w ∈ closedStrip := Ioo_subset_Icc_self hw
  by_cases hw₁ : w.1 ∈ Icc (-R) R
  · have hwWin : w ∈ continuationWeightWindow R := ⟨hw₁,hwc⟩
    rw [Set.indicator_of_mem hwWin]
    let x := S.value b ⟨w, hwc⟩
    have hx : x ∈ ball (0 : Fibre) S.radius := S.value_ball hb _
    have he : p w = (trineContinuationSpatialJetAt u T R w,x) := by
      change (fiberFeatureBackground (V := Fibre) background + fiberFeatureReader (Z := Feat) S.fullBoundedValue b) w = _
      rw [fiberFeatures_apply, hB w hwc, S.fullBoundedValue_apply,
        show closedStripValuePoint w = ⟨w, hwc⟩ from Subtype.ext (closedStripValuePoint_coe hwc)]
    have hq : (χ w,x) ∈ trineSpatialResidualDomain u.map := by
      have hh := hdom (hp (subset_closure (mem_range_self w)))
      change p w ∈ trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain u.map at hh
      rw [he] at hh
      exact hh
    let V (a : TrineProduct) : Fibre :=
      D.complexStructure.tangentEndomorphism (w,a)
        (trineProductForm.hamiltonianVectorField (fun z ↦ K.val (w,z)) a)
    have hV : (continuationHamiltonianDirection D (S.map b) K.val w : Fibre) = V (S.tube (w,x)) :=
      congrArg V (S.stripMap_eq_tube hb hwc)
    change Real.exp (δ * |w.1|) • c (p w) =
      Real.exp (δ * |w.1|) • (S.frame b w : Fibre ≃L[ℝ] Fibre)
        (continuationHamiltonianDirection D (S.map b) K.val w)
    rw [he, hV, S.frame_eq_tubeFrame hb hwc]
    exact congrArg (Real.exp (δ * |w.1|) • ·)
      (trineContinuationSpatialColumnFeature_eq_native u T S hTube hR hP hQ K hW w hwc x hx hq)
  · have hout : w ∉ ρ '' W := by
      rintro ⟨z,hz,rfl⟩
      exact hw₁ (hW z hz)
    have hn : w ∉ continuationWeightWindow R := fun hh ↦ hw₁ hh.1
    rw [Set.indicator_of_notMem hn,
      continuationHamiltonianDirection_zero_off_window D (S.map b) K hout, map_zero, zero_smul, smul_zero]

variable (δ) (R) {n : ℕ} (Kfam : Fin n → ContinuationHamiltonianOver I₃ TrineProduct W)

/-- Realization by one fixed native chart of the whole jointly smooth finite
family. The exact original boundary geometry and all end faces persist. -/
def TrineContinuationParameterSectionOn : Prop :=
  ∃ background : Point →ᵇ Feat,
  ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)),
  ∃ U : Set Feat, ∃ hU : IsOpen U,
  ∃ hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : Fibre) S.radius),
  ∃ hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : Fibre) S.radius),
  ∃ hdom : U ×ˢ ball (0 : Fibre) S.radius ⊆ trineContinuationSpatialPrimary ⁻¹' trineSpatialResidualDomain u.map,
    (∀ w ∈ closedStrip, background w = trineContinuationSpatialJetAt u T R w) ∧
    background ∈ boundedCompositionDomain U ∧
    S.compactTube = trineSpatialCompactTube u.map T ∧ S.map 0 = u.map ∧
    (∀ b t, S.map b (chordStart,t) = u.map (chordStart,t) ∧
      S.map b (chordFinish,t) = u.map (chordFinish,t)) ∧
    (∀ b ∈ S.region, ∀ (side : Bool) (s : ℝ)
      (v : TangentSpace I₃ (stripMap (S.map b) (s, if side then 1 else 0))),
      S.frame b (s, if side then 1 else 0) v ∈ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)) side s ↔
        (trineArcBrane side).TangentAt (stripMap (S.map b) (s, if side then 1 else 0)) v) ∧
    (∃ C > (0 : ℝ), ∀ b ∈ S.region, ∀ w ∈ closedStrip,
      ∀ v : TangentSpace I₃ (stripMap (S.map b) w),
        ‖S.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I₃ (stripMap (S.map b) w) v‖ ≤ C * ‖S.frame b w v‖) ∧
    let Ψ := S.spatialSection background U hU G F hG hF
    let L := S.spatialLinearization background U hU G F hG hF
    let cols := fun i ↦ trineContinuationWeightedColumn u T S background U hdom (R := R) (Kfam i)
    let Ψfam := continuationStateFamily Ψ cols
    ContDiffOn ℝ ∞ Ψfam (S.region ×ˢ (univ : Set (Fin n → ℝ))) ∧
    HasFDerivAt Ψfam (continuationStateFamilyLinearization L cols) (0,0) ∧
    (∀ b ∈ S.core, ∀ a : Fin n → ℝ,
      ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap (S.map b)) closedStrip ∧
      Ψfam (b,a) =ᵐ[μStrip] fun w ↦ Real.exp (δ * |w.1|) • S.frame b w
        (continuationNativeResidual (D.perturbHamiltonian (finiteHamiltonianCombination Kfam a).val 1) (S.map b) w)) ∧
    (∀ b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)) 4, L b =ᵐ[μStrip] fun w ↦
      (b.val w).2.1 + G (background w, 0) (b.val w).2.2 +
        fderiv ℝ (fun x : Fibre ↦ F (background w, x)) 0 (b.val w).1) ∧
    (∀ i, cols i 0 =ᵐ[μStrip] fun w ↦ Real.exp (δ * |w.1|) •
      S.frame 0 w (continuationHamiltonianDirection D (S.map 0) (Kfam i).val w))

/-- The jointly nonlinear, genuinely supported parameter chart and its full
differential at the native zero. Only the original finite first-jet budget
is needed for the state features. -/
theorem exists_trineContinuation_nativeParameterSection
    {P Q : StripData trineProductForm} (hR : 0 ≤ R)
    (hP : D.ExactOnStripData P (Iic (-R))) (hQ : D.ExactOnStripData Q (Ici R))
    (hδ : 0 ≤ δ) {B : ℝ} (hB : ∀ w ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip w‖ ≤ B)
    (hW : ∀ z ∈ W, (ρ z).1 ∈ Icc (-R) R) :
    TrineContinuationParameterSectionOn u T δ R Kfam := by
  obtain ⟨background,S,U,hU,hG,hF,hBgFormula,hBg,hdom,hTube,hMap,hEnd,hPlanes,hNorm,hΨ,hL,hFormula,hLin⟩ :=
    exists_trineContinuation_nativeSpatialSection u T hR hP hQ δ hδ hB
  let Ψ := S.spatialSection background U hU G F hG hF
  let cols := fun i ↦ trineContinuationWeightedColumn u T S background U hdom (R := R) (Kfam i)
  have hs (i : Fin n) : ContDiffOn ℝ ∞ (cols i) S.region :=
    contDiffOn_trineContinuationWeightedColumn u T S background U hdom (Kfam i) hU hBg
  have hd (i : Fin n) : DifferentiableAt ℝ (cols i) 0 :=
    ((hs i 0 S.zero_mem_region).contDiffAt (S.region_isOpen.mem_nhds S.zero_mem_region)).differentiableAt (by simp)
  have he (b : StripW1p δ (trineSpatialPlanes u.map T (trineSpatialContinuationEdges u)) 4) (hb : b ∈ S.region) (i : Fin n) : cols i b =ᵐ[μStrip] fun w ↦
      Real.exp (δ * |w.1|) • S.frame b w (continuationHamiltonianDirection D (S.map b) (Kfam i).val w) :=
    trineContinuationWeightedColumn_ae u T S background U hdom (Kfam i) hR hP hQ hW hBg hBgFormula hTube hb
  refine ⟨background,S,U,hU,hG,hF,hdom,hBgFormula,hBg,hTube,hMap,hEnd,hPlanes,hNorm,
    contDiffOn_continuationStateFamily hΨ hs, hasFDerivAt_continuationStateFamily hL hd, ?_,hLin,
    he 0 S.zero_mem_region⟩
  intro b hb a
  obtain ⟨hSmooth,hNative⟩ := hFormula b hb
  refine ⟨hSmooth, ?_⟩
  have ha (i : Fin n) : (⇑(a i • cols i b)) =ᵐ[μStrip] fun w ↦
      a i • (Real.exp (δ * |w.1|) • S.frame b w (continuationHamiltonianDirection D (S.map b) (Kfam i).val w)) :=
    (Lp.coeFn_smul _ _).trans ((he b (S.core_subset_region hb) i).mono fun _ he' ↦ congrArg (a i • ·) he')
  filter_upwards [Lp.coeFn_add (Ψ b) (∑ i, a i • cols i b),
    Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ a i • cols i b), hNative, eventually_all.2 ha] with w h₁ h₂ h₃ h₄
  change (Ψ b + ∑ i, a i • cols i b) w = _
  rw [h₁, Pi.add_apply, h₂, h₃, continuationNativeResidual_finiteHamiltonianCombination,
    map_add, smul_add, map_sum, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [h₄ i, map_smul, smul_comm (a i) (Real.exp (δ * |w.1|))]

end JainFirst.Pairwise.TrineAmbient
