module

public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Pairwise.TrineSpatialCompactTubeChart
public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.StationaryStripFrameBounds
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Pairwise.TrineHeightGluingComponents
public import JainFirst.Pairwise.TrineSpatialCompactTubeChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Unconditional.TrineCoherentCorrections.Regional

set_option Elab.async false

/-! Exact product norm for the physical inclusion derivative in the original
trine tuple model. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Ambient" => Fin 3 → Vec3
local notation "Fibre" => TrineArcFibre

/-- The physical inclusion differential reads the original (l^∞) norm,
including at chart changes of the three sphere factors. -/
theorem norm_trine_original_inclusion_derivative (x : TrineProduct)
    (v : TangentSpace I₃ x) :
    ‖mvfderiv I₃ trineSpatialInclusion x v‖ =
      ‖tangentSpaceCastModel I₃ x v‖ := by
  have h : mfderiv I₃ Iπ toPi x v = trineSpatialFibreEquiv (show Fibre from v) :=
    by rw [toPi_derivative]; funext i; fin_cases i <;> rfl
  have hd := mfderiv_comp_apply x
    ((sphereProductInclusion_contMDiff (Fin 3)).mdifferentiableAt (by simp))
    (contMDiff_toPi.mdifferentiableAt (by simp)) v
  have he := congrArg
    (fun w : TangentSpace 𝓘(ℝ,Ambient) (trineSpatialInclusion x) ↦ tangentSpaceCastModel 𝓘(ℝ,Ambient) _ w) hd
  change mvfderiv I₃ trineSpatialInclusion x v =
    mvfderiv Iπ (sphereProductInclusion (Fin 3)) (toPi x) (mfderiv I₃ Iπ toPi x v) at he
  rw [he]
  rw [norm_mvfderiv_sphereProductInclusion]
  let N (a : Fin 3 → EuclideanSpace ℝ (Fin 2)) := ‖a‖
  change N (mfderiv I₃ Iπ toPi x v) = ‖tangentSpaceCastModel I₃ x v‖
  exact (congrArg N h).trans (norm_trineSpatialFibreEquiv (show Fibre from v))

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.norm_trine_original_inclusion_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.norm_trine_original_inclusion_derivative


/-! Bounds for the two actual frame directions on a compact closed-source
region, via the literal derivative of the physical ambient inclusion. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Ambient" => Fin 3 → Vec3
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "ι" => trineSpatialInclusion
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
  (T : SpatialStripTube I₃ (M := TrineProduct) δ planes)
  {b : StripW1p δ planes 4} (hb : b ∈ T.region)

include hb in
/-- The compact finite-source bound applies to the original fibre frame
and its inverse even when the corrected coordinate is nonzero. -/
theorem trine_original_frame_compact_norm
    {K : Set Point} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ C > 0, ∀ z ∈ K, ∀ v : TangentSpace I₃ (stripMap (T.map b) z),
      ‖T.frame b z v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (T.map b) z) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap (T.map b) z) v‖ ≤ C * ‖T.frame b z v‖ := by
  classical
  let ξ : Point → Fibre := T.fullBoundedValue b
  let X := S ×ˢ ball (0 : Fibre) T.radius
  let F : Point × Fibre → Ambient := ι ∘ T.tube
  let J (z : Point) := (fderivWithin ℝ F X (z,ξ z)).comp
    (ContinuousLinearMap.inr ℝ Point Fibre)
  have hS : UniqueDiffOn ℝ S := by
    rw [show S = (univ : Set ℝ) ×ˢ Icc 0 1 by ext z; simp]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hX : UniqueDiffOn ℝ X := hS.prod isOpen_ball.uniqueDiffOn
  have hF : ContDiffOn ℝ ∞ F X :=
    contMDiffOn_iff_contDiffOn.mp (contMDiff_trineSpatialInclusion.comp_contMDiffOn T.tube_smooth)
  have hBall (z : Point) : ξ z ∈ ball 0 T.radius := by
    have h := hb
    rw [T.region_eq_fullBoundedValue_preimage] at h
    exact mem_ball_zero_iff.2 ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans_lt
      (mem_ball_zero_iff.1 h))
  have hArg : MapsTo (fun z : Point ↦ (z,ξ z)) K X := fun z hz ↦ ⟨hKS hz,hBall z⟩
  have hJ : ContinuousOn J K := ((hF.continuousOn_fderivWithin hX (by simp)).comp
      (continuous_id.prodMk (T.fullBoundedValue b).continuous).continuousOn hArg).clm_comp
      continuousOn_const
  have hE (z : Point) (hz : z ∈ K) (v : Fibre) :
      J z v = mfderiv I₃ Iₐ ι (T.tube (z,ξ z)) ((T.tube_frame z (ξ z) (hBall z)).symm v) := by
    let j (x : Fibre) := (z,x)
    have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ Point Fibre) (ξ z) :=
      (hasFDerivAt_const z _).prodMk (hasFDerivAt_id _)
    have hArg' : MapsTo j (ball 0 T.radius) X := fun _ hx ↦ ⟨hKS hz,hx⟩
    have hD₁ := ((hF.differentiableOn (by simp) _ (hArg hz)).hasFDerivWithinAt.comp
      (ξ z) hj.hasFDerivWithinAt hArg').hasFDerivAt (isOpen_ball.mem_nhds (hBall z))
    have hHold : MDifferentiableAt 𝓘(ℝ,Fibre) I₃ (T.tube ∘ j) (ξ z) := by
      have h := T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn hArg'
      exact ((h _ (hBall z)).contMDiffAt (isOpen_ball.mem_nhds (hBall z))).mdifferentiableAt (by simp)
    have hD₂ := ((contMDiff_trineSpatialInclusion.mdifferentiableAt (by simp)
      (x := T.tube (z,ξ z))).hasMFDerivAt.comp (ξ z) hHold.hasMFDerivAt).hasFDerivAt
    calc
      J z v = mfderiv I₃ Iₐ ι (T.tube (z,ξ z))
          (mfderiv 𝓘(ℝ,Fibre) I₃ (fun x ↦ T.tube (z,x)) (ξ z) v) :=
        DFunLike.congr_fun (hD₁.unique hD₂) v
      _ = _ := congrArg (fun w : TangentSpace I₃ (T.tube (z,ξ z)) ↦
        (show Ambient from mfderiv I₃ Iₐ ι (T.tube (z,ξ z)) w))
        (T.tube_frame_symm z (ξ z) (hBall z) v).symm
  have hinj (z : Point) (hz : z ∈ K) : Injective (J z) := by
    intro v w h
    apply (T.tube_frame z (ξ z) (hBall z)).symm.injective
    apply trineSpatialInclusion_derivative_injective (T.tube (z,ξ z))
    simpa only [hE z hz] using h
  obtain ⟨C,hC,hBound⟩ := exists_norm_bounds_of_compact_injective_family hK J hJ hinj
  refine ⟨C,hC,fun z hz v ↦ ?_⟩
  have hval : ξ z = T.value b ⟨z,hKS hz⟩ :=
    (T.fullBoundedValue_apply b z).trans
      (congrArg (T.value b) (Subtype.ext (closedStripValuePoint_coe (hKS hz))))
  let G (x : Fibre) : Fibre ≃L[ℝ] Fibre :=
    if hx : x ∈ ball 0 T.radius then T.tube_frame z x hx else ContinuousLinearEquiv.refl ℝ Fibre
  have hG (x : Fibre) (hx : x ∈ ball 0 T.radius) : G x = T.tube_frame z x hx := by
    simp only [G, dite_eq_left hx]
  have hEq : (T.frame b z : Fibre ≃L[ℝ] Fibre) = T.tube_frame z (ξ z) (hBall z) :=
    (T.frame_eq_tubeFrame hb (hKS hz)).trans ((hG _ (T.value_ball hb _)).symm.trans
      ((congrArg G hval.symm).trans (hG _ (hBall z))))
  have hNorm : ‖J z (T.frame b z v)‖ = ‖tangentSpaceCastModel I₃ (stripMap (T.map b) z) v‖ := by
    let w := (T.tube_frame z (ξ z) (hBall z)).symm (T.frame b z v)
    have hv : (w : Fibre) = v := by
      change ((T.tube_frame z (ξ z) (hBall z)).symm : Fibre ≃L[ℝ] Fibre)
          ((T.frame b z : Fibre ≃L[ℝ] Fibre) v) = _
      rw [← hEq]
      exact (T.frame b z).symm_apply_apply v
    calc
      ‖J z (T.frame b z v)‖ = ‖mvfderiv I₃ ι (T.tube (z,ξ z)) w‖ :=
        congrArg (fun a : Ambient ↦ ‖a‖) (hE z hz (T.frame b z v))
      _ = ‖tangentSpaceCastModel I₃ (T.tube (z,ξ z)) w‖ :=
        norm_trine_original_inclusion_derivative _ w
      _ = _ := congrArg norm hv
  have hh := hBound z hz (T.frame b z v)
  rw [hNorm] at hh
  exact ⟨hh.2,hh.1⟩

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_original_frame_compact_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_original_frame_compact_norm


/-! The two true frame directions of the actual exterior packet are
bounded by its original component tube on the compactified square. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The norm bound is for the unchanged packet frame on its actual points
in a translated exterior tube and includes points on both transverse edges. -/
theorem trine_original_exterior_frame_norm
    {D : StripData trineProductForm} {i o : HamiltonianChord D globalTrine globalEquators}
    {u : Strip D i o} {U : StripProductTransport (trineSpatialIndexedMap u.map)}
    {δ : ℝ} (L : TrineSpatialGluingComponent u U δ) (e : Fibre ≃L[ℝ] Fibre) :
    ∃ r > 0, ∃ C > 0, ∀ {planes : Bool → ℝ → Submodule ℝ Fibre}
      (T : SpatialStripTube I₃ (M := TrineProduct) δ planes)
      {b : StripW1p δ planes 4} (_hb : b ∈ T.region) {z w : Point} (hz : z ∈ S)
      (_hLiteral : ∀ x : Fibre, T.tube (z,x) = L.tube.tube (w,e x)),
      ‖T.value b ⟨z,hz⟩‖ < r → ∀ v : TangentSpace I₃ (stripMap (T.map b) z),
      ‖T.frame b z v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (T.map b) z) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap (T.map b) z) v‖ ≤ C * ‖T.frame b z v‖ := by
  obtain ⟨r,K,hr,hK,_,E,hEd,hEn⟩ := exists_trineSpatialCompactTube_radius u.map U
  let J := max 1 (max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖)
  have hJ : 0 < J := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _)
  have hE : ‖e.toContinuousLinearMap‖ ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hEi : ‖e.symm.toContinuousLinearMap‖ ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨r/J,div_pos hr hJ,K*J,mul_pos hK hJ,?_⟩
  intro planes T b hb z w hz hLiteral hSmall v
  let x := T.value b ⟨z,hz⟩
  let q := (stripParameter w.1,chordParameter w.2)
  let F (a : Fibre) := trineSpatialCompactTube u.map U (q,a)
  have hx := T.value_ball hb ⟨z,hz⟩
  have hball : e x ∈ ball 0 r := mem_ball_zero_iff.2 <| calc
    ‖e x‖ ≤ ‖e.toContinuousLinearMap‖ * ‖x‖ := e.toContinuousLinearMap.le_opNorm x
    _ ≤ J * ‖x‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
    _ < r := by rw [mul_comm]; exact (lt_div_iff₀ hJ).1 hSmall
  have hEq : (fun a : Fibre ↦ T.tube (z,a)) = F ∘ e := by
    funext a
    rw [hLiteral a,← L.tube.compactTube_pullback,L.tube_literal]
    rfl
  have hframe (a : Fibre) : ((T.frame b z).symm a : Fibre) = E q (e x) hball (e a) := by
    have hF : MDifferentiableAt 𝓘(ℝ,Fibre) I₃ F (e x) :=
      (contMDiff_trineSpatialCompactTube_fibre u.map U q).mdifferentiableAt (by simp)
    have hE' : MDifferentiableAt 𝓘(ℝ,Fibre) 𝓘(ℝ,Fibre) e x :=
      e.toContinuousLinearMap.hasFDerivAt.differentiableAt.mdifferentiableAt
    have hD := mfderiv_comp_apply x hF hE' a
    have hDer : HasFDerivAt (⇑e : Fibre → Fibre) e.toContinuousLinearMap x :=
      e.toContinuousLinearMap.hasFDerivAt
    have hEarg : mfderiv 𝓘(ℝ,Fibre) 𝓘(ℝ,Fibre) (⇑e : Fibre → Fibre) x a = (e a : Fibre) := by
      rw [mfderiv_eq_fderiv]
      change fderiv ℝ (⇑e : Fibre → Fibre) x a = e a
      exact DFunLike.congr_fun hDer.fderiv a
    rw [hEarg] at hD
    calc
      ((T.frame b z).symm a : Fibre) = (T.tube_frame z x hx).symm a :=
        congrArg (fun f : Fibre ≃L[ℝ] Fibre ↦ f.symm a) (T.frame_eq_tubeFrame hb hz)
      _ = (mfderiv 𝓘(ℝ,Fibre) I₃ (fun t ↦ T.tube (z,t)) x a : Fibre) :=
        T.tube_frame_symm z x hx a
      _ = (mfderiv 𝓘(ℝ,Fibre) I₃ F (e x) (e a) : Fibre) := by
        rw [hEq]
        exact hD
      _ = _ := (DFunLike.congr_fun (hEd q (e x) hball) (e a)).symm
  let a := T.frame b z v
  have hv : ((T.frame b z).symm a : Fibre) = v := (T.frame b z).symm_apply_apply v
  have hnv : ‖(show Fibre from v)‖ = ‖(show Fibre from E q (e x) hball (e a))‖ :=
    congrArg norm (hv.symm.trans (hframe a))
  have hB := hEn q (e x) hball (e a)
  change ‖a‖ ≤ (K*J) * ‖(show Fibre from v)‖ ∧
    ‖(show Fibre from v)‖ ≤ (K*J) * ‖a‖
  constructor
  · calc
      ‖a‖ = ‖e.symm (e a)‖ := by rw [e.symm_apply_apply]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e a‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * (K * ‖(show Fibre from v)‖) := by
        apply mul_le_mul hEi _ (norm_nonneg _) hJ.le
        rw [hnv]
        exact hB.2
      _ = _ := by ring
  · calc
      ‖(show Fibre from v)‖ ≤ K * ‖e a‖ := hnv.le.trans hB.1
      _ ≤ K * (J * ‖a‖) := mul_le_mul_of_nonneg_left
        ((e.toContinuousLinearMap.le_opNorm a).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))) hK.le
      _ = _ := by ring

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_original_exterior_frame_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_original_exterior_frame_norm


/-! Whole-strip true frame norm estimates for each retained local-S
recovery, using the original compact square on the two exterior ends. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Point" => ℝ × ℝ
local notation "S" => Floer.closedStrip
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem exterior_small_of_vanishing
    (f : C₀({z : Point // z ∈ S},Fibre)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, ∀ z : {z : Point // z ∈ S}, z.val.1 < a ∨ b < z.val.1 → ‖f z‖ < ε := by
  obtain ⟨K,hK,havoid⟩ := mem_cocompact.mp (Metric.tendsto_nhds.mp (zero_at_infty f) ε hε)
  let pr (z : {z : Point // z ∈ S}) := z.val.1
  have hBound := (hK.image (continuous_fst.comp continuous_subtype_val : Continuous pr)).isBounded
  obtain ⟨a,ha⟩ := hBound.bddBelow
  obtain ⟨b,hb⟩ := hBound.bddAbove
  refine ⟨a,b,fun z hz ↦ ?_⟩
  have hNot : z ∉ K := by
    intro hk
    have hp : z.val.1 ∈ pr '' K := ⟨z,hk,rfl⟩
    exact hz.elim (fun h ↦ h.not_ge (ha hp)) (fun h ↦ h.not_ge (hb hp))
  exact (dist_zero_right (f z)) ▸ havoid hNot

variable {D : StripData trineProductForm}
  {i m o : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip m o} {q₁ : IsolatedStrip i m} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

/-- In both directions the original frame has a uniform source bound
over the whole closed strip of each selected coherent recovery. Neither
the correction nor any datum, weight, or packet is changed. -/
theorem trine_regional_original_frame_norm
    {ℓ : ℝ} (Z : TrineRegionalZeroData L R ψ B I ℓ) :
    let T := Z.tube_data.tube
    ∃ C > 0, ∀ z ∈ S, ∀ v : TangentSpace I₃ (stripMap Z.physicalMap z),
      ‖T.frame Z.correction z v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ≤ C * ‖T.frame Z.correction z v‖ := by
  let T := Z.tube_data.tube
  obtain ⟨rL,hrL,CL,hCL,hleft⟩ := trine_original_exterior_frame_norm L.component I.left_alignment
  obtain ⟨rR,hrR,CR,hCR,hright⟩ := trine_original_exterior_frame_norm R.component I.right_alignment
  obtain ⟨a,b,htails⟩ := exterior_small_of_vanishing (T.value Z.correction) (lt_min hrL hrR)
  let a' := min a (-1)
  let b' := max b 1
  let K := Icc a' b' ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKS : K ⊆ S := fun z hz ↦ hz.2
  obtain ⟨C₀,hC₀,hcore⟩ := trine_original_frame_compact_norm T Z.correction_region hK hKS
  let C := max C₀ (max CL CR)
  have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
  have hLeL : CL ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hLeR : CR ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,fun z hz v ↦ ?_⟩
  have hcast (d : ℝ) (hd : d ≤ C)
      (hB : ‖T.frame Z.correction z v‖ ≤ d * ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ≤ d * ‖T.frame Z.correction z v‖) :
      ‖T.frame Z.correction z v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ≤ C * ‖T.frame Z.correction z v‖ :=
    ⟨hB.1.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)),
      hB.2.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))⟩
  by_cases hl : z.1 < a'
  · have hz' : z.1 ≤ -1 := hl.le.trans (min_le_right _ _)
    have hp := htails ⟨z,hz⟩ (Or.inl (hl.trans_le (min_le_left _ _)))
    apply hcast CL hLeL
    exact hleft T Z.correction_region hz (w := z+(ℓ,0))
      (fun x ↦ (Z.tube_data.literal (show (z,x) ∈ S ×ˢ univ from ⟨hz,mem_univ _⟩)).trans
        (chordFlowSplicedTube_left D hσ ψ L.component.tube R.component.tube
          I.left_alignment I.right_alignment ℓ x hz')) (hp.trans_le (min_le_left _ _)) v
  by_cases hr : b' < z.1
  · have hz' : 1 ≤ z.1 := (le_max_right _ _).trans hr.le
    have hp := htails ⟨z,hz⟩ (Or.inr ((le_max_left _ _).trans_lt hr))
    apply hcast CR hLeR
    exact hright T Z.correction_region hz (w := z-(ℓ,0))
      (fun x ↦ (Z.tube_data.literal (show (z,x) ∈ S ×ˢ univ from ⟨hz,mem_univ _⟩)).trans
        (chordFlowSplicedTube_right D hσ ψ L.component.tube R.component.tube
          I.left_alignment I.right_alignment ℓ x hz')) (hp.trans_le (min_le_right _ _)) v
  exact hcast C₀ (le_max_left _ _) (hcore z ⟨⟨le_of_not_gt hl,le_of_not_gt hr⟩,hz⟩ v)

/-- Exact actual frame norm readiness on all retained original member
parameters of the coherent local-S family. -/
theorem trine_retained_member_original_frame_norm
    {rate : ℝ} {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) (b : TrineHeightBrokenConfigurations D)
    (ℓ : ℝ) (h : C.neck ≤ ℓ) :
    let Z := C.regionalZero b ℓ h
    let T := Z.tube_data.tube
    ∃ C₀ > 0, ∀ z ∈ S, ∀ v : TangentSpace I₃ (stripMap Z.physicalMap z),
      ‖T.frame Z.correction z v‖ ≤ C₀ * ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ∧
      ‖tangentSpaceCastModel I₃ (stripMap Z.physicalMap z) v‖ ≤ C₀ * ‖T.frame Z.correction z v‖ :=
  trine_regional_original_frame_norm (C.regionalZero b ℓ h)

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_retained_member_original_frame_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_retained_member_original_frame_norm
