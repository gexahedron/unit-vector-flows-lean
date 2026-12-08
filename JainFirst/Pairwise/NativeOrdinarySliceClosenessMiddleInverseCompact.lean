module

public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Compact
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Pointwise
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageAmbientTube

/-! Uniform inverse coordinates for the original middle-neck finite family.
The derivative is normalized only in the proof. The final inverse solves
its original finite-dimensional equation with the given centre unchanged. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold Topology NNReal

namespace JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

open JainFirst.Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

section Generic

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact family with invertible (not necessarily identity) vertical
linearization has one uniform inverse radius for the exact equation.
The smooth map is defined on a neighbourhood of the compact parameter
set and small target displacements from each family's own centre. -/
theorem exists_uniform_original_fibre_inverse
    (H : A × E → E) {K : Set A} (hK : IsCompact K)
    {O : Set (A × E)} (hO : IsOpen O) (hH : ContDiffOn ℝ ∞ H O)
    (hKO : K ×ˢ ({0} : Set E) ⊆ O)
    (hInv : ∀ a ∈ K, (fiberDerivative H (a,0)).IsInvertible)
    {r : ℝ} (hr : 0 < r) :
    ∃ U : Set A, IsOpen U ∧ K ⊆ U ∧ ∃ η > (0 : ℝ), ∃ Q : A × E → E,
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : E) η) ∧
      (∀ a ∈ U, Q (a,0) = 0) ∧
      ∀ a ∈ U, ∀ y ∈ ball (0 : E) η,
        ‖Q (a,y)‖ < r ∧ (a,Q (a,y)) ∈ O ∧ H (a,Q (a,y)) = H (a,0) + y := by
  let D (a : A) := fiberDerivative H (a,0)
  let U₀ : Set A := (fun a : A ↦ (a,(0 : E))) ⁻¹' O
  have hU₀ : IsOpen U₀ := hO.preimage (continuous_id.prodMk continuous_const)
  have hKD : K ⊆ U₀ := fun a ha ↦ hKO (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)
  have hD : ContDiffOn ℝ ∞ D U₀ := by
    intro a ha
    apply ContDiffAt.contDiffWithinAt
    have hh := hH.contDiffAt (hO.mem_nhds ha)
    exact (((hh.fderiv_right (m := ∞) (by simp)).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp
        (contDiffAt_const (c := ContinuousLinearMap.inr ℝ A E)))
  let U₁ : Set A := U₀ ∩ D ⁻¹' {L : E →L[ℝ] E | L.IsInvertible}
  have hU₁ : IsOpen U₁ := hD.continuousOn.isOpen_inter_preimage hU₀
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hKU₁ : K ⊆ U₁ := fun a ha ↦ ⟨hKD ha,hInv a ha⟩
  let L (a : A) := (D a).inverse
  have hL : ContDiffOn ℝ ∞ L U₁ := (hD.mono inter_subset_left).clm_inverse (fun _ ha ↦ ha.2)
  let P : Set (A × E) := O ∩ Prod.fst ⁻¹' U₁
  have hP : IsOpen P := hO.inter (hU₁.preimage continuous_fst)
  let F (p : A × E) : E := L p.1 (H p - H (p.1,0))
  have hF : ContDiffOn ℝ ∞ F P := by
    have hLf : ContDiffOn ℝ ∞ (fun p : A × E ↦ L p.1) P :=
      hL.comp contDiffOn_fst (fun _ hp ↦ hp.2)
    have hBase : ContDiffOn ℝ ∞ (fun p : A × E ↦ H (p.1,0)) P :=
      hH.comp (contDiffOn_fst.prodMk contDiffOn_const) (fun _ hp ↦ hp.2.1)
    exact hLf.clm_apply ((hH.mono inter_subset_left).sub hBase)
  have hFK : K ×ˢ ({0} : Set E) ⊆ P := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    have hx₀ : x = 0 := hx
    subst x
    exact ⟨hKO (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩),hKU₁ ha⟩
  have hFzero (a : A) : F (a,0) = 0 := by simp only [F,sub_self,map_zero]
  have hFID (a : A) (ha : a ∈ K) : fiberDerivative F (a,0) = 1 := by
    have hi : (D a).IsInvertible := hInv a ha
    have hA := hasFDerivAt_fiberDerivative H (p := (a,(0 : E)))
      ((hH.contDiffAt (hO.mem_nhds (hKO (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)))).differentiableAt (by simp))
    have hDer : HasFDerivAt (fun x : E ↦ F (a,x)) ((L a).comp (D a)) 0 :=
      (L a).hasFDerivAt.comp 0 (hA.sub_const (H (a,0)))
    have hDer' := hasFDerivAt_fiberDerivative F (p := (a,(0 : E)))
      ((hF.contDiffAt (hP.mem_nhds (hFK (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)))).differentiableAt (by simp))
    rw [hDer'.unique hDer]
    exact hi.inverse_comp_self
  obtain ⟨e,V,ρ,hρ,hV,hVK,hTarget,hSource,hContain,hEq,hSmooth⟩ :=
    exists_compact_fibreCoordinateInverse F hK hP hF hFK hFzero hFID hr
  have hLK : ContinuousOn L K := hL.continuousOn.mono hKU₁
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hLK
  let bound := max B 0 + 1
  have hbound : 0 < bound := by dsimp [bound]; linarith [le_max_right B 0]
  let W := U₁ ∩ {a : A | ‖L a‖ < bound}
  have hW : IsOpen W :=
    hL.continuousOn.norm.isOpen_inter_preimage hU₁ isOpen_Iio
  let U := (V ∩ (fun a : A ↦ (a,(0 : E))) ⁻¹' e.source) ∩ W
  have hU : IsOpen U := (hV.inter
    (e.open_source.preimage (continuous_id.prodMk continuous_const))).inter hW
  have hKU : K ⊆ U := by
    intro a ha
    exact ⟨⟨hVK ha,hSource (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)⟩,hKU₁ ha,
      (hB a ha).trans_lt (by change B < max B 0 + 1; exact (le_max_left B 0).trans_lt (lt_add_one _))⟩
  let η := ρ / bound
  have hη : 0 < η := div_pos hρ hbound
  let J (p : A × E) : A × E := (p.1,L p.1 p.2)
  let Q (p : A × E) : E := (e.symm (J p)).2
  have hJ : ContDiffOn ℝ ∞ J (U ×ˢ ball (0 : E) η) := by
    have hLf : ContDiffOn ℝ ∞ (fun p : A × E ↦ L p.1) (U ×ˢ ball (0 : E) η) :=
      hL.comp contDiffOn_fst
        (show MapsTo (Prod.fst : A × E → A) (U ×ˢ ball (0 : E) η) U₁ from
          fun _ hp ↦ hp.1.2.1)
    exact contDiffOn_fst.prodMk (hLf.clm_apply contDiffOn_snd)
  have hJtarget : MapsTo J (U ×ˢ ball (0 : E) η) e.target := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    apply hTarget
    refine ⟨ha.1.1,mem_ball_zero_iff.mpr ?_⟩
    have hy' : ‖y‖ < η := mem_ball_zero_iff.mp hy
    calc ‖L a y‖ ≤ ‖L a‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ bound * ‖y‖ := mul_le_mul_of_nonneg_right ha.2.2.le (norm_nonneg _)
      _ < bound * η := mul_lt_mul_of_pos_left hy' hbound
      _ = ρ := by dsimp [η]; field_simp
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : E) η) :=
    contDiffOn_snd.comp (hSmooth.comp hJ hJtarget) (fun _ _ ↦ mem_univ _)
  refine ⟨U,hU,hKU,η,hη,Q,hQ,?_,?_⟩
  · intro a ha
    have hsrc : (a,(0 : E)) ∈ e.source := ha.1.2
    change (e.symm (a,L a 0)).2 = 0
    have he₀ : e (a,(0 : E)) = (a,0) := by rw [hEq,hFzero]
    rw [map_zero,← he₀,e.left_inv hsrc]
  · intro a ha y hy
    have ht := hJtarget (show (a,y) ∈ U ×ˢ ball (0 : E) η from ⟨ha,hy⟩)
    have hs := e.map_target ht
    have hp := hContain hs
    have he := e.right_inv ht
    rw [hEq] at he
    have hfst : (e.symm (J (a,y))).1 = a := congrArg Prod.fst he
    have hval : F (e.symm (J (a,y))) = L a y := congrArg Prod.snd he
    have hpair : e.symm (J (a,y)) = (a,Q (a,y)) := Prod.ext hfst rfl
    rw [hpair] at hval hp
    have hval' : L a (H (a,Q (a,y)) - H (a,0)) = L a y := by
      simpa only [F,Q,hfst,J] using hval
    have hi : (D a).IsInvertible := ha.2.1.2
    have hInjective : Injective (L a) := by
      obtain ⟨A,hA⟩ := hi
      change Injective (D a).inverse
      rw [← hA,ContinuousLinearMap.inverse_equiv]
      exact A.symm.injective
    have hdiff : H (a,Q (a,y)) - H (a,0) = y := hInjective hval'
    refine ⟨?_,?_,sub_eq_iff_eq_add.mp hdiff |>.trans (add_comm _ _)⟩
    · exact mem_ball_zero_iff.mp hp.2.2
    · simpa only [Q,hfst] using hp.1.1

omit [CompleteSpace A] in
/-- On one common closed source ball, the normalized original equation
is a half-Lipschitz perturbation of identity for every nearby compact
parameter. This is the analytic input for preserving the exact trace
plane through the original inverse, rather than a different inverse. -/
theorem exists_uniform_normalized_halfLipschitz
    (H : A × E → E) {K : Set A} (hK : IsCompact K)
    {O : Set (A × E)} (hO : IsOpen O) (hH : ContDiffOn ℝ ∞ H O)
    (hKO : K ×ˢ ({0} : Set E) ⊆ O)
    (hInv : ∀ a ∈ K, (fiberDerivative H (a,0)).IsInvertible) :
    ∃ U : Set A, IsOpen U ∧ K ⊆ U ∧ ∃ ρ > (0 : ℝ),
      ∀ a ∈ U, (fiberDerivative H (a,0)).IsInvertible ∧
        LipschitzOnWith (1/2 : ℝ≥0)
          (fun x : E ↦ (fiberDerivative H (a,0)).inverse (H (a,x)-H (a,0)) - x)
          (closedBall (0 : E) ρ) := by
  let D (a : A) := fiberDerivative H (a,0)
  let U₀ : Set A := (fun a : A ↦ (a,(0 : E))) ⁻¹' O
  have hU₀ : IsOpen U₀ := hO.preimage (continuous_id.prodMk continuous_const)
  have hKD : K ⊆ U₀ := fun a ha ↦ hKO (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)
  have hD : ContDiffOn ℝ ∞ D U₀ := by
    intro a ha
    apply ContDiffAt.contDiffWithinAt
    have hh := hH.contDiffAt (hO.mem_nhds ha)
    exact (((hh.fderiv_right (m := ∞) (by simp)).comp a
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp
        (contDiffAt_const (c := ContinuousLinearMap.inr ℝ A E)))
  let U₁ : Set A := U₀ ∩ D ⁻¹' {L : E →L[ℝ] E | L.IsInvertible}
  have hU₁ : IsOpen U₁ := hD.continuousOn.isOpen_inter_preimage hU₀
    ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hKU₁ : K ⊆ U₁ := fun a ha ↦ ⟨hKD ha,hInv a ha⟩
  let L (a : A) := (D a).inverse
  have hL : ContDiffOn ℝ ∞ L U₁ := (hD.mono inter_subset_left).clm_inverse (fun _ ha ↦ ha.2)
  let P : Set (A × E) := O ∩ Prod.fst ⁻¹' U₁
  have hP : IsOpen P := hO.inter (hU₁.preimage continuous_fst)
  let F (p : A × E) : E := L p.1 (H p - H (p.1,0))
  have hF : ContDiffOn ℝ ∞ F P := by
    have hLf : ContDiffOn ℝ ∞ (fun p : A × E ↦ L p.1) P :=
      hL.comp contDiffOn_fst (fun _ hp ↦ hp.2)
    have hBase : ContDiffOn ℝ ∞ (fun p : A × E ↦ H (p.1,0)) P :=
      hH.comp (contDiffOn_fst.prodMk contDiffOn_const) (fun _ hp ↦ hp.2.1)
    exact hLf.clm_apply ((hH.mono inter_subset_left).sub hBase)
  have hFK : K ×ˢ ({0} : Set E) ⊆ P := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    have hx₀ : x = 0 := hx
    subst x
    exact ⟨hKO (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩),hKU₁ ha⟩
  have hFzero (a : A) : F (a,0) = 0 := by simp only [F,sub_self,map_zero]
  have hFID (a : A) (ha : a ∈ K) : fiberDerivative F (a,0) = 1 := by
    have hi : (D a).IsInvertible := hInv a ha
    have hA := hasFDerivAt_fiberDerivative H (p := (a,(0 : E)))
      ((hH.contDiffAt (hO.mem_nhds (hKO (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)))).differentiableAt (by simp))
    have hDer : HasFDerivAt (fun x : E ↦ F (a,x)) ((L a).comp (D a)) 0 :=
      (L a).hasFDerivAt.comp 0 (hA.sub_const (H (a,0)))
    have hDer' := hasFDerivAt_fiberDerivative F (p := (a,(0 : E)))
      ((hF.contDiffAt (hP.mem_nhds (hFK (show (a,(0 : E)) ∈ K ×ˢ ({0} : Set E) from ⟨ha,mem_singleton 0⟩)))).differentiableAt (by simp))
    rw [hDer'.unique hDer]
    exact hi.inverse_comp_self

  have hFD : ContinuousOn (fiberDerivative F) P := by
    change ContinuousOn (fun p ↦ (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ A E)) P
    exact (hF.continuousOn_fderiv_of_isOpen hP (by simp)).clm_comp continuousOn_const
  let N := P ∩ {p : A × E | ‖fiberDerivative F p - 1‖ < (1/2 : ℝ)}
  have hN : IsOpen N := (hFD.sub continuousOn_const).norm.isOpen_inter_preimage hP isOpen_Iio
  have hKN : K ×ˢ ({0} : Set E) ⊆ N := by
    rintro ⟨a,x⟩ ⟨ha,hx⟩
    have hx₀ : x = 0 := hx
    subst x
    refine ⟨hFK ⟨ha,mem_singleton 0⟩,?_⟩
    change ‖fiberDerivative F (a,0)-1‖ < (1/2 : ℝ)
    rw [hFID a ha,sub_self,norm_zero]
    norm_num
  obtain ⟨V,W,hV,hW,hKV,hW₀,hVW⟩ := generalized_tube_lemma hK isCompact_singleton hN hKN
  obtain ⟨σ,hσ,hσW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (hW₀ rfl))
  let U := V ∩ U₁
  let ρ := σ/2
  have hρ : 0 < ρ := half_pos hσ
  have hRange (a : A) (ha : a ∈ U) (x : E) (hx : x ∈ closedBall (0 : E) ρ) :
      (a,x) ∈ N := by
    apply hVW
    refine ⟨ha.1,hσW (mem_ball_zero_iff.mpr ?_)⟩
    exact (mem_closedBall_zero_iff.mp hx).trans_lt (half_lt_self hσ)
  refine ⟨U,hV.inter hU₁,fun a ha ↦ ⟨hKV ha,hKU₁ ha⟩,ρ,hρ,fun a ha ↦ ⟨ha.2.2,?_⟩⟩
  change LipschitzOnWith (1/2 : ℝ≥0) (fun x : E ↦ F (a,x)-x) (closedBall (0 : E) ρ)
  have hDer (x : E) (hx : x ∈ closedBall (0 : E) ρ) :
      HasFDerivAt (fun x : E ↦ F (a,x)-x) (fiberDerivative F (a,x)-1) x := by
    exact (hasFDerivAt_fiberDerivative F (p := (a,x))
      ((hF.contDiffAt (hP.mem_nhds (hRange a ha x hx).1)).differentiableAt (by simp))).sub
        (hasFDerivAt_id x)
  apply Convex.lipschitzOnWith_of_nnNorm_fderiv_le (fun x hx ↦ (hDer x hx).differentiableAt)
    (fun x hx ↦ ?_) (convex_closedBall (0 : E) ρ)
  rw [(hDer x hx).fderiv]
  exact_mod_cast (hRange a ha x hx).2.le

end Generic

section OriginalMiddle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz
open scoped Matrix.Norms.Operator

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Features" => RoundGraphSpatialFeature E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))
local notation "Params" => (Features × Dir)
local notation "Chart" => PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
  (Dart E → EuclideanSpace ℝ (Fin 2)) ∞

/-- One smooth inverse family works for all original middle parameters
with a bounded jet and positions near the given middle chord. The original
chartFamily and centre are used, not a replacement equation. The source
radius and target radius are fixed before the particular neck parameter. -/
theorem exists_original_middle_chart_inverse
    (ψ : Chart) {c : Dart E → UnitSphere} (hc : c ∈ ψ.source) (Λ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ η₀ > (0 : ℝ), ∃ U : Set Params, IsOpen U ∧
      (∀ q ∈ frameClass (E := E) Λ, ‖q.1.1.2.1 - rawPoint c‖ ≤ η₀ → (q.1.1,q.2) ∈ U) ∧
      ∃ η > (0 : ℝ), ∃ Q : Params × Fibre → Fibre,
        ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Fibre) η) ∧
        (∀ a ∈ U, Q (a,0) = 0) ∧
        ∀ a ∈ U, ∀ y ∈ ball (0 : Fibre) η,
          ‖Q (a,y)‖ < r ∧ (a,Q (a,y)) ∈ chartFamilyDomain G φ ψ ∧
          chartFamily G φ ψ (a,Q (a,y)) = chartFamily G φ ψ (a,0) + y := by
  obtain ⟨η₀,hη₀,B,hB,hRaw,hFrame⟩ := exists_middleBounds G φ ψ hc Λ
  let C : Set Params := (fun q : RoundGraphSpatialJetFeatures E × Dir ↦ (q.1.1,q.2)) ''
    (frameClass (E := E) Λ ∩ {q | ‖q.1.1.2.1 - rawPoint c‖ ≤ η₀})
  have hpos : Continuous (fun q : RoundGraphSpatialJetFeatures E × Dir ↦ q.1.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have hC : IsCompact C := by
    refine ((isCompact_frameClass Λ).inter_right ?_).image (by fun_prop)
    exact isClosed_le ((hpos.sub continuous_const).norm) continuous_const
  have hCO : C ×ˢ ({0} : Set Fibre) ⊆ chartFamilyDomain G φ ψ := by
    rintro ⟨a,x⟩ ⟨⟨q,⟨hq,hqc⟩,rfl⟩,hx⟩
    have hx₀ : x = 0 := hx
    subst x
    exact (hFrame q hq hqc).1
  have hInv : ∀ a ∈ C, (fiberDerivative (chartFamily G φ ψ) (a,0)).IsInvertible := by
    rintro a ⟨q,⟨hq,hqc⟩,rfl⟩
    exact (hFrame q hq hqc).2.2.2.1
  obtain ⟨U,hU,hCU,η,hη,Q,hQ,hQ₀,hRecover⟩ :=
    exists_uniform_original_fibre_inverse (chartFamily G φ ψ) hC
      (isOpen_chartFamilyDomain G φ ψ) (contDiffOn_chartFamily G φ ψ) hCO hInv hr
  exact ⟨η₀,hη₀,U,hU,fun q hq hqc ↦ hCU ⟨q,⟨hq,hqc⟩,rfl⟩,
    η,hη,Q,hQ,hQ₀,hRecover⟩

/-- Ordinary physical values sufficiently close to one chart centre have
uniformly small differences in that same chart. Both points may vary. -/
theorem exists_middle_physical_chart_tolerance (ψ : Chart)
    {c : Dart E → UnitSphere} (hc : c ∈ ψ.source) {η : ℝ} (hη : 0 < η) :
    ∃ σ > (0 : ℝ), ∀ p y : Dart E → UnitSphere,
      dist p c < σ → dist y p < σ →
        p ∈ ψ.source ∧ y ∈ ψ.source ∧ ‖ψ y - ψ p‖ < η := by
  have hCont : ContinuousAt ψ c :=
    ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hc)
  obtain ⟨ρ,hρ,hρSrc⟩ := Metric.isOpen_iff.1 ψ.open_source c hc
  obtain ⟨d,hd,hClose⟩ := Metric.continuousAt_iff.1 hCont (η/2) (half_pos hη)
  let σ := min ρ d / 2
  have hσ : 0 < σ := half_pos (lt_min hρ hd)
  refine ⟨σ,hσ,fun p y hp hy ↦ ?_⟩
  have hpρ : dist p c < ρ := hp.trans_le ((half_le_self (lt_min hρ hd).le).trans (min_le_left _ _))
  have hpd : dist p c < d := hp.trans_le ((half_le_self (lt_min hρ hd).le).trans (min_le_right _ _))
  have hyMin : dist y c < min ρ d := by
    have ht := (dist_triangle y p c).trans_lt (add_lt_add hy hp)
    simpa only [σ,add_halves] using ht
  have hyρ := hyMin.trans_le (min_le_left _ _)
  have hyd := hyMin.trans_le (min_le_right _ _)
  refine ⟨hρSrc hpρ,hρSrc hyρ,?_⟩
  have hpη := hClose hpd
  have hyη := hClose hyd
  rw [← dist_eq_norm]
  calc dist (ψ y) (ψ p) ≤ dist (ψ y) (ψ c) + dist (ψ c) (ψ p) := dist_triangle _ _ _
    _ < η/2 + η/2 := add_lt_add hyη (by simpa only [dist_comm] using hpη)
    _ = η := add_halves η

/-- The compact inverse accepts the actual parameters of any coefficient
section with the same bound, not a surrogate frame or a new tube. -/
theorem actualParam_mem_middle_inverse_domain
    [Fintype V] [DecidableEq E] {axes : Dart E → Vec3} {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes))
    {A : StripData (sphereProductForm (Dart E))} {δ : ℝ}
    (C : OrdinaryStagePreglue.CoefficientSection G φ axes m T A δ)
    {Λ η₀ : ℝ} {c : Dart E → UnitSphere} {U : Set Params}
    (hU : ∀ q ∈ frameClass (E := E) Λ,
      ‖q.1.1.2.1 - rawPoint c‖ ≤ η₀ → (q.1.1,q.2) ∈ U)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) (hΛ : ‖C.background z‖ ≤ Λ)
    (hNear : ‖(fun d ↦ ofLp (stripMap (m.straightened axes) z d : Vec3)) - rawPoint c‖ ≤ η₀) :
    actualParam G axes m T z ∈ U := by
  have hmem := background_mem_frameClass G φ m T C hz hΛ
  have hEq := C.background_eq z hz
  rw [hEq] at hmem
  apply hU _ hmem
  rw [show (mixedStageCompatibleCoreSpatialJetAt G axes m T z,coreDirection G axes m).1.1.2.1 =
    (actualParam G axes m T z).1.2.1 from rfl,actualParam_raw]
  exact hNear

/-- The parameter family is the literal original physical tube after the
same datum's inverse Hamiltonian flow, at all displacements. -/
theorem original_tube_undo_eq_parameter
    [Fintype V] [DecidableEq E] {axes : Dart E → Vec3} {stage : Finset E}
    (m : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (m.straightened axes))
    {A : StripData (sphereProductForm (Dart E))} {δ : ℝ}
    (C : OrdinaryStagePreglue.CoefficientSection G φ axes m T A δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) (x : Fibre) :
    chordFlow A z.2 0 (C.tube.tube (z,x)) =
      sphereProductNormalize (Dart E)
        (paramAmbient G φ 0 (actualParam G axes m T z,x)) := by
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  rw [← C.tube.compactTube_pullback,C.compactTube_eq]
  change chordFlow A z.2 0 (graphAxisRotation (fun d ↦ ofLp (axes d))
    ((chordParameter z.2 : ChordInterval) : ℝ) (graphAxisRotation (mixedStageBlendedAxes G φ
      ((chordParameter z.2 : ChordInterval) : ℝ)
      (fun d ↦ ofLp (stripMap (m.straightened axes) z d : Vec3))
      (mixedStageCompatibleCoreSpatialDirection G axes m
        (T.matrixMap (stripParameter z.1,chordParameter z.2)) x)) 1
      (stripMap (m.straightened axes) z))) = _
  rw [← mixedStage_chordFlow_eq_axisRotation,mixedStageCompatibleCore_chordFlow_eq axes hH,ht,
    chordFlow_trans (mixedStageRoundData axes)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate,chordFlow_self]
  rw [paramAmbient_actual,sphereProductNormalize_inclusion,ht]

/-- One smooth finite reader, fixed before the particular neck, recovers
all coefficient tubes in the bounded original frame class whose centres
are near the chosen middle chord. The target tolerance is physical.
It can be applied on any fixed closed middle band, including |s|≤2,
when its actual centres have the displayed uniform closeness. -/
theorem exists_original_middle_physical_reader
    [Fintype V] [DecidableEq E]
    (ψ : Chart) {c : Dart E → UnitSphere} (hc : c ∈ ψ.source) (Λ : ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ η₀ > (0 : ℝ), ∃ σ > (0 : ℝ), ∃ U : Set Params, ∃ η > (0 : ℝ),
      ∃ Q : Params × Fibre → Fibre, ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Fibre) η) ∧
      ∀ {axes : Dart E → Vec3} {stage : Finset E}
        (m : MixedStageCompatibleCoreMap G stage)
        (T : StripProductTransport (m.straightened axes))
        {A : StripData (sphereProductForm (Dart E))} {δ : ℝ}
        (C : OrdinaryStagePreglue.CoefficientSection G φ axes m T A δ),
        A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
        ∀ {z : ℝ × ℝ}, z ∈ Floer.closedStrip → ‖C.background z‖ ≤ Λ →
        ‖(fun d ↦ ofLp (stripMap (m.straightened axes) z d : Vec3)) - rawPoint c‖ ≤ η₀ →
        dist (stripMap (m.straightened axes) z) c < σ →
        ∀ y : Dart E → UnitSphere, dist y (stripMap (m.straightened axes) z) < σ →
          let a := actualParam G axes m T z
          let d := ψ y - ψ (stripMap (m.straightened axes) z)
          a ∈ U ∧ d ∈ ball (0 : Fibre) η ∧ ‖Q (a,d)‖ < r ∧
            C.tube.tube (z,Q (a,d)) = chordFlow A 0 z.2 y := by
  obtain ⟨η₀,hη₀,U,hU,hClass,η,hη,Q,hQ,hQ₀,hInv⟩ :=
    exists_original_middle_chart_inverse G φ ψ hc Λ hr
  obtain ⟨σ,hσ,hClose⟩ := exists_middle_physical_chart_tolerance ψ hc hη
  refine ⟨η₀,hη₀,σ,hσ,U,η,hη,Q,hQ,?_⟩
  intro axes stage m T A δ C hH z hz hΛ hRaw hCenter y hy
  dsimp only
  let a := actualParam G axes m T z
  let d := ψ y - ψ (stripMap (m.straightened axes) z)
  have ha : a ∈ U := actualParam_mem_middle_inverse_domain G φ m T C hClass hz hΛ hRaw
  obtain ⟨hpSource,hySource,hdNorm⟩ := hClose _ y hCenter hy
  have hd : d ∈ ball (0 : Fibre) η := mem_ball_zero_iff.mpr hdNorm
  obtain ⟨hx,hDom,hEquation⟩ := hInv a ha d hd
  have hEquation' : chartFamily G φ ψ (a,Q (a,d)) = ψ y := by
    rw [chartFamily_actual_zero] at hEquation
    simpa only [d,add_sub_cancel] using hEquation
  have hPhysical : sphereProductNormalize (Dart E)
      (paramAmbient G φ 0 (a,Q (a,d))) = y :=
    ψ.toOpenPartialHomeomorph.injOn hDom.2 hySource hEquation'
  have hUndo := original_tube_undo_eq_parameter G φ m T C hH hz (Q (a,d))
  rw [show actualParam G axes m T z = a from rfl,hPhysical] at hUndo
  have hFull := congrArg (chordFlow A 0 z.2) hUndo
  have hRead : C.tube.tube (z,Q (a,d)) = chordFlow A 0 z.2 y := by
    simpa only [chordFlow_trans A (sphereProductForm_isSymplectic (Dart E)).isNondegenerate,
      chordFlow_self] using hFull
  exact ⟨ha,hd,hx,hRead⟩

end OriginalMiddle

end JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_uniform_original_fibre_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_uniform_original_fibre_inverse

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_original_middle_chart_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_original_middle_chart_inverse

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_middle_physical_chart_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_middle_physical_chart_tolerance

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.actualParam_mem_middle_inverse_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.actualParam_mem_middle_inverse_domain

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_tube_undo_eq_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.original_tube_undo_eq_parameter

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_original_middle_physical_reader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_original_middle_physical_reader

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_uniform_normalized_halfLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceClosenessMiddleInverse.exists_uniform_normalized_halfLipschitz
