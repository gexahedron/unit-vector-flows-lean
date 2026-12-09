module

public import JainFirst.Pairwise.EdgeStageCore
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.TiltedTorusEmbeddings
import all JainFirst.EquatorRelativeArea

/-!
# Smooth Lagrangian branes for the actual intermediate edge stages

An active edge contributes one antidiagonal sphere. Every other dart contributes one equator.
The product embedding has exactly the support `edgeStage s`.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Darts which retain their equator in the given stage. -/
abbrev StageEquatorDart (s : Finset E) := {d : Dart E // d.1 ∉ s}

/-- One sphere per active edge and one circle per remaining dart. -/
abbrev NativeStageCarrier (s : Finset E) :=
  (s → UnitSphere) × (StageEquatorDart s → Circle)

abbrev nativeStageModel (s : Finset E) :=
  (sphereProductModel (↑s : Type)).prod
    (ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1)

/-- The native parametrization into the actual dart coordinates. -/
def nativeStageParam (s : Finset E) (p : NativeStageCarrier s) (d : Dart E) : UnitSphere :=
  if h : d.1 ∈ s then
    if d.2 then -p.1 ⟨d.1, h⟩ else p.1 ⟨d.1, h⟩
  else equatorBraneParam (p.2 ⟨d, h⟩)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "ωₛ" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩

theorem contMDiff_nativeStageParam (s : Finset E) :
    ContMDiff (nativeStageModel s) Iₛ ∞ (nativeStageParam s) := by
  apply contMDiff_pi_iff.2
  rintro ⟨e, b⟩
  by_cases he : e ∈ s
  · have hp : ContMDiff (nativeStageModel s) (𝓡 2) ∞
        (fun p : NativeStageCarrier s ↦ p.1 ⟨e, he⟩) :=
      contMDiff_apply.comp contMDiff_fst
    cases b
    · simpa only [nativeStageParam, dite_eq_left he, Bool.false_eq_true, ite_false] using hp
    · simpa only [nativeStageParam, dite_eq_left he, ite_true, Function.comp_def] using
        contMDiff_neg_sphere.comp hp
  · have hp : ContMDiff (nativeStageModel s) (𝓡 1) ∞
        (fun p : NativeStageCarrier s ↦ p.2 ⟨(e, b), he⟩) :=
      contMDiff_apply.comp contMDiff_snd
    simpa only [nativeStageParam, dite_eq_right he, Function.comp_def] using
      contMDiff_equatorBraneParam.comp hp

omit [Fintype E] in
theorem range_nativeStageParam (s : Finset E) : range (nativeStageParam s) = edgeStage s := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩ e
    by_cases he : e ∈ s
    · rw [ite_eq_left he]
      simpa only [nativeStageParam, dite_eq_left he, Bool.false_eq_true, ite_false, ite_true]
        using coe_neg_sphere (p.1 ⟨e, he⟩)
    · rw [ite_eq_right he]
      intro b
      rw [nativeStageParam, dite_eq_right he]
      exact (Set.ext_iff.mp range_equatorBraneParam _).mp (mem_range_self _)
  · intro hx
    have hCircle (d : StageEquatorDart s) : ∃ w : Circle, equatorBraneParam w = x d.val := by
      apply (Set.ext_iff.mp range_equatorBraneParam _).mpr
      have hd := hx d.val.1
      rw [ite_eq_right d.property] at hd
      exact hd d.val.2
    choose q hq using hCircle
    refine ⟨(fun e ↦ x (e.val, false), q), funext fun d ↦ ?_⟩
    rcases d with ⟨e, b⟩
    by_cases he : e ∈ s
    · cases b
      · simp only [nativeStageParam, dite_eq_left he, Bool.false_eq_true, ite_false]
      · have hb := hx e
        rw [ite_eq_left he] at hb
        simp only [nativeStageParam, dite_eq_left he, ite_true]
        exact Subtype.ext ((coe_neg_sphere _).trans hb.symm)
    · exact (dite_eq_right he).trans (hq ⟨(e, b), he⟩)

omit [Fintype E] in
theorem injective_nativeStageParam (s : Finset E) : Injective (nativeStageParam s) := by
  intro p q he
  apply Prod.ext
  · funext e
    simpa only [nativeStageParam, dite_eq_left e.property, Bool.false_eq_true, ite_false] using
      congrFun he (e.val, false)
  · funext d
    apply isEmbedding_equatorBraneParam.injective
    simpa only [nativeStageParam, dite_eq_right d.property] using congrFun he d.val

private theorem stage_mfderiv_eval (s : Finset E) (p : NativeStageCarrier s)
    (v : TangentSpace (nativeStageModel s) p) (e : (↑s : Type)) :
    mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p v (e.val, false) = v.1 e := by
  let ev : NativeStageCarrier s → UnitSphere := fun q ↦ q.1 e
  have he : (fun x : Dart E → UnitSphere ↦ x (e.val, false)) ∘ nativeStageParam s = ev := by
    funext q
    simp only [Function.comp_apply, nativeStageParam, dite_eq_left e.property,
      Bool.false_eq_true, ite_false, ev]
  have hf := (contMDiff_nativeStageParam s).mdifferentiableAt (by simp) (x := p)
  rw [← mfderiv_sphereComponent hf (e.val, false) v, he]
  have hd := (TauCeti.hasMFDerivAt_apply (I := fun _ : (↑s : Type) ↦ 𝓡 2) e p.1).comp
    p (hasMFDerivAt_fst (I := sphereProductModel (↑s : Type))
      (I' := ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1) p)
  exact DFunLike.congr_fun hd.mfderiv v

private theorem stage_mfderiv_equator (s : Finset E) (p : NativeStageCarrier s)
    (v : TangentSpace (nativeStageModel s) p) (d : StageEquatorDart s) :
    mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p v d.val =
      mfderiv (𝓡 1) (𝓡 2) equatorBraneParam (p.2 d) (v.2 d) := by
  let ev : NativeStageCarrier s → Circle := fun q ↦ q.2 d
  have he : (fun x : Dart E → UnitSphere ↦ x d.val) ∘ nativeStageParam s =
      equatorBraneParam ∘ ev := by
    funext q
    simp only [Function.comp_apply, nativeStageParam, dite_eq_right d.property, ev]
  have hf := (contMDiff_nativeStageParam s).mdifferentiableAt (by simp) (x := p)
  rw [← mfderiv_sphereComponent hf d.val v, he]
  have hd : HasMFDerivAt (nativeStageModel s) (𝓡 1) ev p
      ((ContinuousLinearMap.proj d).comp (ContinuousLinearMap.snd ℝ _ _)) :=
    (TauCeti.hasMFDerivAt_apply (I := fun _ : StageEquatorDart s ↦ 𝓡 1) d p.2).comp
      p (hasMFDerivAt_snd (I := sphereProductModel (↑s : Type))
        (I' := ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1) p)
  have h := mfderiv_comp_apply p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp)
    (x := ev p)) hd.mdifferentiableAt v
  rw [hd.mfderiv] at h
  exact h

private theorem stage_mfderiv_antidiagonal (s : Finset E) (p : NativeStageCarrier s)
    (v : TangentSpace (nativeStageModel s) p) (e : (↑s : Type)) :
    (mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p v (e.val, false),
      mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p v (e.val, true)) =
      mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 2)) (fun x : UnitSphere ↦ (x, -x))
        (p.1 e) (v.1 e) := by
  let ev : NativeStageCarrier s → UnitSphere := fun q ↦ q.1 e
  let read (q : Dart E → UnitSphere) := (q (e.val, false), q (e.val, true))
  let anti (x : UnitSphere) := (x, -x)
  have he : read ∘ nativeStageParam s = anti ∘ ev := by
    funext q
    simp only [Function.comp_apply, read, nativeStageParam, dite_eq_left e.property,
      Bool.false_eq_true, ite_false, ite_true, anti, ev]
  have h₀ := TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2)
    (e.val, false) (nativeStageParam s p)
  have h₁ := TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2)
    (e.val, true) (nativeStageParam s p)
  have hread : HasMFDerivAt Iₛ ((𝓡 2).prod (𝓡 2)) read (nativeStageParam s p)
      ((ContinuousLinearMap.proj (e.val, false)).prod (ContinuousLinearMap.proj (e.val, true))) :=
    h₀.prodMk h₁
  have hf := (contMDiff_nativeStageParam s).mdifferentiableAt (by simp) (x := p)
  have hev : HasMFDerivAt (nativeStageModel s) (𝓡 2) ev p
      ((ContinuousLinearMap.proj e).comp (ContinuousLinearMap.fst ℝ _ _)) :=
    (TauCeti.hasMFDerivAt_apply (I := fun _ : (↑s : Type) ↦ 𝓡 2) e p.1).comp
      p (hasMFDerivAt_fst (I := sphereProductModel (↑s : Type))
        (I' := ModelWithCorners.pi fun _ : StageEquatorDart s ↦ 𝓡 1) p)
  have ha : MDifferentiableAt (𝓡 2) ((𝓡 2).prod (𝓡 2)) anti (ev p) :=
    isLagrangianEmbedding_antidiagonal.isImmersion.contMDiff.mdifferentiableAt (by simp)
  calc
    _ = mfderiv (nativeStageModel s) ((𝓡 2).prod (𝓡 2)) (read ∘ nativeStageParam s) p v := by
      have h := mfderiv_comp_apply p hread.mdifferentiableAt hf v
      rw [hread.mfderiv] at h
      exact h.symm
    _ = mfderiv (nativeStageModel s) ((𝓡 2).prod (𝓡 2)) (anti ∘ ev) p v := by rw [he]
    _ = _ := by
      have h := mfderiv_comp_apply p ha hev.mdifferentiableAt v
      rw [hev.mfderiv] at h
      exact h

theorem injective_mfderiv_nativeStageParam (s : Finset E) (p : NativeStageCarrier s) :
    Injective (mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p) := by
  intro v w h
  apply Prod.ext
  · funext e
    have he := congrFun h (e.val, false)
    rwa [stage_mfderiv_eval, stage_mfderiv_eval] at he
  · funext d
    apply TiltedTorus.equatorParam_injective_derivative (p.2 d)
    have hd := congrFun h d.val
    rwa [stage_mfderiv_equator, stage_mfderiv_equator] at hd

private theorem equatorBraneParam_isotropic (c : Circle) (u v : TangentSpace (𝓡 1) c) :
    sphereAreaForm.eval₂ (equatorBraneParam c)
      (mfderiv (𝓡 1) (𝓡 2) equatorBraneParam c u)
      (mfderiv (𝓡 1) (𝓡 2) equatorBraneParam c v) = 0 := by
  have he := congrArg (fun f ↦ f ![u, v]) (congrFun circle_pullback_area c)
  change sphereAreaForm.val (equatorBraneParam c)
    ![mfderiv (𝓡 1) (𝓡 2) equatorBraneParam c u, mfderiv (𝓡 1) (𝓡 2) equatorBraneParam c v] = 0
  rw [mpullback_apply] at he
  have hu : (fun j : Fin 2 ↦ mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion c (![u, v] j)) =
      ![mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion c u,
        mfderiv (𝓡 1) (𝓡 2) roundCircleInclusion c v] := by
    funext j
    fin_cases j <;> rfl
  simpa [hu, equatorBraneParam] using he

theorem nativeStageParam_isotropic (s : Finset E) :
    (ωₛ).IsIsotropicMap (nativeStageModel s) (nativeStageParam s) := by
  rw [SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff]
  intro p u v
  rw [sphereProductForm_eval, Fintype.sum_prod_type]
  let area (x : UnitSphere) (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := sphereAreaForm.eval₂ x v w
  let du : Dart E → EuclideanSpace ℝ (Fin 2) :=
    mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p u
  let dv : Dart E → EuclideanSpace ℝ (Fin 2) :=
    mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p v
  change (∑ e : E, ∑ b : Bool, area (nativeStageParam s p (e, b)) (du (e, b)) (dv (e, b))) = 0
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : e ∈ s
  · let es : (↑s : Type) := ⟨e, he⟩
    have h := SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1
      isLagrangianEmbedding_antidiagonal.isLagrangianMap.isIsotropicMap (p.1 es) (u.1 es) (v.1 es)
    rw [← stage_mfderiv_antidiagonal s p u es, ← stage_mfderiv_antidiagonal s p v es,
      SmoothTwoForm.eval₂_prod] at h
    have h₀ : nativeStageParam s p (e, false) = p.1 es := by
      simp only [nativeStageParam, dite_eq_left he, Bool.false_eq_true, ite_false, es]
    have h₁ : nativeStageParam s p (e, true) = -p.1 es := by
      simp only [nativeStageParam, dite_eq_left he, ite_true, es]
    rw [Fintype.sum_bool, add_comm, h₀, h₁]
    exact h
  · apply Finset.sum_eq_zero
    intro b _
    let d : StageEquatorDart s := ⟨(e, b), he⟩
    have hp : nativeStageParam s p (e, b) = equatorBraneParam (p.2 d) := dite_eq_right he
    rw [hp]
    change area (equatorBraneParam (p.2 d))
      (mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p u d.val)
      (mfderiv (nativeStageModel s) Iₛ (nativeStageParam s) p v d.val) = 0
    rw [stage_mfderiv_equator s p u d, stage_mfderiv_equator s p v d]
    exact equatorBraneParam_isotropic (p.2 d) (u.2 d) (v.2 d)

private def activeDartEquiv (s : Finset E) : (Dart (↑s : Type)) ≃ {d : Dart E // d.1 ∈ s} where
  toFun d := ⟨(d.1.val, d.2), d.1.property⟩
  invFun d := (⟨d.val.1, d.property⟩, d.val.2)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

private theorem nativeStage_half_dimension (s : Finset E) :
    2 * Module.finrank ℝ ((s → EuclideanSpace ℝ (Fin 2)) ×
      (StageEquatorDart s → EuclideanSpace ℝ (Fin 1))) =
        Module.finrank ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) := by
  let A := {d : Dart E // d.1 ∈ s}
  have hSplit : Fintype.card A + Fintype.card (StageEquatorDart s) = Fintype.card (Dart E) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun d : Dart E ↦ d.1 ∈ s))
  have hActive : Fintype.card A = Fintype.card (↑s : Type) * 2 := by
    calc
      _ = Fintype.card (Dart (↑s : Type)) := Fintype.card_congr (activeDartEquiv s).symm
      _ = _ := by simp only [Dart, Fintype.card_prod, Fintype.card_bool]
  rw [hActive] at hSplit
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
    Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Nat.mul_one]
  exact (Nat.mul_comm 2 _).trans (congrArg (fun n : ℕ ↦ n * 2) hSplit)

theorem nativeStageParam_isLagrangianEmbedding (s : Finset E) :
    (ωₛ).IsLagrangianEmbedding (nativeStageModel s) (nativeStageParam s) :=
  (nativeStageParam_isotropic s).isLagrangianEmbedding_of_finrank
    ⟨(contMDiff_nativeStageParam s).isImmersion_of_injective_mfderiv (by simp)
      (injective_mfderiv_nativeStageParam s),
      ((contMDiff_nativeStageParam s).continuous.isClosedEmbedding
        (injective_nativeStageParam s)).isEmbedding⟩ (nativeStage_half_dimension s)

/-- The actual smooth compact brane presentation of a literal edge stage. -/
def nativeStageBrane (s : Finset E) : BraneData Iₛ (Dart E → UnitSphere) where
  modelSpace := (s → EuclideanSpace ℝ (Fin 2)) × (StageEquatorDart s → EuclideanSpace ℝ (Fin 1))
  chartSpace := ModelProd (ModelPi fun _ : (↑s : Type) ↦ EuclideanSpace ℝ (Fin 2))
    (ModelPi fun _ : StageEquatorDart s ↦ EuclideanSpace ℝ (Fin 1))
  model := nativeStageModel s
  carrier := NativeStageCarrier s
  embedding := nativeStageParam s

theorem nativeStageBrane_support (s : Finset E) : (nativeStageBrane s).support = edgeStage s :=
  range_nativeStageParam s

theorem nativeStageBrane_valid (s : Finset E) : (nativeStageBrane s).Valid ωₛ := by
  refine ⟨?_, nativeStageParam_isLagrangianEmbedding s, ?_⟩
  · change IsManifold (nativeStageModel s) ∞ (NativeStageCarrier s)
    infer_instance
  · change IsCompact (range (nativeStageParam s))
    exact isCompact_range (contMDiff_nativeStageParam s).continuous

end JainFirst.Pairwise
