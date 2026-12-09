module

public import JainFirst.Pairwise.NativeCylindricalEndsLagrangian
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The selected edge and every remaining original dart

The compact factor of the cylindrical operator is a pair of selected spheres
followed by all remaining spheres. These are literal coordinates of the
original `Dart E` ambient. The inverse, both differentials, and equality of the
whole equal-area forms are proved here; no chosen reindexing or wanted form
identity is an input. Points at either pole and an empty remaining dart type
are included.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalReindex

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] [DecidableEq E]

abbrev RemainingDart (e : E) := {d : Dart E // d.1 ≠ e}

abbrev Compact (e : E) :=
  (UnitSphere × UnitSphere) × (RemainingDart e → UnitSphere)

abbrev compactModel (e : E) :=
  ((𝓡 2).prod (𝓡 2)).prod (sphereProductModel (RemainingDart e))

abbrev compactForm (e : E) : SmoothTwoForm (compactModel e) (Compact e) :=
  (SmoothTwoForm.prod sphereAreaForm sphereAreaForm).prod
    (sphereProductForm (RemainingDart e))

local notation "Iπ" => sphereProductModel (Dart E)

/-- Read the actual selected pair and every other original dart. -/
def coordinates (e : E) (x : Dart E → UnitSphere) : Compact e :=
  (nativeEndPairRead e x, fun d ↦ x d.val)

/-- Insert the selected pair back in its two original dart positions. -/
def assemble (e : E) (p : Compact e) (d : Dart E) : UnitSphere :=
  if h : d.1 = e then
    if d.2 then p.1.2 else p.1.1
  else p.2 ⟨d, h⟩

omit [Fintype E] in
@[simp] theorem coordinates_assemble (e : E) (p : Compact e) :
    coordinates e (assemble e p) = p := by
  apply Prod.ext
  · apply Prod.ext <;> simp [coordinates, nativeEndPairRead, assemble]
  · funext d
    simp only [coordinates, assemble, dite_eq_right d.property]

omit [Fintype E] in
@[simp] theorem assemble_coordinates (e : E) (x : Dart E → UnitSphere) :
    assemble e (coordinates e x) = x := by
  funext d
  rcases d with ⟨f, b⟩
  by_cases hf : f = e
  · subst f
    cases b <;> simp [assemble, coordinates, nativeEndPairRead]
  · simp [assemble, coordinates, hf]

theorem contMDiff_coordinates (e : E) :
    ContMDiff Iπ (compactModel e) ∞ (coordinates e) := by
  exact (contMDiff_nativeEndPairRead e).prodMk
    (contMDiff_pi_iff.mpr fun _ ↦ contMDiff_apply)

theorem contMDiff_assemble (e : E) :
    ContMDiff (compactModel e) Iπ ∞ (assemble e) := by
  have hpair : ContMDiff (compactModel e) ((𝓡 2).prod (𝓡 2)) ∞
      (fun p : Compact e ↦ p.1) := contMDiff_fst
  have hleft : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞
      (Prod.fst : UnitSphere × UnitSphere → UnitSphere) := contMDiff_fst
  have hright : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡 2) ∞
      (Prod.snd : UnitSphere × UnitSphere → UnitSphere) := contMDiff_snd
  have hrest : ContMDiff (compactModel e) (sphereProductModel (RemainingDart e)) ∞
      (fun p : Compact e ↦ p.2) := contMDiff_snd
  have happ (d : RemainingDart e) :
      ContMDiff (sphereProductModel (RemainingDart e)) (𝓡 2) ∞
        (fun q : RemainingDart e → UnitSphere ↦ q d) := contMDiff_apply
  apply (contMDiff_pi_iff (Ii := fun _ : Dart E ↦ 𝓡 2)).mpr
  intro d
  by_cases hd : d.1 = e
  · by_cases hb : d.2 = true
    · convert! (transparency := .all) (postTransparency := .all)
        (hright.comp hpair) using 0;
        simp only [assemble, dite_eq_left hd, ite_eq_left hb, Function.comp_def]
    · convert! (transparency := .all) (postTransparency := .all)
        (hleft.comp hpair) using 0;
        simp only [assemble, dite_eq_left hd, ite_eq_right hb, Function.comp_def]
  · convert! (transparency := .all) (postTransparency := .all)
      ((happ ⟨d, hd⟩).comp hrest) using 0;
      simp only [assemble, dite_eq_right hd, Function.comp_def]

/-- The entire native compact ambient, not a local chart or nonpolar subset. -/
def coordinateDiffeomorph (e : E) :
    (Dart E → UnitSphere) ≃ₘ⟮Iπ, compactModel e⟯ Compact e where
  toFun := coordinates e
  invFun := assemble e
  left_inv := assemble_coordinates e
  right_inv := coordinates_assemble e
  contMDiff_toFun := contMDiff_coordinates e
  contMDiff_invFun := contMDiff_assemble e

@[simp] theorem coordinateDiffeomorph_apply (e : E) (x : Dart E → UnitSphere) :
    coordinateDiffeomorph e x = coordinates e x := rfl

@[simp] theorem coordinateDiffeomorph_symm_apply (e : E) (p : Compact e) :
    (coordinateDiffeomorph e).symm p = assemble e p := rfl

/-- Its differential is exactly the same coordinate extraction. -/
theorem coordinates_derivative (e : E) (x : Dart E → UnitSphere)
    (v : TangentSpace Iπ x) :
    mfderiv Iπ (compactModel e) (coordinates e) x v =
      ((v (e, false), v (e, true)), fun d : RemainingDart e ↦ v d.val) := by
  have hr : ContMDiff Iπ (sphereProductModel (RemainingDart e)) ∞
      (fun x : Dart E → UnitSphere ↦ fun d : RemainingDart e ↦ x d.val) :=
    contMDiff_pi_iff.mpr fun _ ↦ contMDiff_apply
  unfold coordinates
  rw [mfderiv_prodMk ((contMDiff_nativeEndPairRead e).mdifferentiableAt (by simp))
    (hr.mdifferentiableAt (by simp))]
  change (mfderiv Iπ ((𝓡 2).prod (𝓡 2)) (nativeEndPairRead e) x v,
      mfderiv Iπ (sphereProductModel (RemainingDart e))
        (fun x : Dart E → UnitSphere ↦ fun d : RemainingDart e ↦ x d.val) x v) = _
  rw [mfderiv_nativeEndPairRead]
  congr 1
  exact DFunLike.congr_fun
    (TauCeti.mfderiv_precomp (I := fun _ : Dart E ↦ 𝓡 2)
      (M := fun _ : Dart E ↦ UnitSphere) (fun d : RemainingDart e ↦ d.val) x) v

/-- The inverse differential inserts the same two selected tangent vectors
and fixes every other original tangent coordinate. -/
theorem assemble_derivative (e : E) (p : Compact e)
    (v : TangentSpace (compactModel e) p) :
    mfderiv (compactModel e) Iπ (assemble e) p v =
      fun d : Dart E ↦ if h : d.1 = e then
        if d.2 then v.1.2 else v.1.1
      else v.2 ⟨d, h⟩ := by
  have hA : MDifferentiableAt (compactModel e) Iπ (assemble e) p :=
    (contMDiff_assemble e).mdifferentiableAt (by simp)
  have heval (d : Dart E) :
      mfderiv (compactModel e) Iπ (assemble e) p v d =
        mfderiv (compactModel e) (𝓡 2) (fun q : Compact e ↦ assemble e q d) p v := by
    have h := mfderiv_comp_apply (I' := Iπ) p
      (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 2)
        d (assemble e p)).mdifferentiableAt hA v
    convert! (transparency := .all) (postTransparency := .all) h.symm using 0
    simp only [TauCeti.mfderiv_apply, Function.comp_def]
    rfl
  funext d
  rw [heval d]
  by_cases he : d.1 = e
  · by_cases hb : d.2 = true
    · have hcomponent : (fun q : Compact e ↦ assemble e q d) =
          (Prod.snd : UnitSphere × UnitSphere → UnitSphere) ∘
            (Prod.fst : Compact e → UnitSphere × UnitSphere) := by
        funext q
        calc
          assemble e q d = q.1.2 := by
            simp only [assemble, dite_eq_left he, ite_eq_left hb]
          _ = ((Prod.snd : UnitSphere × UnitSphere → UnitSphere) ∘
            (Prod.fst : Compact e → UnitSphere × UnitSphere)) q := rfl
      have hproj : mfderiv (compactModel e) (𝓡 2)
          ((Prod.snd : UnitSphere × UnitSphere → UnitSphere) ∘
            (Prod.fst : Compact e → UnitSphere × UnitSphere)) p v = v.1.2 := by
        rw [mfderiv_comp_apply (I' := (𝓡 2).prod (𝓡 2)) p
          mdifferentiableAt_snd mdifferentiableAt_fst, mfderiv_snd, mfderiv_fst]
        rfl
      have hvalue : (mfderiv (compactModel e) (𝓡 2)
          (fun q : Compact e ↦ assemble e q d) p v : EuclideanSpace ℝ (Fin 2)) = v.1.2 :=
        (congrArg (fun f : Compact e → UnitSphere ↦
          (mfderiv (compactModel e) (𝓡 2) f p v : EuclideanSpace ℝ (Fin 2)))
            hcomponent).trans hproj
      simp only [dite_eq_left he, ite_eq_left hb]
      convert! (transparency := .all) (postTransparency := .all) hvalue using 0
    · have hcomponent : (fun q : Compact e ↦ assemble e q d) =
          (Prod.fst : UnitSphere × UnitSphere → UnitSphere) ∘
            (Prod.fst : Compact e → UnitSphere × UnitSphere) := by
        funext q
        calc
          assemble e q d = q.1.1 := by
            simp only [assemble, dite_eq_left he, ite_eq_right hb]
          _ = ((Prod.fst : UnitSphere × UnitSphere → UnitSphere) ∘
            (Prod.fst : Compact e → UnitSphere × UnitSphere)) q := rfl
      have hproj : mfderiv (compactModel e) (𝓡 2)
          ((Prod.fst : UnitSphere × UnitSphere → UnitSphere) ∘
            (Prod.fst : Compact e → UnitSphere × UnitSphere)) p v = v.1.1 := by
        rw [mfderiv_comp_apply (I' := (𝓡 2).prod (𝓡 2)) p
          mdifferentiableAt_fst mdifferentiableAt_fst, mfderiv_fst, mfderiv_fst]
        rfl
      have hvalue : (mfderiv (compactModel e) (𝓡 2)
          (fun q : Compact e ↦ assemble e q d) p v : EuclideanSpace ℝ (Fin 2)) = v.1.1 :=
        (congrArg (fun f : Compact e → UnitSphere ↦
          (mfderiv (compactModel e) (𝓡 2) f p v : EuclideanSpace ℝ (Fin 2)))
            hcomponent).trans hproj
      simp only [dite_eq_left he, ite_eq_right hb]
      convert! (transparency := .all) (postTransparency := .all) hvalue using 0
  · have hcomponent : (fun q : Compact e ↦ assemble e q d) =
        (fun q : RemainingDart e → UnitSphere ↦ q ⟨d, he⟩) ∘
          (Prod.snd : Compact e → (RemainingDart e → UnitSphere)) := by
      funext q
      calc
        assemble e q d = q.2 ⟨d, he⟩ := by
          simp only [assemble, dite_eq_right he]
        _ = ((fun q : RemainingDart e → UnitSphere ↦ q ⟨d, he⟩) ∘
          (Prod.snd : Compact e → (RemainingDart e → UnitSphere))) q := rfl
    have hproj : mfderiv (compactModel e) (𝓡 2)
        ((fun q : RemainingDart e → UnitSphere ↦ q ⟨d, he⟩) ∘
          (Prod.snd : Compact e → (RemainingDart e → UnitSphere))) p v = v.2 ⟨d, he⟩ := by
      rw [mfderiv_comp_apply (I' := sphereProductModel (RemainingDart e)) p
        (TauCeti.hasMFDerivAt_apply (I := fun _ : RemainingDart e ↦ 𝓡 2)
          ⟨d, he⟩ p.2).mdifferentiableAt mdifferentiableAt_snd,
        TauCeti.mfderiv_apply, mfderiv_snd]
      rfl
    have hvalue : (mfderiv (compactModel e) (𝓡 2)
        (fun q : Compact e ↦ assemble e q d) p v : EuclideanSpace ℝ (Fin 2)) = v.2 ⟨d, he⟩ :=
      (congrArg (fun f : Compact e → UnitSphere ↦
        (mfderiv (compactModel e) (𝓡 2) f p v : EuclideanSpace ℝ (Fin 2)))
          hcomponent).trans hproj
    simp only [dite_eq_right he]
    convert! (transparency := .all) (postTransparency := .all) hvalue using 0

private def selectedDartEquiv (e : E) : Bool ≃ {d : Dart E // d.1 = e} where
  toFun b := ⟨(e, b), rfl⟩
  invFun d := d.val.2
  left_inv _ := rfl
  right_inv d := by
    apply Subtype.ext
    exact Prod.ext d.property.symm rfl

/-- The product form splits on all actual coordinates. No area or form
identity is assumed, and the remaining product may be empty. -/
theorem coordinates_area (e : E) (x : Dart E → UnitSphere)
    (v w : TangentSpace Iπ x) :
    (compactForm e).eval₂ (coordinates e x)
        (mfderiv Iπ (compactModel e) (coordinates e) x v)
        (mfderiv Iπ (compactModel e) (coordinates e) x w) =
      (sphereProductForm (Dart E)).eval₂ x v w := by
  rw [coordinates_derivative, coordinates_derivative,
    SmoothTwoForm.eval₂_prod, SmoothTwoForm.eval₂_prod,
    sphereProductForm_eval, sphereProductForm_eval]
  let f (d : Dart E) : ℝ := sphereAreaForm.eval₂ (x d) (v d) (w d)
  change (f (e, false) + f (e, true)) + ∑ d : RemainingDart e, f d.val = ∑ d : Dart E, f d
  have hs : (∑ d : {d : Dart E // d.1 = e}, f d.val) = f (e, false) + f (e, true) := by
    rw [← Equiv.sum_comp (selectedDartEquiv e), Fintype.sum_bool]
    change f (e, true) + f (e, false) = _
    exact add_comm _ _
  have hp := Fintype.sum_subtype_add_sum_subtype (fun d : Dart E ↦ d.1 = e) f
  rw [hs] at hp
  exact hp

theorem coordinates_mpullback (e : E) :
    SmoothForm.mpullback (coordinates e) (contMDiff_coordinates e) (compactForm e) =
      sphereProductForm (Dart E) := by
  apply SmoothBundleForm.ext_eval₂
  intro x v w
  rw [SmoothForm.eval₂_mpullback]
  exact coordinates_area e x v w

/-- The inverse is equally a literal product-form identification. -/
theorem assemble_mpullback (e : E) :
    SmoothForm.mpullback (assemble e) (contMDiff_assemble e)
        (sphereProductForm (Dart E)) = compactForm e := by
  rw [← coordinates_mpullback e, SmoothForm.mpullback_mpullback]
  have hid : coordinates e ∘ assemble e = id := by
    funext p
    exact coordinates_assemble e p
  simp only [hid, SmoothForm.mpullback_id, LinearMap.id_apply]

end JainFirst.Pairwise.NativeCylindricalReindex
