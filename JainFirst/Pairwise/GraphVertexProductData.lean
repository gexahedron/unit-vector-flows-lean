module

public import JainFirst.Pairwise.TrineReindexedData
public import JainFirst.Unconditional.PSS.NarySplitVertex
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The actual vertex-product datum, with the original factor Hamiltonians
and time-dependent structures. No parameter, weight or count is selected. -/

public noncomputable section

open Bundle Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer TrineReindex Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "ι" => vertexDartEquiv G φ
local notation "M" => (Dart E → UnitSphere)
local notation "N" => (Fin 3 → UnitSphere)
local notation "Iₘ" => sphereProductModel (Dart E)
local notation "J" => sphereProductModel (Fin 3)
local notation "X" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => (Fin 3 → EuclideanSpace ℝ (Fin 2))

private def vertexBlockProjection (v : V) : X →L[ℝ] Y :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (ι ⟨v,i⟩)

private def vertexBlockInjection (v : V) : Y →L[ℝ] X := by
  classical
  exact ContinuousLinearMap.pi fun d ↦
    if ((ι).symm d).1 = v then ContinuousLinearMap.proj ((ι).symm d).2 else 0

omit [Fintype V] [Fintype E] in
private theorem vertexBlockInjection_apply (v r : V) (w : Y) (i : Fin 3) :
    vertexBlockInjection G φ v w (ι ⟨r,i⟩) = @ite _ (r = v) (Classical.propDecidable _) (w i) 0 := by
  classical
  by_cases h : r = v <;> simp [vertexBlockInjection, h]

private def vertexBlockInsert (v : V) (x : M) (y : N) : M := by
  classical
  exact fun d ↦ if ((ι).symm d).1 = v then y ((ι).symm d).2 else x d

omit [Fintype V] [Fintype E] in
private theorem vertexBlockInsert_restrict (v : V) (x : M) :
    vertexBlockInsert G φ v x (blockRestrict ι v x) = x := by
  classical
  funext d
  unfold vertexBlockInsert blockRestrict
  split_ifs with h
  · have he : (⟨v,((ι).symm d).2⟩ : Σ _ : V, Fin 3) = (ι).symm d := by
      cases h
      rfl
    rw [he, Equiv.apply_symm_apply]
  · rfl

omit [Fintype V] in
private theorem vertexBlockInsert_smooth (v : V) :
    ContMDiff ((Iₘ).prod J) Iₘ ∞ (Function.uncurry (vertexBlockInsert G φ v)) := by
  classical
  apply contMDiff_pi_iff.mpr
  intro d
  change ContMDiff ((Iₘ).prod J) (𝓡 2) ∞
    (fun q : M × N ↦ if ((ι).symm d).1 = v then q.2 ((ι).symm d).2 else q.1 d)
  by_cases h : ((ι).symm d).1 = v
  · simp only [ite_eq_left h]
    exact (contMDiff_apply (Ii := fun _ : Fin 3 ↦ 𝓡 2)).comp contMDiff_snd
  · simp only [ite_eq_right h]
    exact (contMDiff_apply (Ii := fun _ : Dart E ↦ 𝓡 2)).comp contMDiff_fst

omit [Fintype V] in
private theorem vertexBlockInsert_derivative (v : V) (x : M) (y : N) :
    mfderiv J Iₘ (vertexBlockInsert G φ v x) y = vertexBlockInjection G φ v := by
  classical
  change mfderiv J Iₘ (vertexBlockInsert G φ v x) y =
    ContinuousLinearMap.pi (fun d ↦
      if ((ι).symm d).1 = v then ContinuousLinearMap.proj ((ι).symm d).2 else 0)
  apply (TauCeti.hasMFDerivAt_pi (I := fun _ : Dart E ↦ 𝓡 2)
    (f := vertexBlockInsert G φ v x) (y := y)
    (f' := fun d : Dart E ↦
      if ((ι).symm d).1 = v then
        (ContinuousLinearMap.proj ((ι).symm d).2 : Y →L[ℝ] EuclideanSpace ℝ (Fin 2))
      else 0) ?_).mfderiv
  intro d
  by_cases h : ((ι).symm d).1 = v
  · have heq : (fun z : N ↦ vertexBlockInsert G φ v x z d) =
        (fun z : N ↦ z ((ι).symm d).2) := by
      funext z
      simp [vertexBlockInsert, h]
    rw [heq]
    simp only [ite_eq_left h]
    exact TauCeti.hasMFDerivAt_apply (I := fun _ : Fin 3 ↦ 𝓡 2) ((ι).symm d).2 y
  · have heq : (fun z : N ↦ vertexBlockInsert G φ v x z d) =
        (fun _ : N ↦ x d) := by
      funext z
      simp [vertexBlockInsert, h]
    rw [heq]
    simp only [ite_eq_right h]
    exact hasMFDerivAt_const (I := J) (I' := 𝓡 2) (x d) y

private def vertexBlockEndomorphism (D : V → StripData trineProductForm) (q : ℝ × M) :
    TangentSpace Iₘ q.2 →L[ℝ] TangentSpace Iₘ q.2 :=
  ∑ v : V, (vertexBlockInjection G φ v).comp
    (((piData (D v)).complexStructure.tangentEndomorphism (q.1,blockRestrict ι v q.2)).comp
      (vertexBlockProjection G φ v))

private theorem vertexBlockEndomorphism_apply (D : V → StripData trineProductForm)
    (t : ℝ) (x : M) (w : TangentSpace Iₘ x) (v : V) (i : Fin 3) :
    vertexBlockEndomorphism G φ D (t,x) w (ι ⟨v,i⟩) =
      (piData (D v)).complexStructure.tangentEndomorphism (t,blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v,j⟩)) i := by
  classical
  unfold vertexBlockEndomorphism
  rw [_root_.sum_apply, Finset.sum_apply]
  change (∑ u : V, vertexBlockInjection G φ u
    ((piData (D u)).complexStructure.tangentEndomorphism (t,blockRestrict ι u x)
      (vertexBlockProjection G φ u w)) (ι ⟨v,i⟩)) = _
  simp only [vertexBlockInjection_apply]
  simp [vertexBlockProjection]

private theorem vertexBlockEndomorphism_restrict (D : V → StripData trineProductForm)
    (t : ℝ) (x : M) (w : TangentSpace Iₘ x) (v : V) :
    (fun i ↦ vertexBlockEndomorphism G φ D (t,x) w (ι ⟨v,i⟩)) =
      (piData (D v)).complexStructure.tangentEndomorphism (t,blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v,j⟩)) :=
  funext fun i ↦ vertexBlockEndomorphism_apply G φ D t x w v i

private theorem vertexBlockEndomorphism_smooth (D : V → StripData trineProductForm) :
    ContMDiff (𝓘(ℝ).prod Iₘ) ((Iₘ).prod 𝓘(ℝ, X →L[ℝ] X)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (X →L[ℝ] X)
        (E := fun x : M ↦ TangentSpace Iₘ x →L[ℝ] TangentSpace Iₘ x) q.2
        (vertexBlockEndomorphism G φ D q)) := by
  apply (TauCeti.contMDiff_hom_bundle_prod_iff _).mpr
  have hbase : ContMDiff (𝓘(ℝ).prod (Iₘ).tangent) Iₘ ∞
      (fun q : ℝ × TangentBundle Iₘ M ↦ q.2.proj) :=
    (contMDiff_proj (TangentSpace Iₘ)).comp contMDiff_snd
  have hblock (v : V) : ContMDiff (𝓘(ℝ).prod (Iₘ).tangent) (Iₘ).tangent ∞
      (fun q : ℝ × TangentBundle Iₘ M ↦
        TotalSpace.mk' X (E := TangentSpace Iₘ) q.2.proj ((vertexBlockInjection G φ v)
          ((piData (D v)).complexStructure.tangentEndomorphism
            (q.1,blockRestrict ι v q.2.proj) (vertexBlockProjection G φ v q.2.2)))) := by
    have hr := ((contMDiff_blockRestrict ι v).contMDiff_tangentMap (n := ∞) (by simp)).comp
      (contMDiff_snd : ContMDiff (𝓘(ℝ).prod (Iₘ).tangent) (Iₘ).tangent ∞
        (Prod.snd : ℝ × TangentBundle Iₘ M → TangentBundle Iₘ M))
    have hj := ((piData (D v)).complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_fst.prodMk ((contMDiff_blockRestrict ι v).comp hbase))).clm_bundle_apply hr
    have hi := (vertexBlockInsert_smooth G φ v).contMDiff_tangentMap_family (n := ∞) (by simp)
    have h := hi.comp (hbase.prodMk hj)
    refine h.congr ?_
    intro q
    simp only [Function.comp_apply, tangentMap]
    rw [vertexBlockInsert_derivative G φ v q.2.proj (blockRestrict ι v q.2.proj)]
    rw [vertexBlockInsert_restrict G φ v q.2.proj]
    rw [mfderiv_blockRestrict_apply ι v q.2.proj q.2.2]
    rfl
  have hs := ContMDiff.sum_sectionAlong (F := X) (V := TangentSpace Iₘ) (n := ∞)
    Finset.univ
    (fun v (q : ℝ × TangentBundle Iₘ M) ↦ (vertexBlockInjection G φ v)
      ((piData (D v)).complexStructure.tangentEndomorphism
        (q.1,blockRestrict ι v q.2.proj) (vertexBlockProjection G φ v q.2.2)))
    hbase (fun v _ ↦ hblock v)
  refine hs.congr ?_
  intro q
  dsimp only [vertexBlockEndomorphism]
  congr 1
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro u hu
  rfl

private def vertexProductComplexFamily (D : V → StripData trineProductForm) :
    ContMDiffAlmostComplexStructureFamily Iₘ M 𝓘(ℝ) ℝ ⊤ :=
  .ofContMDiff (vertexBlockEndomorphism G φ D) (vertexBlockEndomorphism_smooth G φ D) (by
    rintro ⟨t,x⟩ w
    funext d
    obtain ⟨⟨v,i⟩,rfl⟩ := (ι).surjective d
    rw [vertexBlockEndomorphism_apply, vertexBlockEndomorphism_restrict]
    exact congrFun ((piData (D v)).complexStructure.tangentEndomorphism_apply_apply
      (t,blockRestrict ι v x) (fun j ↦ w (ι ⟨v,j⟩))) i)

/-- The literal vertex product of the supplied actual local data. -/
def vertexProductStripData (D : V → StripData trineProductForm) :
    StripData (sphereProductForm (Dart E)) where
  hamiltonian := ⟨fun q ↦ ∑ v, (piData (D v)).hamiltonian (q.1,blockRestrict ι v q.2),
    ContMDiff.sum fun v _ ↦ (piData (D v)).hamiltonian.contMDiff.comp
      (contMDiff_fst.prodMk ((contMDiff_blockRestrict ι v).comp contMDiff_snd))⟩
  complexStructure := vertexProductComplexFamily G φ D
  tame t x w hw := by
    change 0 < (sphereProductForm (Dart E)).eval₂ x w (vertexBlockEndomorphism G φ D (t,x) w)
    rw [sphereProductForm_eval_blocks ι]
    simp_rw [vertexBlockEndomorphism_restrict]
    have hnonneg (v : V) : 0 ≤ (sphereProductForm (Fin 3)).eval₂ (blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v,j⟩))
        ((piData (D v)).complexStructure.tangentEndomorphism (t,blockRestrict ι v x)
          (fun j ↦ w (ι ⟨v,j⟩))) := by
      by_cases h : (fun j ↦ w (ι ⟨v,j⟩)) = 0
      · simpa only [h, SmoothBundleForm.eval₂_zero_left] using (le_refl (0 : ℝ))
      · exact ((piData (D v)).tame t (blockRestrict ι v x) _ h).le
    obtain ⟨d,hd⟩ := Function.ne_iff.mp hw
    obtain ⟨⟨v,i⟩,rfl⟩ := (ι).surjective d
    have hv : (fun j ↦ w (ι ⟨v,j⟩)) ≠ 0 := fun h ↦ hd (congrFun h i)
    exact Finset.sum_pos' (fun v _ ↦ hnonneg v)
      ⟨v,Finset.mem_univ _,(piData (D v)).tame t (blockRestrict ι v x) _ hv⟩
  invariant t x w z := by
    change (sphereProductForm (Dart E)).eval₂ x
      (vertexBlockEndomorphism G φ D (t,x) w) (vertexBlockEndomorphism G φ D (t,x) z) = _
    rw [sphereProductForm_eval_blocks ι, sphereProductForm_eval_blocks ι]
    simp_rw [vertexBlockEndomorphism_restrict]
    exact Finset.sum_congr rfl fun v _ ↦ (piData (D v)).invariant t (blockRestrict ι v x) _ _

private theorem vertexProductHamiltonian_read (D : V → StripData trineProductForm)
    (t : ℝ) (x : M) :
    (vertexProductStripData G φ D).hamiltonian (t,x) =
      ∑ v, (piData (D v)).hamiltonian (t,blockRestrict ι v x) := rfl

/-- No normalization or additive Hamiltonian correction is introduced. -/
theorem vertexProductStripData_hamiltonian (D : V → StripData trineProductForm)
    (t : ℝ) (x : M) :
    (vertexProductStripData G φ D).hamiltonian (t,x) =
      ∑ v, (piData (D v)).hamiltonian (t,blockRestrict ι v x) := by
  exact vertexProductHamiltonian_read G φ D t x

/-- The global derivative reads the same actual time-dependent structure on each vertex block. -/
theorem vertexProductStripData_structure (D : V → StripData trineProductForm)
    (t : ℝ) (x : M) (w : TangentSpace Iₘ x) (v : V) (i : Fin 3) :
    (vertexProductStripData G φ D).complexStructure.tangentEndomorphism (t,x) w (ι ⟨v,i⟩) =
      (piData (D v)).complexStructure.tangentEndomorphism (t,blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v,j⟩)) i := by
  change vertexBlockEndomorphism G φ D (t,x) w (ι ⟨v,i⟩) = _
  exact vertexBlockEndomorphism_apply G φ D t x w v i

end JainFirst.Pairwise.GraphCoefficients
