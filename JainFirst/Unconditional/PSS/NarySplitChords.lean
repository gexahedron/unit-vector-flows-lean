module

public import JainFirst.Floer.SphereProduct
public import JainFirst.Floer.Strip
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-!
# Block-split Hamiltonians on a finite sphere product: chords

The ambient space is the literal sphere product `Δ → UnitSphere` with its literal product
form `sphereProductForm Δ`. A block decomposition is an equivalence
`ι : (Σ v, κ v) ≃ Δ` (for the vertex self pair of a cubic graph: `Δ = Dart E`, `κ v = Fin 3`,
`ι ⟨v, i⟩ = φ v i`). The restriction to the block `v` is `x ↦ (i ↦ x (ι ⟨v, i⟩))`, a map to the
literal factor product `κ v → UnitSphere` with its own literal form `sphereProductForm (κ v)`.

For a Hamiltonian that is the sum of factor Hamiltonians composed with the restrictions,
* `sphereProductForm_eval_blocks`: the product form is the sum of the factor forms on the
  restricted tangent vectors;
* `hamiltonianVectorField_blocks`: the Hamiltonian vector field restricted to block `v` is the
  factor Hamiltonian vector field;
* `blockChordEquiv`: the actual Hamiltonian chords with product boundary conditions are the
  families of actual factor chords.

No almost complex structure enters here.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {κ : V → Type} [∀ v, Fintype (κ v)] {Δ : Type} [Fintype Δ]
  (ι : (Σ v, κ v) ≃ Δ)

/-- Restriction of a point of the sphere product to the block `v`. -/
def blockRestrict (v : V) (x : Δ → UnitSphere) : κ v → UnitSphere := fun i ↦ x (ι ⟨v, i⟩)

/-- Evaluation of a family of block points at a sigma index. -/
def sigmaEval (y : ∀ v, κ v → UnitSphere) (p : Σ v, κ v) : UnitSphere := y p.1 p.2

/-- Assembly of a family of block points. -/
def blockAssemble (y : ∀ v, κ v → UnitSphere) : Δ → UnitSphere :=
  fun d ↦ sigmaEval y (ι.symm d)

theorem blockAssemble_apply (y : ∀ v, κ v → UnitSphere) (v : V) (i : κ v) :
    blockAssemble ι y (ι ⟨v, i⟩) = y v i := by
  unfold blockAssemble
  rw [Equiv.symm_apply_apply]
  rfl

theorem blockRestrict_assemble (y : ∀ v, κ v → UnitSphere) (v : V) :
    blockRestrict ι v (blockAssemble ι y) = y v :=
  funext fun i ↦ blockAssemble_apply ι y v i

theorem blockAssemble_restrict (x : Δ → UnitSphere) :
    blockAssemble ι (fun v ↦ blockRestrict ι v x) = x := by
  funext d
  simp only [blockRestrict, blockAssemble, sigmaEval, Sigma.eta, Equiv.apply_symm_apply]

theorem continuous_blockRestrict (v : V) : Continuous (blockRestrict ι v) :=
  continuous_pi fun i ↦ continuous_apply (ι ⟨v, i⟩)

/-- The restriction to a block as a continuous map. -/
def blockRestrictC (v : V) : C(Δ → UnitSphere, κ v → UnitSphere) :=
  ⟨blockRestrict ι v, continuous_blockRestrict ι v⟩

theorem contMDiff_blockRestrict (v : V) :
    ContMDiff (sphereProductModel Δ) (sphereProductModel (κ v)) ∞ (blockRestrict ι v) :=
  contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply

/-- The derivative of the restriction is the restriction of tangent vectors. -/
theorem mfderiv_blockRestrict_apply (v : V) (x : Δ → UnitSphere)
    (w : TangentSpace (sphereProductModel Δ) x) :
    mfderiv (sphereProductModel Δ) (sphereProductModel (κ v)) (blockRestrict ι v) x w =
      fun i ↦ w (ι ⟨v, i⟩) := by
  have h := TauCeti.mfderiv_precomp (I := fun _ : Δ ↦ 𝓡 2) (M := fun _ : Δ ↦ UnitSphere)
    (fun i : κ v ↦ ι ⟨v, i⟩) x
  exact congrArg (fun L ↦ L w) h

/-- The product form is the sum of the block forms on restricted tangent vectors. -/
theorem sphereProductForm_eval_blocks (x : Δ → UnitSphere)
    (a b : TangentSpace (sphereProductModel Δ) x) :
    (sphereProductForm Δ).eval₂ x a b =
      ∑ v, (sphereProductForm (κ v)).eval₂ (blockRestrict ι v x)
        (fun i ↦ a (ι ⟨v, i⟩)) (fun i ↦ b (ι ⟨v, i⟩)) := by
  rw [sphereProductForm_eval]
  simp_rw [sphereProductForm_eval]
  rw [← Equiv.sum_comp ι, Fintype.sum_sigma]
  rfl

section Hamiltonian

variable (H : ∀ v, (κ v → UnitSphere) → ℝ)
  (hH : ∀ v, ContMDiff (sphereProductModel (κ v)) 𝓘(ℝ) ∞ (H v))

/-- The factor Hamiltonian vector fields, read at a sigma index (non-dependent values). -/
def blockFieldComponent (x : Δ → UnitSphere) (p : Σ v, κ v) : EuclideanSpace ℝ (Fin 2) :=
  ((sphereProductForm (κ p.1)).hamiltonianVectorField (H p.1) (blockRestrict ι p.1 x) :
    κ p.1 → EuclideanSpace ℝ (Fin 2)) p.2

/-- The block-assembled factor Hamiltonian vector fields. -/
def blockHamiltonianField (x : Δ → UnitSphere) : TangentSpace (sphereProductModel Δ) x :=
  fun d ↦ blockFieldComponent ι H x (ι.symm d)

theorem blockHamiltonianField_apply (x : Δ → UnitSphere) (v : V) (i : κ v) :
    blockHamiltonianField ι H x (ι ⟨v, i⟩) =
      (sphereProductForm (κ v)).hamiltonianVectorField (H v) (blockRestrict ι v x) i := by
  unfold blockHamiltonianField
  rw [Equiv.symm_apply_apply]
  rfl

include hH in
/-- **Hamiltonian vector field of a block-split Hamiltonian.** -/
theorem hamiltonianVectorField_blocks (x : Δ → UnitSphere) (v : V) (i : κ v) :
    (sphereProductForm Δ).hamiltonianVectorField (fun y ↦ ∑ v, H v (blockRestrict ι v y)) x
      (ι ⟨v, i⟩) =
      (sphereProductForm (κ v)).hamiltonianVectorField (H v) (blockRestrict ι v x) i := by
  have hnd := (sphereProductForm_isSymplectic Δ).isNondegenerate
  have hdiff : ∀ v, MDifferentiable (sphereProductModel Δ) 𝓘(ℝ) (fun y ↦ H v (blockRestrict ι v y)) :=
    fun v ↦ ((hH v).comp (contMDiff_blockRestrict ι v)).mdifferentiable (by simp)
  have hX : (sphereProductForm Δ).IsHamiltonianVectorField
      (fun y ↦ ∑ v, H v (blockRestrict ι v y)) (blockHamiltonianField ι H) := by
    rw [SmoothTwoForm.isHamiltonianVectorField_iff]
    intro y w
    rw [sphereProductForm_eval_blocks ι, mvfderiv_fun_sum fun v _ ↦ hdiff v y,
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hfu : (fun y ↦ H u (blockRestrict ι u y)) = H u ∘ blockRestrict ι u := rfl
    rw [hfu, mvfderiv_comp_apply y ((hH u).mdifferentiable (by simp) _)
      ((contMDiff_blockRestrict ι u).mdifferentiable (by simp) _),
      mfderiv_blockRestrict_apply]
    have hres : (fun j ↦ blockHamiltonianField ι H y (ι ⟨u, j⟩)) =
        (sphereProductForm (κ u)).hamiltonianVectorField (H u) (blockRestrict ι u y) := by
      funext j
      exact blockHamiltonianField_apply ι H y u j
    rw [hres]
    exact ((sphereProductForm_isSymplectic (κ u)).isNondegenerate).eval₂_hamiltonianVectorField
      (H u) _ _
  rw [← hnd.isHamiltonianVectorField_iff_eq.1 hX]
  exact blockHamiltonianField_apply ι H x v i

end Hamiltonian

section Chords

variable (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) = c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
  {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)

omit [∀ v, Fintype (κ v)] in
theorem stripData_hamiltonian_contMDiff {κ' : Type} [Fintype κ']
    (B : StripData (sphereProductForm κ')) (t : ℝ) :
    ContMDiff (sphereProductModel κ') 𝓘(ℝ) ∞ (fun y ↦ B.hamiltonian (t, y)) :=
  B.hamiltonian.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

include hH in
/-- The literal product Hamiltonian vector field, restricted to a block, is the factor field. -/
theorem stripData_hamiltonianVectorField_blocks (t : ℝ) (x : Δ → UnitSphere) (v : V) (i : κ v) :
    (sphereProductForm Δ).hamiltonianVectorField (fun y ↦ P.hamiltonian (t, y)) x (ι ⟨v, i⟩) =
      (sphereProductForm (κ v)).hamiltonianVectorField (fun y ↦ (A v).hamiltonian (t, y))
        (blockRestrict ι v x) i := by
  have hfun : (fun y ↦ P.hamiltonian (t, y)) =
      fun y ↦ (∑ v, (fun v z ↦ (A v).hamiltonian (t, z)) v (blockRestrict ι v y)) + c := by
    funext y
    rw [hH t y, add_comm]
  rw [hfun, SmoothTwoForm.hamiltonianVectorField_add_const]
  exact hamiltonianVectorField_blocks ι (fun v z ↦ (A v).hamiltonian (t, z))
    (fun v ↦ stripData_hamiltonian_contMDiff (A v) t) x v i

omit [Fintype V] in
theorem chord_mdifferentiableAt {κ' : Type} [Fintype κ']
    {B : StripData (sphereProductForm κ')} {K₀ K₁ : Set (κ' → UnitSphere)}
    (c : HamiltonianChord B K₀ K₁) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ) (sphereProductModel κ') (c.val ∘ chordParameter) t :=
  (c.property.2.2.1.mdifferentiableOn (by simp)).mdifferentiableAt (Icc_mem_nhds ht.1 ht.2)

include hH hL₀ hL₁ in
/-- Restriction of an actual product chord to the block `v`. -/
def chordRestrict (v : V) (c : HamiltonianChord P L₀ L₁) :
    HamiltonianChord (A v) (T₀ v) (T₁ v) :=
  ⟨(blockRestrictC ι v).comp c.val, ((hL₀ _).1 c.property.1) v, ((hL₁ _).1 c.property.2.1) v,
    (contMDiff_blockRestrict ι v).comp_contMDiffOn c.property.2.2.1, fun t ht ↦ by
      have hc := chord_mdifferentiableAt c ht
      have hcomp : ((blockRestrictC ι v).comp c.val) ∘ chordParameter =
          blockRestrict ι v ∘ (c.val ∘ chordParameter) := rfl
      rw [hcomp, mfderiv_comp_apply t ((contMDiff_blockRestrict ι v).mdifferentiable
        (by simp) _) hc, mfderiv_blockRestrict_apply, c.property.2.2.2 t ht]
      funext i
      exact stripData_hamiltonianVectorField_blocks ι A P hH t _ v i⟩

theorem chordRestrict_val (v : V) (c : HamiltonianChord P L₀ L₁) (t : ChordInterval) :
    (chordRestrict ι A P hH hL₀ hL₁ v c).val t = blockRestrict ι v (c.val t) := rfl

include hH hL₀ hL₁ in
/-- Assembly of a family of actual factor chords into an actual product chord. -/
def chordAssemble (c : ∀ v, HamiltonianChord (A v) (T₀ v) (T₁ v)) :
    HamiltonianChord P L₀ L₁ := by
  refine ⟨⟨fun t ↦ blockAssemble ι (fun v ↦ (c v).val t), ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun d ↦ (continuous_apply (ι.symm d).2).comp (c (ι.symm d).1).val.continuous
  · refine (hL₀ _).2 fun v ↦ ?_
    change blockRestrict ι v (blockAssemble ι fun v ↦ (c v).val chordStart) ∈ T₀ v
    rw [blockRestrict_assemble]
    exact (c v).property.1
  · refine (hL₁ _).2 fun v ↦ ?_
    change blockRestrict ι v (blockAssemble ι fun v ↦ (c v).val chordFinish) ∈ T₁ v
    rw [blockRestrict_assemble]
    exact (c v).property.2.1
  · refine contMDiffOn_pi_iff.2 fun d ↦ ?_
    exact contMDiff_apply.comp_contMDiffOn (c (ι.symm d).1).property.2.2.1
  · intro t ht
    have hd : ∀ d, MDifferentiableAt 𝓘(ℝ) (𝓡 2)
        (fun s : ℝ ↦ blockAssemble ι (fun v ↦ (c v).val (chordParameter s)) d) t := fun d ↦
      ((contMDiff_apply (n := ∞) (Ii := fun _ : κ (ι.symm d).1 ↦ 𝓡 2)
        (i := (ι.symm d).2)).mdifferentiable (by simp) _).comp t
        (chord_mdifferentiableAt (c _) ht)
    change mfderiv 𝓘(ℝ) (sphereProductModel Δ)
      (fun s : ℝ ↦ blockAssemble ι (fun v ↦ (c v).val (chordParameter s))) t (1 : ℝ) = _
    rw [TauCeti.mfderiv_pi hd]
    funext d
    obtain ⟨⟨v, i⟩, rfl⟩ := ι.surjective d
    have hfun : (fun s : ℝ ↦ blockAssemble ι (fun v ↦ (c v).val (chordParameter s)) (ι ⟨v, i⟩)) =
        (fun y : κ v → UnitSphere ↦ y i) ∘ ((c v).val ∘ chordParameter) := by
      funext s
      exact congrFun (blockRestrict_assemble ι (fun v ↦ (c v).val (chordParameter s)) v) i
    have hc := chord_mdifferentiableAt (c v) ht
    have h0 : mfderiv 𝓘(ℝ) (𝓡 2)
        (fun s : ℝ ↦ blockAssemble ι (fun v ↦ (c v).val (chordParameter s)) (ι ⟨v, i⟩)) t =
        mfderiv 𝓘(ℝ) (𝓡 2) ((fun y : κ v → UnitSphere ↦ y i) ∘ ((c v).val ∘ chordParameter)) t := by
      rw [hfun]
    have h1 := mfderiv_comp_apply t ((contMDiff_apply (n := ∞) (Ii := fun _ : κ v ↦ 𝓡 2)
      (i := i)).mdifferentiable (by simp) _) hc (1 : ℝ)
    rw [TauCeti.mfderiv_apply] at h1
    refine (DFunLike.congr_fun h0 (1 : ℝ)).trans (h1.trans ?_)
    change mfderiv 𝓘(ℝ) (sphereProductModel (κ v)) ((c v).val ∘ chordParameter) t (1 : ℝ) i = _
    rw [(c v).property.2.2.2 t ht, stripData_hamiltonianVectorField_blocks ι A P hH]
    exact congrArg (fun y ↦ ((sphereProductForm (κ v)).hamiltonianVectorField
      (fun y ↦ (A v).hamiltonian (t, y)) y : κ v → EuclideanSpace ℝ (Fin 2)) i)
      (blockRestrict_assemble ι (fun v ↦ (c v).val (chordParameter t)) v).symm

include hH hL₀ hL₁ in
/-- **Chord bijection.** The actual product chords are the families of actual factor chords. -/
def blockChordEquiv : HamiltonianChord P L₀ L₁ ≃ ∀ v, HamiltonianChord (A v) (T₀ v) (T₁ v) where
  toFun c v := chordRestrict ι A P hH hL₀ hL₁ v c
  invFun c := chordAssemble ι A P hH hL₀ hL₁ c
  left_inv c := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change blockAssemble ι (fun v ↦ blockRestrict ι v (c.val t)) = c.val t
    exact blockAssemble_restrict ι _
  right_inv c := by
    funext v
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change blockRestrict ι v (blockAssemble ι fun v ↦ (c v).val t) = (c v).val t
    exact blockRestrict_assemble ι _ v

theorem blockChordEquiv_apply (c : HamiltonianChord P L₀ L₁) (v : V) :
    blockChordEquiv ι A P hH hL₀ hL₁ c v = chordRestrict ι A P hH hL₀ hL₁ v c := rfl

end Chords

end JainFirst.Unconditional.PSS
