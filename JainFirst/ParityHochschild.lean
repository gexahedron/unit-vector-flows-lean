module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Basic
import TauCeti.LinearAlgebra.TensorCoalgebra.Primitives
import Mathlib.Tactic.Abel

/-!
# Hochschild cohomology in the parity bar presentation

Hochschild cochains are homogeneous coderivations of the coaugmented bar coalgebra.
A Hochschild cochain of degree `p` has degree `p - 1` on the suspended bar coalgebra.
The differential is the commutator with the square-zero bar differential.
Coderivations can take nonzero values on the empty word, which gives the arity-zero component.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace JainFirst.ParityHochschild

variable {K B : Type*} [CommRing K] [CharP K 2] [AddCommGroup B] [Module K B]

private def onTensor (f : Module.End K B) : Module.End K (B ⊗[K] B) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f

/-- The unsigned co-Leibniz equation for a coderivation. In characteristic two it applies
in either parity. -/
def IsCoderivation (Δ : B →ₗ[K] B ⊗[K] B) (f : Module.End K B) : Prop :=
  Δ ∘ₗ f = onTensor f ∘ₗ Δ

/-- The full Hochschild cochains of a parity bar coalgebra in degree p. -/
def cochains (Δ : B →ₗ[K] B ⊗[K] B) (G : InternalGrading K B (ZMod 2)) (p : ZMod 2) :
    Submodule K (Module.End K B) where
  carrier := {f | IsCoderivation Δ f ∧
    ∀ q x, x ∈ G.piece q → f x ∈ G.piece (q + (p - 1))}
  zero_mem' := ⟨by simp [IsCoderivation, onTensor], fun _ _ _ ↦ Submodule.zero_mem _⟩
  add_mem' {f g} hf hg := by
    refine ⟨?_, fun q x hx ↦ Submodule.add_mem _ (hf.2 q x hx) (hg.2 q x hx)⟩
    dsimp only [IsCoderivation] at *
    rw [LinearMap.comp_add, hf.1, hg.1, ← LinearMap.add_comp]
    congr 1
    simp only [onTensor, TensorProduct.map_add_left, TensorProduct.map_add_right]
    abel
  smul_mem' r f hf := by
    refine ⟨?_, fun q x hx ↦ Submodule.smul_mem _ r (hf.2 q x hx)⟩
    dsimp only [IsCoderivation] at *
    rw [LinearMap.comp_smul, hf.1]
    simp only [onTensor, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      LinearMap.add_comp, LinearMap.smul_comp, smul_add]

private def bracket (b f : Module.End K B) : Module.End K B :=
  b ∘ₗ f + f ∘ₗ b

private theorem double_eq_zero {M : Type*} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  rw [← two_smul K, CharTwo.two_eq_zero (R := K), zero_smul]

private theorem onTensor_bracket (b f : Module.End K B) :
    onTensor (bracket b f) = bracket (onTensor b) (onTensor f) := by
  apply TensorProduct.ext'
  intro x y
  simp only [onTensor, bracket, LinearMap.add_apply, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, map_add, TensorProduct.add_tmul,
    TensorProduct.tmul_add]
  symm
  calc
    _ = (b (f x) ⊗ₜ[K] y + f (b x) ⊗ₜ[K] y + (x ⊗ₜ[K] b (f y) + x ⊗ₜ[K] f (b y))) +
        (f x ⊗ₜ[K] b y + f x ⊗ₜ[K] b y) + (b x ⊗ₜ[K] f y + b x ⊗ₜ[K] f y) := by
      abel
    _ = _ := by simp [double_eq_zero (K := K)]

private theorem bracket_coderivation {Δ : B →ₗ[K] B ⊗[K] B}
    {b f : Module.End K B} (hb : IsCoderivation Δ b) (hf : IsCoderivation Δ f) :
    IsCoderivation Δ (bracket b f) := by
  unfold IsCoderivation at *
  rw [bracket, LinearMap.comp_add, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    hb, hf, LinearMap.comp_assoc, LinearMap.comp_assoc, hf, hb,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.add_comp,
    ← bracket, ← onTensor_bracket, bracket]

variable {Δ : B →ₗ[K] B ⊗[K] B} {G : InternalGrading K B (ZMod 2)}

omit [CharP K 2] in
private theorem mem_cochains_iff (p : ZMod 2) (f : Module.End K B) :
    f ∈ cochains Δ G p ↔ IsCoderivation Δ f ∧
      ∀ q x, x ∈ G.piece q → f x ∈ G.piece (q + (p - 1)) :=
  Iff.rfl

/-- Bracketing with the bar differential raises Hochschild degree by one. -/
def differential (b : cochains Δ G (2 : ZMod 2)) (p : ZMod 2) :
    cochains Δ G p →ₗ[K] cochains Δ G (p + 1) where
  toFun f := ⟨bracket b.val f.val, by
    have hb := (mem_cochains_iff _ _).mp b.property
    have hf := (mem_cochains_iff _ _).mp f.property
    refine (mem_cochains_iff _ _).mpr ⟨bracket_coderivation hb.1 hf.1, ?_⟩
    intro q x hx
    change b.val (f.val x) + f.val (b.val x) ∈ _
    apply Submodule.add_mem
    · have he : q + (p - 1) + (2 - 1) = q + (p + 1 - 1) := by
        rw [show (2 - 1 : ZMod 2) = 1 by decide, add_assoc, sub_add_cancel,
          add_sub_cancel_right]
      rw [← he]
      exact hb.2 _ _ (hf.2 _ _ hx)
    · have he : q + (2 - 1) + (p - 1) = q + (p + 1 - 1) := by
        rw [show (2 - 1 : ZMod 2) = 1 by decide]
        abel
      rw [← he]
      exact hf.2 _ _ (hb.2 _ _ hx)⟩
  map_add' f g := Subtype.ext <| by
    change bracket b.val (f.val + g.val) = bracket b.val f.val + bracket b.val g.val
    simp only [bracket, LinearMap.comp_add, LinearMap.add_comp]
    abel
  map_smul' r f := Subtype.ext <| by
    change bracket b.val (r • f.val) = r • bracket b.val f.val
    simp only [bracket, LinearMap.comp_smul, LinearMap.smul_comp, smul_add]

/-- The Hochschild differential squares to zero if the bar differential does. -/
theorem differential_square (b : cochains Δ G (2 : ZMod 2))
    (hb : b.val ∘ₗ b.val = 0) (p : ZMod 2) (f : cochains Δ G p) :
    differential b (p + 1) (differential b p f) = 0 := by
  apply Subtype.ext
  change bracket b.val (bracket b.val f.val) = 0
  simp only [bracket, LinearMap.comp_add, LinearMap.add_comp]
  have hh : b.val ∘ₗ (b.val ∘ₗ f.val) = 0 := by
    rw [← LinearMap.comp_assoc, hb, LinearMap.zero_comp]
  rw [hh, LinearMap.comp_assoc, LinearMap.comp_assoc, hb, LinearMap.comp_zero,
    zero_add, add_zero, double_eq_zero (K := K)]

/-- The cochain complex of all parity-graded Hochschild cochains of a bar differential. -/
def complex (b : cochains Δ G (2 : ZMod 2)) (hb : b.val ∘ₗ b.val = 0) :
    CochainComplex (ModuleCat K) (ZMod 2) :=
  CochainComplex.of (fun p ↦ ModuleCat.of K (cochains Δ G p))
    (fun p ↦ ModuleCat.ofHom (differential b p)) <| by
      intro p
      apply ModuleCat.hom_ext
      exact LinearMap.ext (differential_square b hb p)

/-- Hochschild cohomology in parity p for the bar presentation. -/
abbrev cohomology (b : cochains Δ G (2 : ZMod 2)) (hb : b.val ∘ₗ b.val = 0) (p : ZMod 2) :=
  (complex b hb).homology p

variable {A : Type*} [AddCommGroup A] [Module K A]

private def letterIn : A →ₗ[K] TensorWords K A :=
  TensorWords.reducedInclusion K A ∘ₗ ReducedTensorWords.ofLetter K A

private def letterOut : TensorWords K A →ₗ[K] A :=
  ReducedTensorWords.letter K A ∘ₗ TensorWords.reducedProjection K A

omit [CharP K 2] in
private theorem letterOut_letterIn (x : A) : letterOut (letterIn (K := K) x) = x := by
  simp [letterOut, letterIn]

/-- The length-zero Taylor coefficient reads the one-letter component of the coderivation
applied to the empty word. -/
def nullaryComponent {G : InternalGrading K (TensorWords K A) (ZMod 2)} {p : ZMod 2} :
    cochains (TensorWords.deconcatenation K A) G p →ₗ[K] A where
  toFun f := letterOut (f.val 1)
  map_add' _ _ := map_add letterOut _ _
  map_smul' _ _ := map_smul letterOut _ _

omit [CharP K 2] in
private theorem coderiv_empty_isLetter (f : Module.End K (TensorWords K A))
    (hf : IsCoderivation (TensorWords.deconcatenation K A) f) :
    letterIn (letterOut (f 1)) = f 1 := by
  let z := f 1
  have hPrim : TensorWords.deconcatenation K A z = z ⊗ₜ[K] 1 + 1 ⊗ₜ[K] z := by
    simpa [onTensor, z] using LinearMap.congr_fun hf (1 : TensorWords K A)
  have hε : TensorWords.counit K A z = 0 := by
    have h := congrArg (TensorProduct.lid K (TensorWords K A))
      (LinearMap.congr_fun (TensorWords.rTensor_counit_comp_deconcatenation K A) z)
    have hz : TensorWords.counit K A z • (1 : TensorWords K A) + z = z := by
      simpa [hPrim] using h
    have hzero := add_right_cancel (hz.trans (zero_add z).symm)
    simpa using congrArg (TensorWords.counit K A) hzero
  have hred : ReducedTensorWords.deconcatenation K A (TensorWords.reducedProjection K A z) = 0 :=
    by
      have h := LinearMap.congr_fun
        (TensorWords.map_reducedProjection_comp_deconcatenation K A) z
      simpa [hPrim] using h.symm
  obtain ⟨a, ha⟩ := (ReducedTensorWords.deconcatenation_eq_zero_iff K A).mp hred
  have he := TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit K A z
  rw [hε, map_zero, add_zero, ← ha] at he
  change letterIn (letterOut z) = z
  rw [← he]
  change letterIn (letterOut (letterIn a)) = letterIn a
  rw [letterOut_letterIn]

/-- The unary operation on letters of a coaugmented bar differential. -/
def unaryOperation (b : Module.End K (TensorWords K A)) : A →ₗ[K] A :=
  letterOut ∘ₗ b ∘ₗ letterIn

/-- With zero curvature, arity-zero Taylor evaluation intertwines the Hochschild differential
and the unary operation on letters. -/
theorem nullaryComponent_differential
    {G : InternalGrading K (TensorWords K A) (ZMod 2)}
    (b : cochains (TensorWords.deconcatenation K A) G (2 : ZMod 2))
    (hUncurved : b.val 1 = 0) {p : ZMod 2}
    (f : cochains (TensorWords.deconcatenation K A) G p) :
    nullaryComponent (differential b p f) =
      unaryOperation b.val (nullaryComponent f) := by
  have hf := (mem_cochains_iff _ _).mp f.property
  change letterOut (bracket b.val f.val 1) =
    letterOut (b.val (letterIn (letterOut (f.val 1))))
  simp only [bracket, LinearMap.add_apply, LinearMap.comp_apply, hUncurved,
    map_zero, add_zero, coderiv_empty_isLetter f.val hf.1]

end JainFirst.ParityHochschild
