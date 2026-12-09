module

public import JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.Counts
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# Binary unit laws from native minimum fibres

The hypotheses below concern all native rigid orbits, with their actual integral
classes. Unary orbits must pair in class-preserving pairs. Each binary fibre with a
minimum input must consist of the unique class-zero identity configuration on the
diagonal and be empty off it. These geometric assertions are OPEN. They are not
consequences of `MorseAdmissible`, which only specifies a unique global minimum.

The proved implication retains those hypotheses explicitly. It gives the three
chain-level binary unit laws for the actual operations, over every characteristic-two
coefficient ring and every weight specialization. No higher unit law is asserted.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5.MorseUnits

section CountAlgebra

variable {R O : Type} [CommRing R] {A : O → O → Type}

/-- The actual dependent unary input tuple. -/
def unaryInputs {X Y : O} (a : A X Y) :
    ∀ i : Fin 1, A ((![X, Y]) i.castSucc) ((![X, Y]) i.succ) :=
  Fin.snoc (fun i ↦ i.elim0) a

/-- The actual dependent binary input tuple, in composition order. -/
def binaryInputs {X Y Z : O} (a : A X Y) (b : A Y Z) :
    ∀ i : Fin 2, A ((![X, Y, Z]) i.castSucc) ((![X, Y, Z]) i.succ) :=
  Fin.cons a (Fin.snoc (fun i ↦ i.elim0) b)

/-- The coefficient identities on the chosen unit generators, before multilinear extension. -/
def BasisUnitCounts (c : FloerCountData R O A) (e : ∀ X, A X X) : Prop :=
  (∀ X z, c.coeff 1 ![X, X] (unaryInputs (e X)) z = 0) ∧
  (∀ X Y (a z : A X Y),
    c.coeff 2 ![X, X, Y] (binaryInputs (e X) a) z = if a = z then 1 else 0) ∧
  ∀ X Y (a z : A X Y),
    c.coeff 2 ![X, Y, Y] (binaryInputs a (e Y)) z = if a = z then 1 else 0

variable [∀ X Y, Fintype (A X Y)]

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

private theorem unary_entry (c : FloerCountData R O A)
    (degree : ∀ X Y, A X Y → ZMod 2) (X Y : O) (a z : A X Y) :
    (c.operations degree).differential X Y (Finsupp.single a 1) z =
      c.coeff 1 ![X, Y] (unaryInputs a) z := by
  erw [ParityLinearQuiver.Operations.differential, MultilinearMap.curryRight_apply]
  have he : Fin.snoc (fun i : Fin 0 ↦ i.elim0) (Finsupp.single a (1 : R)) =
      fun i : Fin 1 ↦ Finsupp.single (unaryInputs a i) 1 := by
    funext i
    fin_cases i
    rfl
  erw [he, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]

private theorem binary_entry (c : FloerCountData R O A)
    (degree : ∀ X Y, A X Y → ZMod 2) (X Y Z : O)
    (a : A X Y) (b : A Y Z) (z : A X Z) :
    (c.operations degree).comp X Y Z (Finsupp.single a 1) (Finsupp.single b 1) z =
      c.coeff 2 ![X, Y, Z] (binaryInputs a b) z := by
  erw [ParityLinearQuiver.Operations.comp, MultilinearMap.curryRight_apply,
    MultilinearMap.curryLeft_apply]
  have he : Fin.cons (Finsupp.single a (1 : R))
      (Fin.snoc (fun i : Fin 0 ↦ i.elim0) (Finsupp.single b (1 : R))) =
      fun i : Fin 2 ↦ Finsupp.single (binaryInputs a b i) 1 := by
    funext i
    fin_cases i <;> rfl
  erw [he, FloerCountData.operations_on_generators, FloerCountData.generatorValue_apply]

/-- Exact chain laws for the chosen basis units, with arbitrary cochains as binary inputs. -/
def BinaryLaws (c : FloerCountData R O A) (degree : ∀ X Y, A X Y → ZMod 2)
    (e : ∀ X, A X X) : Prop :=
  (∀ X, (c.operations degree).differential X X (Finsupp.single (e X) 1) = 0) ∧
  (∀ X Y (a : A X Y →₀ R),
    (c.operations degree).comp X X Y (Finsupp.single (e X) 1) a = a) ∧
  ∀ X Y (a : A X Y →₀ R),
    (c.operations degree).comp X Y Y a (Finsupp.single (e Y) 1) = a

/-- Normalized basis counts imply the binary unit laws on all cochains. -/
theorem binaryLaws_of_basisUnitCounts (c : FloerCountData R O A)
    (degree : ∀ X Y, A X Y → ZMod 2) (e : ∀ X, A X X) (h : BasisUnitCounts c e) :
    BinaryLaws c degree e := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    ext z
    rw [unary_entry, h.1]
    rfl
  · intro X Y a
    have he : (c.operations degree).comp X X Y (Finsupp.single (e X) 1) =
        (LinearMap.id : (A X Y →₀ R) →ₗ[R] (A X Y →₀ R)) := by
      apply Finsupp.lhom_ext'
      intro b
      ext z
      change (c.operations degree).comp X X Y (Finsupp.single (e X) 1)
        (Finsupp.single b 1) z = (Finsupp.single b 1) z
      rw [binary_entry, h.2.1]
      simp [Finsupp.single_apply]
    exact LinearMap.congr_fun he a
  · intro X Y a
    have he : ((c.operations degree).comp X Y Y).flip (Finsupp.single (e Y) 1) =
        (LinearMap.id : (A X Y →₀ R) →ₗ[R] (A X Y →₀ R)) := by
      apply Finsupp.lhom_ext'
      intro b
      ext z
      change (c.operations degree).comp X Y Y (Finsupp.single b 1)
        (Finsupp.single (e Y) 1) z = (Finsupp.single b 1) z
      rw [binary_entry, h.2.2]
      simp [Finsupp.single_apply]
    exact LinearMap.congr_fun he a

end CountAlgebra

section FiniteCounts

variable {T Λ : Type} [Finite T]

private theorem modTwoClassCount_zero_of_involution [AddMonoid Λ] (c : T → Λ) (σ : T → T)
    (hσ : Involutive σ) (hfree : ∀ u, σ u ≠ u) (hc : ∀ u, c (σ u) = c u) :
    modTwoClassCount c = 0 := by
  classical
  let := Fintype.ofFinite T
  unfold modTwoClassCount
  apply Finset.sum_ninvolution σ
  · intro u
    rw [hc]
    ext B
    simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · exact fun u _ ↦ hfree u
  · exact fun _ ↦ Finset.mem_univ _
  · exact hσ

private theorem modTwoClassCount_of_equiv_prop [AddMonoid Λ] {p : Prop}
    (c : T → Λ) (e : T ≃ PLift p) (hc : ∀ u, c u = 0) :
    modTwoClassCount c = if p then 1 else 0 := by
  classical
  let := Fintype.ofFinite T
  have hcount : modTwoClassCount c = (Nat.card T : AddMonoidAlgebra (ZMod 2) Λ) := by
    simp [modTwoClassCount, hc, Nat.card_eq_fintype_card, AddMonoidAlgebra.natCast_def]
  rw [hcount, Nat.card_congr e]
  by_cases hp : p
  · have : Unique (PLift p) := ⟨⟨⟨hp⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    simp [hp]
  · have : IsEmpty (PLift p) := ⟨fun u ↦ hp u.down⟩
    simp [hp]

end FiniteCounts

end JainFirst.Floer.V5.MorseUnits

namespace JainFirst.Floer.V5_1

open V5 V5.MorseUnits

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E)) (hm : MorseAdmissible D.morse)

/-- Precise OPEN native minimum-fibre obligations. Unary orbits pair within their class.
Binary unit fibres are class-zero singleton fibres exactly on the diagonal. These
conditions concern all isolated native orbits, with the interior Hamiltonian equation. -/
def NativeMinimumFibres : Prop :=
  (∀ X z, ∃ σ : NativeRigid D K φ F 1 ![X, X]
      (unaryInputs (minimumGenerator G g D.morse hm X)) z →
        NativeRigid D K φ F 1 ![X, X]
          (unaryInputs (minimumGenerator G g D.morse hm X)) z,
    Involutive σ ∧ (∀ u, σ u ≠ u) ∧
      ∀ u, nativeModuliClass D K φ F 1 _ _ z (σ u).val =
        nativeModuliClass D K φ F 1 _ _ z u.val) ∧
  (∀ X Y (a z : D.Generators X Y),
    ∃ _e : NativeRigid D K φ F 2 ![X, X, Y]
      (binaryInputs (minimumGenerator G g D.morse hm X) a) z ≃ PLift (a = z),
      ∀ u : NativeRigid D K φ F 2 ![X, X, Y]
          (binaryInputs (minimumGenerator G g D.morse hm X) a) z,
        nativeModuliClass D K φ F 2 ![X, X, Y]
          (binaryInputs (minimumGenerator G g D.morse hm X) a) z u.val = 0) ∧
  ∀ X Y (a z : D.Generators X Y),
    ∃ _e : NativeRigid D K φ F 2 ![X, Y, Y]
      (binaryInputs a (minimumGenerator G g D.morse hm Y)) z ≃ PLift (a = z),
      ∀ u : NativeRigid D K φ F 2 ![X, Y, Y]
          (binaryInputs a (minimumGenerator G g D.morse hm Y)) z,
        nativeModuliClass D K φ F 2 ![X, Y, Y]
          (binaryInputs a (minimumGenerator G g D.morse hm Y)) z u.val = 0

variable (P : CountPresentation D) (fR : RigidFiniteness D P)

/-- Class-preserving native realization and the explicit geometric fibre classification
give class-refined unit coefficients. The two hypotheses remain open geometric cards. -/
theorem basisUnitCounts_of_native_minimum_fibres
    (hN : NativeCounts D K φ F P) (hU : NativeMinimumFibres D K φ F hm) :
    BasisUnitCounts (classCounts D P fR) (minimumGenerator G g D.morse hm) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X z
    obtain ⟨e, he⟩ := hN.2 0 ![X, X]
      (unaryInputs (minimumGenerator G g D.morse hm X)) z
    obtain ⟨σ, hσ, hfree, hc⟩ := hU.1 X z
    let σP u := e.symm (σ (e u))
    let := fR 0 ![X, X] (unaryInputs (minimumGenerator G g D.morse hm X)) z
    change modTwoClassCount (P.relClass 0 ![X, X]
      (unaryInputs (minimumGenerator G g D.morse hm X)) z) = 0
    apply V5.MorseUnits.modTwoClassCount_zero_of_involution _ σP
    · intro u
      change e.symm (σ (e (e.symm (σ (e u))))) = u
      rw [e.apply_symm_apply, hσ (e u), e.symm_apply_apply]
    · intro u hu
      apply hfree (e u)
      simpa [σP] using congrArg e hu
    · intro u
      rw [he, he]
      simpa [σP] using hc (e u)
  · intro X Y a z
    obtain ⟨e, he⟩ := hN.2 1 ![X, X, Y]
      (binaryInputs (minimumGenerator G g D.morse hm X) a) z
    obtain ⟨eN, hc⟩ := hU.2.1 X Y a z
    let := fR 1 ![X, X, Y] (binaryInputs (minimumGenerator G g D.morse hm X) a) z
    change modTwoClassCount (P.relClass 1 ![X, X, Y]
      (binaryInputs (minimumGenerator G g D.morse hm X) a) z) = _
    exact V5.MorseUnits.modTwoClassCount_of_equiv_prop _ (e.trans eN)
      (fun u ↦ (he u).trans (hc (e u)))
  · intro X Y a z
    obtain ⟨e, he⟩ := hN.2 1 ![X, Y, Y]
      (binaryInputs a (minimumGenerator G g D.morse hm Y)) z
    obtain ⟨eN, hc⟩ := hU.2.2 X Y a z
    let := fR 1 ![X, Y, Y] (binaryInputs a (minimumGenerator G g D.morse hm Y)) z
    change modTwoClassCount (P.relClass 1 ![X, Y, Y]
      (binaryInputs a (minimumGenerator G g D.morse hm Y)) z) = _
    exact V5.MorseUnits.modTwoClassCount_of_equiv_prop _ (e.trans eN)
      (fun u ↦ (he u).trans (hc (e u)))

variable {R : Type} [CommRing R] [CharP R 2]
  (w : HybridClass (G := G) (g := g) →+ Additive Rˣ)
  [∀ X Y, Fintype (D.Generators X Y)]

/-- The requested three chain-level unit laws for the actual weighted treed-disk operations. -/
def BinaryUnitLaws : Prop :=
  BinaryLaws (ringCounts D P fR w) D.degree (minimumGenerator G g D.morse hm)

/-- Native unary pairings and binary identity fibres prove all three chain-level laws.
`NativeCounts` and `NativeMinimumFibres` are explicit OPEN hypotheses; no geometric
unit construction or higher unit vanishing is claimed by this implication. -/
theorem binaryUnitLaws_of_native_minimum_fibres
    (hN : NativeCounts D K φ F P) (hU : NativeMinimumFibres D K φ F hm) :
    BinaryUnitLaws D hm P fR w := by
  have h := basisUnitCounts_of_native_minimum_fibres D K φ F hm P fR hN hU
  apply binaryLaws_of_basisUnitCounts (ringCounts D P fR w) D.degree
    (minimumGenerator G g D.morse hm)
  refine ⟨?_, ?_, ?_⟩
  · intro X z
    change V3.ringWeightSpecialization w ((classCounts D P fR).coeff 1 ![X, X]
      (unaryInputs (minimumGenerator G g D.morse hm X)) z) = 0
    rw [h.1 X z, map_zero]
  · intro X Y a z
    change V3.ringWeightSpecialization w ((classCounts D P fR).coeff 2 ![X, X, Y]
      (binaryInputs (minimumGenerator G g D.morse hm X) a) z) = _
    rw [h.2.1 X Y a z]
    split_ifs <;> simp only [map_one, map_zero]
  · intro X Y a z
    change V3.ringWeightSpecialization w ((classCounts D P fR).coeff 2 ![X, Y, Y]
      (binaryInputs a (minimumGenerator G g D.morse hm Y)) z) = _
    rw [h.2.2 X Y a z]
    split_ifs <;> simp only [map_one, map_zero]

end JainFirst.Floer.V5_1
