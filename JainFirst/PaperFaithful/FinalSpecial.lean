module

public import JainFirst.PaperFaithful.RootSpecial
public import JainFirst.PaperFaithful.RootPSS
public import JainFirst.PaperFaithful.RootThetaZero
public import JainFirst.PaperFaithful.Pearl.Torus
import all JainFirst.PaperFaithful.RootSpecial
import all JainFirst.PaperFaithful.RootPSS
import all JainFirst.PaperFaithful.RootThetaZero
import all JainFirst.PaperFaithful.CO.Comparison
import all TauCeti.Algebra.Homology.SquareZero

/-!
# A fixed special pearl model, including the curved mixed object

CE04/AD11/LI08, M9e. This is the explicitly specified construction-data option.
The pearl module is the product-Morse module on subsets of `Fin n`, not an
existential module that can be replaced by the native chord module. The source
mixed module has the same product-Morse basis over the completed coefficient ring.
Its operator squares to `(W - a) id`; only its endomorphism operator squares to zero.

All fields of `SpecialPearlData` are maps. Source realization of those maps by
Smith's product Morse function, gauge hypertori and pearly Y-trees remains an
explicit construction obligation. No structure contains a source theorem or an
unproved comparison identity. The source assertion is a separate Prop on this
fixed datum. Naturality fixes both the pearl/chord map and the special map.

Sources: Smith, arXiv:1910.01096v3, Sections 6.2--6.4, PDF pp.28--32;
Smith, arXiv:2308.03438v4, Proposition 7.1 and Corollary 7.2, PDF p.50.
-/

public noncomputable section

open LinearMap

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- CE04/C30: the fixed total product-Morse pearl module. Its parity pieces are
`Pearl.CliffordGenerator n p`; retaining the total module allows the old root's
ungraded square-zero homology interface to be used without changing its target. -/
@[expose] def SpecialPearlModule (k : Type) [CommRing k] (n : ℕ) : ModuleCat k :=
  ModuleCat.of k (Finset (Fin n) →₀ k)

local instance {k R : Type} [Field k] [CommRing R] [Algebra k R] (n : ℕ) :
    Module k (SpecialPearlModule R n) :=
  Module.compHom (SpecialPearlModule R n) (algebraMap k R)

local instance {k R : Type} [Field k] [CommRing R] [Algebra k R] (n : ℕ) :
    IsScalarTower k R (SpecialPearlModule R n) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

section Data

variable (k R : Type) [Field k] [CommRing R] [Algebra k R]
  (n : ℕ) (A B : Type*) [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B]

/-- CE04/C30 and CE09: fixed source model and comparison-map construction data.
`phi` is the specified completed special pearl unary count, not the native functor.
The mixed operator and all comparison homotopies are data; their equations are Props. -/
structure SpecialPearlData where
  /-- The actual critical pearl unary count in the product-Morse basis. -/
  pearlD : Module.End k (SpecialPearlModule k n)
  /-- The actual universal/critical mixed unary count over the completion. -/
  mixedD : Module.End R (SpecialPearlModule R n)
  /-- Smith's specified special pearl count, with values in mixed endomorphisms. -/
  phi : SpecialPearlModule k n →ₗ[k] Module.End R (SpecialPearlModule R n)
  /-- The specified capped pearl-to-native-chord count. -/
  p : SpecialPearlModule k n →ₗ[k] A
  /-- Its specified reverse count. -/
  pback : A →ₗ[k] SpecialPearlModule k n
  /-- The pearl-side inverse homotopy count. -/
  hp : Module.End k (SpecialPearlModule k n)
  /-- The chord-side inverse homotopy count, including continuation correction. -/
  hA : Module.End k A
  /-- Comparison from the source mixed endomorphisms to the native MF Hom module. -/
  output : Module.End R (SpecialPearlModule R n) →ₗ[k] B
  /-- The reverse mixed endomorphism comparison. -/
  back : B →ₗ[k] Module.End R (SpecialPearlModule R n)
  /-- The source mixed endomorphism inverse homotopy. -/
  hEnd : Module.End k (Module.End R (SpecialPearlModule R n))
  /-- The native mixed endomorphism inverse homotopy. -/
  hB : Module.End k B
  /-- The specified same-functor naturality homotopy count. -/
  naturality : SpecialPearlModule k n →ₗ[k] B

end Data

/-- C30/S02: transport only the target object equality. The source pearl operator,
curved mixed operator, special source count and pearl/chord map stay fixed. -/
def castSpecialPearlTarget {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {O : Type*} (Q : ParityLinearQuiver k O) {X Y : O} (h : X = Y)
    {n : ℕ} {A : Type*} [AddCommGroup A] [Module k A]
    (P : SpecialPearlData k R n A (Q.hom X X)) :
    SpecialPearlData k R n A (Q.hom Y Y) := by
  subst Y
  exact P

/-- AD11: target object transport cannot change the fixed special source map. -/
theorem castSpecialPearlTarget_phi {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {O : Type*} (Q : ParityLinearQuiver k O) {X Y : O} (h : X = Y)
    {n : ℕ} {A : Type*} [AddCommGroup A] [Module k A]
    (P : SpecialPearlData k R n A (Q.hom X X)) :
    (castSpecialPearlTarget Q h P).phi = P.phi := by
  subst Y
  rfl

/-- AD11: target object transport cannot replace the fixed pearl/chord map by identity. -/
theorem castSpecialPearlTarget_p {k R : Type} [Field k] [CommRing R] [Algebra k R]
    {O : Type*} (Q : ParityLinearQuiver k O) {X Y : O} (h : X = Y)
    {n : ℕ} {A : Type*} [AddCommGroup A] [Module k A]
    (P : SpecialPearlData k R n A (Q.hom X X)) :
    (castSpecialPearlTarget Q h P).p = P.p := by
  subst Y
  rfl

section Fixed

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [CharP R 2]
  {n : ℕ} {A B : Type*} [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B]
  (P : SpecialPearlData k R n A B)

/-- C30/AD11: the endomorphism differential is defined from the fixed curved mixed
operator. It is not a freely chosen square-zero target differential. -/
def specialPearlEndD : Module.End k (Module.End R (SpecialPearlModule R n)) :=
  (smithEndDifferential P.mixedD).restrictScalars k

/-- CE04/C30: exact equations required of the constructed pearl and mixed objects.
The curvature is `W - a`, as in Smith Definition 2.10, not zero. -/
def SpecialPearlConstructed (W a : R) : Prop :=
  P.pearlD ∘ₗ P.pearlD = 0 ∧ P.mixedD ∘ₗ P.mixedD = (W - a) • LinearMap.id

/-- C30/AD11: the specified mixed scalar square implies square-zero on its
endomorphisms, including when `W - a` is nonzero. -/
theorem specialPearlEndD_sq (W a : R) (h : SpecialPearlConstructed P W a) :
    specialPearlEndD P ∘ₗ specialPearlEndD P = 0 := by
  have he := smithEndDifferential_sq_of_scalar P.mixedD (W - a) h.2
  exact LinearMap.ext fun f ↦ LinearMap.congr_fun he f

variable (dA : Module.End k A) (dB : Module.End k B)

/-- C31/C33/C34, AD05/AD07/AD11: chain equations and specified inverse homotopy
identities for the fixed PSS and mixed comparisons. There is no native functor-map
bijectivity clause. Source capped/curved count realization remains open. -/
def SpecialPearlComparisons : Prop :=
  P.phi ∘ₗ P.pearlD = specialPearlEndD P ∘ₗ P.phi ∧
  P.p ∘ₗ P.pearlD = dA ∘ₗ P.p ∧
  P.pback ∘ₗ dA = P.pearlD ∘ₗ P.pback ∧
  P.pback ∘ₗ P.p - LinearMap.id = P.pearlD ∘ₗ P.hp + P.hp ∘ₗ P.pearlD ∧
  P.p ∘ₗ P.pback - LinearMap.id = dA ∘ₗ P.hA + P.hA ∘ₗ dA ∧
  P.output ∘ₗ specialPearlEndD P = dB ∘ₗ P.output ∧
  P.back ∘ₗ dB = specialPearlEndD P ∘ₗ P.back ∧
  P.back ∘ₗ P.output =
    (LinearMap.id : Module.End k (Module.End R (SpecialPearlModule R n))) +
    specialPearlEndD P ∘ₗ P.hEnd + P.hEnd ∘ₗ specialPearlEndD P ∧
  P.output ∘ₗ P.back - LinearMap.id = dB ∘ₗ P.hB + P.hB ∘ₗ dB

/-- C30/AD11: the native special map is definitionally the comparison of the fixed
source count. Neither this map nor its pearl domain is existentially selected in AD11. -/
@[expose] def fixedSpecialMap : SpecialPearlModule k n →ₗ[k] B := P.output ∘ₗ P.phi

/-- C32/LI08/AD11: the repaired special-square fragment. It is just a homotopy
identity about specified maps, and does not imply bijectivity by itself. -/
def FixedSpecialSquare (f : A →ₗ[k] B) : Prop :=
  f ∘ₗ P.p - fixedSpecialMap P = dB ∘ₗ P.naturality + P.naturality ∘ₗ P.pearlD

/-- LI07(source)/AD11/LI08: Smith v4 Corollary 7.2, PDF p.50, on the fixed
completed special pearl count. Realizing this exact datum as the source model,
and its ambient-character adaptation, are not consequences of the citation. -/
def SpecialPearlSourceAssertion (W a : R)
    (hc : SpecialPearlConstructed P W a)
    (ha : SpecialPearlComparisons P dA dB) : Prop :=
  Function.Bijective (homologyMap (σ := RingHom.id k)
    (d := P.pearlD) (e := specialPearlEndD P)
    P.phi hc.1 (specialPearlEndD_sq P W a hc) ha.1)

/-- C33/C34: the two specified inverse homotopies imply a comparison bijection.
This helper is pure square-zero algebra, not a source or native existence theorem. -/
theorem homologyMap_bijective_of_fixed_inverse
    {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (dU : Module.End k U) (dV : Module.End k V)
    (hdU : dU ∘ₗ dU = 0) (hdV : dV ∘ₗ dV = 0)
    (p : U →ₗ[k] V) (q : V →ₗ[k] U) (hU : Module.End k U) (hV : Module.End k V)
    (hp : p ∘ₗ dU = dV ∘ₗ p) (hq : q ∘ₗ dV = dU ∘ₗ q)
    (hqp : q ∘ₗ p - LinearMap.id = dU ∘ₗ hU + hU ∘ₗ dU)
    (hpq : p ∘ₗ q - LinearMap.id = dV ∘ₗ hV + hV ∘ₗ dV) :
    Function.Bijective (homologyMap p hdU hdV hp) := by
  exact (pssMaps_bijective_of_sourceContinuation dV dU hdV hdU p q hp hq
    LinearMap.id hU 0 hV hqp hpq (by simp [ContinuationIdentityStatement])).1

/-- AD11: the fixed special datum, source assertion and actual homotopy equation
supply exactly the old lower fragment. The old existential occurs only as a proved
output adapter, never as a final premise. -/
theorem unrestrictedSpecialSquare_of_fixed
    (hdA : dA ∘ₗ dA = 0) (hdB : dB ∘ₗ dB = 0)
    (W a : R) (hc : SpecialPearlConstructed P W a)
    (ha : SpecialPearlComparisons P dA dB)
    (hsource : SpecialPearlSourceAssertion P dA dB W a hc ha)
    (f : A →ₗ[k] B) (hnat : FixedSpecialSquare P dB f) :
    ∃ (AP : Type) (iAP : AddCommGroup AP), letI := iAP
      ∃ mAP : Module k AP, letI := mAP
      ∃ (dp : Module.End k AP) (hd : dp ∘ₗ dp = 0)
        (p : AP →ₗ[k] A) (s h : AP →ₗ[k] B)
        (hp : p ∘ₗ dp = dA ∘ₗ p) (hs : s ∘ₗ dp = dB ∘ₗ s),
        f ∘ₗ p - s = dB ∘ₗ h + h ∘ₗ dp ∧
          Function.Bijective (homologyMap p hd hdA hp) ∧
          Function.Bijective (homologyMap s hd hdB hs) := by
  rcases ha with ⟨hphi, hp, hpb, hpp, hpa, ho, hb, hoe, hob⟩
  have hs : fixedSpecialMap P ∘ₗ P.pearlD = dB ∘ₗ fixedSpecialMap P := by
    dsimp [fixedSpecialMap]
    rw [LinearMap.comp_assoc, hphi, ← LinearMap.comp_assoc, ho, LinearMap.comp_assoc]
  have hpqi := homologyMap_bijective_of_fixed_inverse P.pearlD dA hc.1 hdA
    P.p P.pback P.hp P.hA hp hpb hpp hpa
  have hoe' : P.back ∘ₗ P.output - (LinearMap.id : Module.End k
      (Module.End R (SpecialPearlModule R n))) =
      specialPearlEndD P ∘ₗ P.hEnd + P.hEnd ∘ₗ specialPearlEndD P := by
    rw [hoe]
    abel
  have hoqi := homologyMap_bijective_of_fixed_inverse (k := k)
    (U := Module.End R (SpecialPearlModule R n)) (V := B) (specialPearlEndD P) dB
    (specialPearlEndD_sq P W a hc) hdB P.output P.back P.hEnd P.hB ho hb
    hoe' hob
  have hsqi : Function.Bijective (homologyMap (fixedSpecialMap P) hc.1 hdB hs) := by
    change Function.Bijective (homologyMap (P.output ∘ₗ P.phi) hc.1 hdB hs)
    rw [homologyMap_comp P.output P.phi hc.1
      (specialPearlEndD_sq P W a hc) hdB hphi ho]
    exact hoqi.comp hsource
  exact ⟨SpecialPearlModule k n, inferInstance, inferInstance, P.pearlD, hc.1,
    P.p, fixedSpecialMap P, P.naturality, hp, hs, hnat, hpqi, hsqi⟩

end Fixed

end JainFirst.PaperFaithful
