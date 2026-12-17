module

public import JainFirst.Floer.Cards.PolygonRepeatedLabel
public import JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquareCore

/-! Equal coefficients for two squares contained in a common cap boundary.
Only ordinary relative cohomology and equality of the literal ends are used. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity Set TauCeti

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Square" => ChordInterval × ChordInterval

variable {Y O : Type} [TopologicalSpace Y]

/-- The boundary of a labelled square depends only on its two literal end paths. -/
theorem signedSquareClass_boundary_eq_of_ends (L : O → Set Y) (a b : O)
    (F G : C(Square,Y))
    (hF₀ : ∀ s, F (s,0) ∈ L a) (hF₁ : ∀ s, F (s,1) ∈ L b)
    (hG₀ : ∀ s, G (s,0) ∈ L a) (hG₁ : ∀ s, G (s,1) ∈ L b)
    (h₀ : ∀ t, F (0,t)=G (0,t)) (h₁ : ∀ t, F (1,t)=G (1,t)) :
    PolygonClass.boundary (X := TopCat.of Y) L (signedSquareClass L a b F hF₀ hF₁)=
      PolygonClass.boundary (X := TopCat.of Y) L (signedSquareClass L a b G hG₀ hG₁) := by
  have hOut : signedSquareEnd F 0=signedSquareEnd G 0 := ContinuousMap.ext h₀
  have hIn : signedSquareEnd F 1=signedSquareEnd G 1 := ContinuousMap.ext h₁
  have hLower (s : ChordInterval) (h : F (s,0)=G (s,0)) :
      signedSquareSide L a F 0 hF₀ s=signedSquareSide L a G 0 hG₀ s := Subtype.ext h
  have hUpper (s : ChordInterval) (h : F (s,1)=G (s,1)) :
      signedSquareSide L b F 1 hF₁ s=signedSquareSide L b G 1 hG₁ s := Subtype.ext h
  simp only [signedSquareClass_boundary,hOut,hIn,
    hLower 0 (h₀ 0),hLower 1 (h₁ 0),hUpper 0 (h₀ 1),hUpper 1 (h₁ 1)]

variable {M : ModuleCat.{0} ℤ}

private theorem evaluation_supported_square_zero (A : Set Y)
    (E : PolygonClass (TopCat.of Y) (fun _ : Bool ↦ A) →ₗ[ℤ] M)
    (hE : ∀ (c : (Cₛ (TopCat.of A)).X 2)
      (l : (labelledChains (TopCat.of Y) (fun _ : Bool ↦ A)).X 1),
      E (PolygonClass.ofChains (X := TopCat.of Y) (fun _ : Bool ↦ A)
        ((SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal A))) Zₘ).f 2 c) l)=0)
    (F : C(Square,Y)) (hF : ∀ z, F z ∈ A) :
    E (signedSquareClass (fun _ : Bool ↦ A) false true F
      (fun s ↦ hF (s,0)) (fun s ↦ hF (s,1)))=0 := by
  let f : C(Square,A) := ⟨fun z ↦ ⟨F z,hF z⟩,F.continuous.subtype_mk hF⟩
  let c := simplexChain (f.comp lowerTriangle)-simplexChain (f.comp upperTriangle)
  have hc : (SSet.chainComplexMap (TopCat.toSSet.map
      (TopCat.ofHom (ContinuousMap.subtypeVal A))) Zₘ).f 2 c=
      simplexChain (F.comp lowerTriangle)-simplexChain (F.comp upperTriangle) := by
    have hg {n : ℕ} (u : C(StdSimplex ℝ (Fin (n+1)),A)) :
        (SSet.chainComplexMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.subtypeVal A))) Zₘ).f n (simplexChain u)=
            simplexChain ((ContinuousMap.subtypeVal A).comp u) :=
      chainComplexMap_squareSimplexChain (TopCat.ofHom (ContinuousMap.subtypeVal A)) u
    rw [show c=_ from rfl,map_sub,hg,hg]
    rfl
  unfold signedSquareClass
  rw [← hc]
  exact hE c _

/-- Two boundary-supported squares with the same ends have equal coefficients
when both boundary labels restrict to the same ordinary relative class. -/
theorem signedSquare_evaluation_eq_of_common_relative_class (A : Set Y)
    (hY : (Cₛ (TopCat.of Y)).ExactAt 1)
    (r : (TopPair.ofSubset (X := TopCat.of Y) A).singularCohomology Zₘ ℤ M 2)
    (E : PolygonClass (TopCat.of Y) (fun _ : Bool ↦ A) →ₗ[ℤ] M)
    (hdisc : ∀ (b : Bool)
      (z : ↥((TopPair.ofSubset (X := TopCat.of Y) A).singularHomology Zₘ 2)),
      E (PolygonClass.disc (X := TopCat.of Y) (fun _ : Bool ↦ A) b z)=
        ((TopPair.ofSubset (X := TopCat.of Y) A).singularKronecker ℤ 2 r).hom z)
    (F G : C(Square,Y)) (hF : ∀ z, F z ∈ A) (hG : ∀ z, G z ∈ A)
    (h₀ : ∀ t,F (0,t)=G (0,t)) (h₁ : ∀ t,F (1,t)=G (1,t)) :
    E (signedSquareClass (fun _ : Bool ↦ A) false true F
        (fun s ↦ hF (s,0)) (fun s ↦ hF (s,1)))=
      E (signedSquareClass (fun _ : Bool ↦ A) false true G
        (fun s ↦ hG (s,0)) (fun s ↦ hG (s,1))) := by
  let u := signedSquareClass (fun _ : Bool ↦ A) false true F
    (fun s ↦ hF (s,0)) (fun s ↦ hF (s,1))
  let v := signedSquareClass (fun _ : Bool ↦ A) false true G
    (fun s ↦ hG (s,0)) (fun s ↦ hG (s,1))
  have he : PolygonClass.boundary (X := TopCat.of Y) (fun _ : Bool ↦ A) u=
      PolygonClass.boundary (X := TopCat.of Y) (fun _ : Bool ↦ A) v :=
    signedSquareClass_boundary_eq_of_ends _ false true F G _ _ _ _ h₀ h₁
  obtain ⟨N,hN,hNzero⟩ := PolygonClass.exists_repeatedLabel_evaluation
    (X := TopCat.of Y) (M := M) (ι := Bool) A r
  have hz : PolygonClass.boundary (X := TopCat.of Y) (fun _ : Bool ↦ A) (u-v)=0 := by
    rw [map_sub,he,sub_self]
  have h := PolygonClass.evaluations_agree_closed (X := TopCat.of Y) (M := M)
    (fun _ : Bool ↦ A) false hY E N
    (fun b z ↦ (hdisc b z).trans (hN b z).symm) (u-v) hz
  have hu : N u=0 := evaluation_supported_square_zero (M := M) A N hNzero F hF
  have hv : N v=0 := evaluation_supported_square_zero (M := M) A N hNzero G hG
  rw [map_sub,map_sub,hu,hv,sub_self] at h
  exact sub_eq_zero.mp h

end JainFirst.Floer
