module

public import JainFirst.Floer.SignedSquareClassCore
public import JainFirst.Floer.Cards.ClassInvariant2ConeCore

/-! A single labelled prism records both full end corrections. The corrections
can be cancelled only after pushing the *same* prism through the two actual
maps and checking that their whole ordered end homotopies agree. -/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti

namespace JainFirst.Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Square" => ChordInterval × ChordInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A longitudinal square at one value of the deformation parameter. -/
def collarPrismSlice (H : C(ChordInterval × Square, X)) (τ : ChordInterval) :
    C(Square, X) :=
  ⟨fun q ↦ H (τ, q), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The full two-variable trajectory of one fixed longitudinal end. -/
def collarPrismEnd (H : C(ChordInterval × Square, X)) (s : ChordInterval) :
    C(Square, X) :=
  ⟨fun q ↦ H (q.1, (s,q.2)),
    H.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩

variable (S : Bool → Set X) [ContractibleSpace X] [∀ b, ContractibleSpace (S b)]
  (H : C(ChordInterval × Square, X))
  (hLo : ∀ τ s, H (τ,(s,0)) ∈ S false) (hHi : ∀ τ s, H (τ,(s,1)) ∈ S true)
  (hLoFixed : ∀ τ s, H (τ,(s,0)) = H (0,(s,0)))
  (hHiFixed : ∀ τ s, H (τ,(s,1)) = H (0,(s,1)))

local notation "A" τ:max => collarPrismSlice H τ
local notation "E" s:max => collarPrismEnd H s
local notation "clA" τ:max => signedSquareClass S false true (A τ) (hLo τ) (hHi τ)
local notation "clE" s:max => signedSquareClass S false true (E s)
  (fun τ ↦ hLo τ s) (fun τ ↦ hHi τ s)

include hLoFixed hHiFixed in
/-- On the universal contractible labelled source, the second slice has
the first slice's class plus the right full end and minus the left full end. -/
theorem signedSquareClass_collarPrism_correction :
    clA (1 : ChordInterval) = clA (0 : ChordInterval) +
      clE (1 : ChordInterval) - clE (0 : ChordInterval) := by
  apply polygonClass_boundary_injective_of_contractibleSpace (X := TopCat.of X) S
  have he (s τ : ChordInterval) : signedSquareEnd (E s) τ = signedSquareEnd (A τ) s := rfl
  have hAL (s : ChordInterval) :
      signedSquareSide S false (A (1 : ChordInterval)) 0 (hLo 1) s =
        signedSquareSide S false (A (0 : ChordInterval)) 0 (hLo 0) s :=
    Subtype.ext (hLoFixed 1 s)
  have hAU (s : ChordInterval) :
      signedSquareSide S true (A (1 : ChordInterval)) 1 (hHi 1) s =
        signedSquareSide S true (A (0 : ChordInterval)) 1 (hHi 0) s :=
    Subtype.ext (hHiFixed 1 s)
  have hEL (s : ChordInterval) :
      signedSquareSide S false (E s) 0 (fun τ ↦ hLo τ s) 1 =
        signedSquareSide S false (E s) 0 (fun τ ↦ hLo τ s) 0 :=
    Subtype.ext (hLoFixed 1 s)
  have hEU (s : ChordInterval) :
      signedSquareSide S true (E s) 1 (fun τ ↦ hHi τ s) 1 =
        signedSquareSide S true (E s) 1 (fun τ ↦ hHi τ s) 0 :=
    Subtype.ext (hHiFixed 1 s)
  simp only [map_sub, map_add, signedSquareClass_boundary, he,
    hAL, hAU, hEL, hEU, sub_self, map_zero, add_zero]
  simp only [sub_eq_add_neg]
  abel

variable (L : Bool → Set Y) (f g : C(X,Y))
  (hf : ∀ b, MapsTo f (S b) (L b)) (hg : ∀ b, MapsTo g (S b) (L b))

local notation "fA" τ:max => signedSquareClass L false true (f.comp (A τ))
  (fun s ↦ hf false (hLo τ s)) (fun s ↦ hf true (hHi τ s))
local notation "gA" τ:max => signedSquareClass L false true (g.comp (A τ))
  (fun s ↦ hg false (hLo τ s)) (fun s ↦ hg true (hHi τ s))
local notation "fE" s:max => signedSquareClass L false true (f.comp (E s))
  (fun τ ↦ hf false (hLo τ s)) (fun τ ↦ hf true (hHi τ s))
local notation "gE" s:max => signedSquareClass L false true (g.comp (E s))
  (fun τ ↦ hg false (hLo τ s)) (fun τ ↦ hg true (hHi τ s))

private theorem collarPrism_signedSquareClass_congr
    (J : Bool → Set Y) {x y : C(Square,Y)} (e : x = y)
    (hx₀ : ∀ s, x (s,0) ∈ J false) (hx₁ : ∀ s, x (s,1) ∈ J true)
    (hy₀ : ∀ s, y (s,0) ∈ J false) (hy₁ : ∀ s, y (s,1) ∈ J true) :
    signedSquareClass J false true x hx₀ hx₁ = signedSquareClass J false true y hy₀ hy₁ := by
  subst y
  rfl

include hLoFixed hHiFixed in
/-- Push the exact source prism through two actual maps. On subtraction
the common right corrections cancel and the common left corrections cancel.
Neither individual strip is assumed to have fixed ends in the deformation. -/
theorem signedSquareClass_collarPrism_pair_sub
    (hLeft : ∀ τ t, f (H (τ,(0,t))) = g (H (τ,(0,t))))
    (hRight : ∀ τ t, f (H (τ,(1,t))) = g (H (τ,(1,t)))) :
    fA (1 : ChordInterval) - gA (1 : ChordInterval) =
      fA (0 : ChordInterval) - gA (0 : ChordInterval) := by
  have hSource := signedSquareClass_collarPrism_correction S H hLo hHi hLoFixed hHiFixed
  have hF := congrArg (fun c : PolygonClass (TopCat.of X) S ↦
    PolygonClass.map S L (TopCat.ofHom f) id hf c) hSource
  have hG := congrArg (fun c : PolygonClass (TopCat.of X) S ↦
    PolygonClass.map S L (TopCat.ofHom g) id hg c) hSource
  rw [map_sub, map_add, signedSquareClass_map, signedSquareClass_map,
    signedSquareClass_map, signedSquareClass_map] at hF hG
  have hF' : fA (1 : ChordInterval) =
      fA (0 : ChordInterval) + fE (1 : ChordInterval) - fE (0 : ChordInterval) := hF
  have hG' : gA (1 : ChordInterval) =
      gA (0 : ChordInterval) + gE (1 : ChordInterval) - gE (0 : ChordInterval) := hG
  have hu : f.comp (E (0 : ChordInterval)) = g.comp (E (0 : ChordInterval)) :=
    ContinuousMap.ext (fun q ↦ hLeft q.1 q.2)
  have hv : f.comp (E (1 : ChordInterval)) = g.comp (E (1 : ChordInterval)) :=
    ContinuousMap.ext (fun q ↦ hRight q.1 q.2)
  have hL : fE (0 : ChordInterval) = gE (0 : ChordInterval) :=
    collarPrism_signedSquareClass_congr L hu _ _ _ _
  have hR : fE (1 : ChordInterval) = gE (1 : ChordInterval) :=
    collarPrism_signedSquareClass_congr L hv _ _ _ _
  rw [hF', hG', hL, hR]
  abel

/-- info: 'JainFirst.Floer.signedSquareClass_collarPrism_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedSquareClass_collarPrism_correction

/-- info: 'JainFirst.Floer.signedSquareClass_collarPrism_pair_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedSquareClass_collarPrism_pair_sub

end JainFirst.Floer
