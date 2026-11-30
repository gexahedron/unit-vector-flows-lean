module

public import JainFirst.Floer.SignedSquareSubdivision
public import JainFirst.PinchedStripHomotopySource
import JainFirst.Floer.Cards.ClassInvariant2Cone
import all JainFirst.Floer.SignedSquareClass
import all JainFirst.PaperFaithful.Pearl.CappedSquareMaps
import all JainFirst.PinchedStripHomotopySource
import all JainFirst.RelativeEvaluation

/-! Fixed full chord paths allow a labelled square homotopy to descend to
the pinched source. Comparison of the integral classes takes place there. -/

public noncomputable section

open CategoryTheory Set
open scoped unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "Square" => ChordInterval × ChordInterval

private def pinchedSlice (τ : ChordInterval) : C(Square, StripHomotopySource) :=
  pinchStripHomotopy.comp ((ContinuousMap.const Square τ).prodMk (ContinuousMap.id _))

private theorem pinchedSlice_lower (τ s : ChordInterval) :
    pinchedSlice τ (s, 0) ∈ stripHomotopySide 0 := rfl

private theorem pinchedSlice_upper (τ s : ChordInterval) :
    pinchedSlice τ (s, 1) ∈ stripHomotopySide 1 := rfl

private theorem pinchedSlice_left (t : ChordInterval) :
    pinchedSlice 0 (0, t) = pinchedSlice 1 (0, t) := by
  apply Prod.ext
  · apply Subtype.ext
    change ((0 : ℝ), (0 : ℝ) * (1 - 0) * 0) = (0, (0 : ℝ) * (1 - 0) * 1)
    simp
  · rfl

private theorem pinchedSlice_right (t : ChordInterval) :
    pinchedSlice 0 (1, t) = pinchedSlice 1 (1, t) := by
  apply Prod.ext
  · apply Subtype.ext
    change ((1 : ℝ), (1 : ℝ) * (1 - 1) * 0) = (1, (1 : ℝ) * (1 - 1) * 1)
    simp
  · rfl

private theorem pinchedSlice_class :
    signedSquareClass stripHomotopySide 0 1 (pinchedSlice 0)
        (pinchedSlice_lower 0) (pinchedSlice_upper 0) =
      signedSquareClass stripHomotopySide 0 1 (pinchedSlice 1)
        (pinchedSlice_lower 1) (pinchedSlice_upper 1) := by
  apply polygonClass_boundary_injective_of_contractibleSpace
    (X := TopCat.of StripHomotopySource) stripHomotopySide
  have hOut : signedSquareEnd (pinchedSlice 0) 0 = signedSquareEnd (pinchedSlice 1) 0 :=
    ContinuousMap.ext pinchedSlice_left
  have hIn : signedSquareEnd (pinchedSlice 0) 1 = signedSquareEnd (pinchedSlice 1) 1 :=
    ContinuousMap.ext pinchedSlice_right
  have hLower (s : ChordInterval) (h : pinchedSlice 0 (s, 0) = pinchedSlice 1 (s, 0)) :
      signedSquareSide stripHomotopySide 0 (pinchedSlice 0) 0 (pinchedSlice_lower 0) s =
        signedSquareSide stripHomotopySide 0 (pinchedSlice 1) 0 (pinchedSlice_lower 1) s :=
    Subtype.ext h
  have hUpper (s : ChordInterval) (h : pinchedSlice 0 (s, 1) = pinchedSlice 1 (s, 1)) :
      signedSquareSide stripHomotopySide 1 (pinchedSlice 0) 1 (pinchedSlice_upper 0) s =
        signedSquareSide stripHomotopySide 1 (pinchedSlice 1) 1 (pinchedSlice_upper 1) s :=
    Subtype.ext h
  simp only [signedSquareClass_boundary, hOut, hIn,
    hLower 0 (pinchedSlice_left 0), hLower 1 (pinchedSlice_right 0),
    hUpper 0 (pinchedSlice_left 1), hUpper 1 (pinchedSlice_right 1)]

variable {Y O : Type} [TopologicalSpace Y]

private theorem signedSquareClass_congr (L : O → Set Y) (a b : O) {F G : C(Square, Y)}
    (h : F = G) (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b) :
    signedSquareClass L a b F hF₀ hF₁ = signedSquareClass L a b G hG₀ hG₁ := by
  subst G
  rfl

/-- The signed integral class is invariant under an actual homotopy that
preserves both labelled sides and fixes both full exterior chord paths. -/
theorem signedSquareClass_eq_of_fixed_end_homotopy (L : O → Set Y) (a b : O)
    (u v : C(Square, Y)) (hu₀ : ∀ s, u (s, 0) ∈ L a) (hu₁ : ∀ s, u (s, 1) ∈ L b)
    (hv₀ : ∀ s, v (s, 0) ∈ L a) (hv₁ : ∀ s, v (s, 1) ∈ L b)
    (H : u.Homotopy v) (output input : C(ChordInterval, Y))
    (hLower : ∀ τ s, H (τ, (s, 0)) ∈ L a) (hUpper : ∀ τ s, H (τ, (s, 1)) ∈ L b)
    (hOutput : ∀ τ t, H (τ, (0, t)) = output t)
    (hInput : ∀ τ t, H (τ, (1, t)) = input t) :
    signedSquareClass L a b u hu₀ hu₁ = signedSquareClass L a b v hv₀ hv₁ := by
  obtain ⟨F, hF⟩ := exists_pinchStripHomotopy_factor H.toContinuousMap output input hOutput hInput
  have hRead (τ s t : ChordInterval) : F (pinchStripHomotopy (τ, s, t)) = H (τ, (s, t)) :=
    DFunLike.congr_fun hF (τ, s, t)
  let ρ : Fin 2 → O := ![a,b]
  have hSide (i : Fin 2) : MapsTo (TopCat.ofHom F) (stripHomotopySide i) (L (ρ i)) := by
    intro q hq
    obtain ⟨⟨τ, s, t⟩, rfl⟩ := pinchStripHomotopy_surjective q
    change t = (if i = 0 then 0 else 1) at hq
    change F (pinchStripHomotopy (τ, s, t)) ∈ L (ρ i)
    rw [hRead]
    fin_cases i
    · have ht : t = 0 := by simpa using hq
      rw [ht]
      exact hLower τ s
    · have ht : t = 1 := by simpa using hq
      rw [ht]
      exact hUpper τ s
  have h₀ : F.comp (pinchedSlice 0) = u := by
    apply ContinuousMap.ext
    rintro ⟨s, t⟩
    exact (hRead 0 s t).trans (H.apply_zero (s, t))
  have h₁ : F.comp (pinchedSlice 1) = v := by
    apply ContinuousMap.ext
    rintro ⟨s, t⟩
    exact (hRead 1 s t).trans (H.apply_one (s, t))
  have hClass := congrArg
    (fun c : PolygonClass (TopCat.of StripHomotopySource) stripHomotopySide ↦
      PolygonClass.map stripHomotopySide L (TopCat.ofHom F) ρ hSide c)
    pinchedSlice_class
  rw [signedSquareClass_map, signedSquareClass_map] at hClass
  exact (signedSquareClass_congr L a b h₀ _ _ hu₀ hu₁).symm.trans
    (hClass.trans (signedSquareClass_congr L a b h₁ _ _ hv₀ hv₁))

/-- Concatenating two actual squares along a matching full chord adds
their signed integral classes. The `Path.trans` is the continuous square
obtained by traversing the negative-end piece first. -/
theorem signedSquareClass_path_trans (L : O → Set Y) (a b : O)
    {output middle input : C(ChordInterval, Y)} (u : Path output middle) (v : Path middle input)
    (hu₀ : ∀ s, u s 0 ∈ L a) (hu₁ : ∀ s, u s 1 ∈ L b)
    (hv₀ : ∀ s, v s 0 ∈ L a) (hv₁ : ∀ s, v s 1 ∈ L b) :
    ∃ (h₀ : ∀ s, (u.trans v) s 0 ∈ L a) (h₁ : ∀ s, (u.trans v) s 1 ∈ L b),
      signedSquareClass L a b (u.trans v).toContinuousMap.uncurry h₀ h₁ =
        signedSquareClass L a b u.toContinuousMap.uncurry hu₀ hu₁ +
          signedSquareClass L a b v.toContinuousMap.uncurry hv₀ hv₁ := by
  have hSide (c : O) (t : ChordInterval) (hu : ∀ s, u s t ∈ L c) (hv : ∀ s, v s t ∈ L c)
      (s : ChordInterval) : (u.trans v) s t ∈ L c := by
    rw [Path.trans_apply]
    split_ifs
    · exact hu _
    · exact hv _
  have h₀ := hSide a 0 hu₀ hv₀
  have h₁ := hSide b 1 hu₁ hv₁
  refine ⟨h₀, h₁, (signedSquareClass_subdivision L a b _ h₀ h₁).trans ?_⟩
  exact congrArg₂ (· + ·)
    (signedSquareClass_congr L a b
      (PaperFaithful.Pearl.CappedSquare.pathSquare_trans_left u v) _ _ hu₀ hu₁)
    (signedSquareClass_congr L a b
      (PaperFaithful.Pearl.CappedSquare.pathSquare_trans_right u v) _ _ hv₀ hv₁)

end JainFirst.Floer
