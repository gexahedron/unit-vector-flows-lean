module

public import JainFirst.Floer.ChordReversalChains
public import JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.StripRelativeClassSquare

/-!
# The ambient correction for rescheduling a capped chord

An endpoint-preserving schedule changes the literal singular chord edge.
The correction is a difference of square prisms, with all four triangles
factoring through the original chord.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set
open HomologicalComplex.homotopyCofiber

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ
local notation "Square" => ChordInterval × ChordInterval

/-- Linear interpolation between the original time and the new schedule. -/
def capTimeHomotopy (ρ : C(ChordInterval, ChordInterval)) : C(Square, ChordInterval) := by
  let g (p : Square) := (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * (ρ p.2 : ℝ)
  have hg (p : Square) : g p ∈ Icc (0 : ℝ) 1 := by
    have hs : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
    refine ⟨add_nonneg (mul_nonneg hs p.2.property.1)
      (mul_nonneg p.1.property.1 (ρ p.2).property.1), ?_⟩
    calc
      g p ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left p.2.property.2 hs)
          (mul_le_mul_of_nonneg_left (ρ p.2).property.2 p.1.property.1)
      _ = 1 := by ring
  have hc : Continuous g := by
    have h₁ : Continuous (fun p : Square => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have h₂ : Continuous (fun p : Square => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have hρ : Continuous (fun p : Square => (ρ p.2 : ℝ)) :=
      continuous_subtype_val.comp (ρ.continuous.comp continuous_snd)
    exact ((continuous_const.sub h₁).mul h₂).add (h₁.mul hρ)
  exact ⟨fun p => ⟨g p, hg p⟩, hc.subtype_mk _⟩

@[simp] theorem capTimeHomotopy_coe (ρ : C(ChordInterval, ChordInterval)) (p : Square) :
    (capTimeHomotopy ρ p : ℝ) =
      (1 - (p.1 : ℝ)) * (p.2 : ℝ) + (p.1 : ℝ) * (ρ p.2 : ℝ) := rfl

private theorem capTimeHomotopy_left (ρ : C(ChordInterval, ChordInterval)) :
    signedSquareEnd (capTimeHomotopy ρ) 0 = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change (capTimeHomotopy ρ (0, t) : ℝ) = t
  simp

private theorem capTimeHomotopy_right (ρ : C(ChordInterval, ChordInterval)) :
    signedSquareEnd (capTimeHomotopy ρ) 1 = ρ := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  change (capTimeHomotopy ρ (1, t) : ℝ) = ρ t
  simp

private theorem capTimeHomotopy_horizontal (ρ : C(ChordInterval, ChordInterval))
    (t : ChordInterval) (hρ : ρ t = t) :
    (capTimeHomotopy ρ).comp (squareHorizontalEdge t) =
      (ContinuousMap.snd : C(Square, ChordInterval)).comp (squareHorizontalEdge t) := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  change (capTimeHomotopy ρ (orientedEdge q, t) : ℝ) = (t : ℝ)
  rw [capTimeHomotopy_coe, hρ]
  ring

/-- A chain on the parameter interval with boundary the rescheduled edge
minus the original one. Subtracting the stationary prism cancels the
constant end edges in the unnormalized chain complex. -/
def capTimeCorrectionChain (ρ : C(ChordInterval, ChordInterval)) : (Cₛ ChordInterval).X 2 :=
  (simplexChain ((capTimeHomotopy ρ).comp lowerTriangle) -
    simplexChain ((capTimeHomotopy ρ).comp upperTriangle)) -
  (simplexChain ((ContinuousMap.snd : C(Square, ChordInterval)).comp lowerTriangle) -
    simplexChain ((ContinuousMap.snd : C(Square, ChordInterval)).comp upperTriangle))

theorem capTimeCorrectionChain_boundary (ρ : C(ChordInterval, ChordInterval))
    (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    (Cₛ ChordInterval).d 2 1 (capTimeCorrectionChain ρ) =
      simplexChain (ρ.comp orientedEdge) - simplexChain orientedEdge := by
  rw [capTimeCorrectionChain, map_sub, square_ambient_boundary, square_ambient_boundary]
  have hid (s : ChordInterval) :
      signedSquareEnd (ContinuousMap.snd : C(Square, ChordInterval)) s = ContinuousMap.id _ := rfl
  simp only [capTimeHomotopy_left, capTimeHomotopy_right, capTimeHomotopy_horizontal ρ 0 h₀,
    capTimeHomotopy_horizontal ρ 1 h₁, hid, ContinuousMap.id_comp]
  abel

variable {Y W O V : Type} [TopologicalSpace Y] [TopologicalSpace W]

/-- The rescheduling correction on an oriented chord contributes only an
ambient chain. It is defined by pushforward from the parameter interval. -/
def capTimeCorrectionClass (A : O → Set Y) (γ : C(ChordInterval, Y))
    (ρ : C(ChordInterval, ChordInterval)) : PolygonClass (TopCat.of Y) A :=
  PolygonClass.ofChains (X := TopCat.of Y) A
    ((𝔐 (TopCat.ofHom γ)).f 2 (capTimeCorrectionChain ρ)) 0

theorem capTimeCorrectionClass_boundary (A : O → Set Y) (γ : C(ChordInterval, Y))
    (ρ : C(ChordInterval, ChordInterval)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1) :
    PolygonClass.boundary (X := TopCat.of Y) A (capTimeCorrectionClass A γ ρ) =
      inrX (labelledInclusion (TopCat.of Y) A) 1
        (simplexChain ((γ.comp ρ).comp orientedEdge) - simplexChain (γ.comp orientedEdge)) := by
  rw [capTimeCorrectionClass, PolygonClass.boundary_ofChains]
  simp only [map_zero, sub_zero, add_zero]
  have hcomm := ConcreteCategory.congr_hom ((𝔐 (TopCat.ofHom γ)).comm 2 1)
    (capTimeCorrectionChain ρ)
  change (Cₛ Y).d 2 1 ((𝔐 (TopCat.ofHom γ)).f 2 (capTimeCorrectionChain ρ)) =
    (𝔐 (TopCat.ofHom γ)).f 1 ((Cₛ ChordInterval).d 2 1 (capTimeCorrectionChain ρ)) at hcomm
  have hmap (a : C(StdSimplex ℝ (Fin 2), ChordInterval)) :
      (𝔐 (TopCat.ofHom γ)).f 1 (simplexChain a) = simplexChain (γ.comp a) :=
    chainComplexMap_squareSimplexChain _ _
  rw [hcomm, capTimeCorrectionChain_boundary ρ h₀ h₁, map_sub]
  simp only [hmap, ContinuousMap.comp_assoc]

theorem capTimeCorrectionClass_map (A : O → Set Y) (B : V → Set W)
    (f : TopCat.of Y ⟶ TopCat.of W) (label : O → V)
    (hf : ∀ i, MapsTo f (A i) (B (label i))) (γ : C(ChordInterval, Y))
    (ρ : C(ChordInterval, ChordInterval)) :
    PolygonClass.map A B f label hf (capTimeCorrectionClass A γ ρ) =
      capTimeCorrectionClass B (f.hom.comp γ) ρ := by
  rw [capTimeCorrectionClass, capTimeCorrectionClass, PolygonClass.map_ofChains, map_zero]
  congr 1
  rw [← ModuleCat.comp_apply, SSet.chainComplexMap_f_comp, ← Functor.map_comp]
  rfl

end JainFirst.Floer
