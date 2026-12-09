module

public import JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
public import JainFirst.PaperFaithful.Pearl.ProjectedCappedRelativeClass
import all JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.RelativeEvaluation

/-! The signed integral class of a compactified mixed piece with one
physical chord edge and three edges on its own brane. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open JainFirst.PaperFaithful.Pearl
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {M ι : Type} [TopologicalSpace M] (L : ι → Set M) (j : ι)

local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)
local notation "Ambient" => TopCat.of M
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "incl" => (labelledInclusion Ambient L)

private def verticalBraneTrace (f : C(Square,M)) (s : Interval)
    (h : ∀ t : Interval, f (s,t) ∈ L j) : C(Interval,L j) :=
  ⟨fun t ↦ ⟨f (s,t),h t⟩,
    (f.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

private def selfBraneSideClass (g : C(Interval,L j)) : PolygonClass Ambient L :=
  PolygonClass.ofChains (X := Ambient) L 0
    (PolygonClass.side (X := Ambient) L j 1 (selfPathChain g))

private theorem selfBraneSideClass_boundary (g : C(Interval,L j)) :
    PolygonClass.boundary (X := Ambient) L (selfBraneSideClass L j g) =
      -selfChordEndChain L j ((ContinuousMap.subtypeVal (L j)).comp g)
        (g 0).property (g 1).property := by
  have h₀ : (⟨((ContinuousMap.subtypeVal (L j)).comp g) 0,(g 0).property⟩ : L j) = g 0 := Subtype.ext rfl
  have h₁ : (⟨((ContinuousMap.subtypeVal (L j)).comp g) 1,(g 1).property⟩ : L j) = g 1 := Subtype.ext rfl
  rw [selfBraneSideClass,PolygonClass.boundary_ofChains,label_selfPathChain,label_selfSide_boundary,
    selfPathChain_boundary,selfChordEndChain,h₀,h₁]
  simp only [map_zero,zero_sub,map_neg,map_sub]
  abel

private abbrev chordEndSign (positive : Bool) : ℤ := if positive then 1 else -1

variable (f : C(Square,M))
  (hLower : ∀ s : Interval, f (s,0) ∈ L j)
  (hUpper : ∀ s : Interval, f (s,1) ∈ L j)
  (positive : Bool)
  (hClosed : ∀ t : Interval, f ((if positive then 0 else 1),t) ∈ L j)

/-- The actual two triangles of the mixed square, with its third
labelled side on the closed longitudinal edge. -/
def selfBraneHalfSquareClass : PolygonClass Ambient L :=
  selfBraneSquareClass L j f hLower hUpper -
    chordEndSign positive • selfBraneSideClass L j
      (verticalBraneTrace L j f (if positive then 0 else 1) hClosed)

/-- The remaining open charge has the sign of the physical longitudinal
end on which the actual chord lies. -/
theorem selfBraneHalfSquareClass_boundary {γ : C(Interval,M)}
    (hChord : ∀ t : Interval, f ((if positive then 1 else 0),t) = γ t)
    (h₀ : γ 0 ∈ L j) (h₁ : γ 1 ∈ L j) :
    PolygonClass.boundary (X := Ambient) L (selfBraneHalfSquareClass L j f hLower hUpper positive hClosed) =
      (if positive then (1 : ℤ) else -1) • selfChordEndChain L j γ h₀ h₁ := by
  cases positive
  · let g := verticalBraneTrace L j f 1 hClosed
    have hg (t : Interval) : f (1,t) = ((ContinuousMap.subtypeVal (L j)).comp g) t := rfl
    have hRaw := selfBraneSquareClass_boundary L j f hLower hUpper hChord hg h₀ h₁
      (g 0).property (g 1).property
    simp only [selfBraneHalfSquareClass,chordEndSign,Bool.false_eq_true,ite_false,neg_one_zsmul,sub_neg_eq_add]
    change PolygonClass.boundary (X := Ambient) L
      (selfBraneSquareClass L j f hLower hUpper + selfBraneSideClass L j g) = _
    rw [map_add,hRaw,selfBraneSideClass_boundary]
    abel
  · let g := verticalBraneTrace L j f 0 hClosed
    have hg (t : Interval) : f (0,t) = ((ContinuousMap.subtypeVal (L j)).comp g) t := rfl
    have hRaw := selfBraneSquareClass_boundary L j f hLower hUpper hg hChord
      (g 0).property (g 1).property h₀ h₁
    simp only [selfBraneHalfSquareClass,chordEndSign,ite_true,one_zsmul]
    change PolygonClass.boundary (X := Ambient) L
      (selfBraneSquareClass L j f hLower hUpper - selfBraneSideClass L j g) = _
    rw [map_sub,hRaw,selfBraneSideClass_boundary]
    abel

variable {γ : C(Interval,M)} {h₀ : γ 0 ∈ L j} {h₁ : γ 1 ∈ L j}
  (r : SelfChordReferenceCap (L j) γ h₀ h₁)

/-- Attach the fixed chord cap with the sign that cancels the mixed
piece's open charge. -/
def closeSelfChordHalfClass (u : PolygonClass Ambient L) : PolygonClass Ambient L :=
  u - chordEndSign positive • r.polygonClass L j

/-- The concrete signed ambient chain after cancelling the open chord. -/
def selfBraneHalfCappedAmbientChain : (Cₛ M).X 2 :=
  selfSquareChain f - chordEndSign positive • selfSquareChain r.map

private def selfBraneHalfCappedSideChain : (Cₛ (L j)).X 1 :=
  selfPathChain (labelledHorizontalTrace L j f 0 hLower) -
    selfPathChain (labelledHorizontalTrace L j f 1 hUpper) -
    chordEndSign positive • selfPathChain (verticalBraneTrace L j f (if positive then 0 else 1) hClosed) -
    chordEndSign positive • capSides L j r

private theorem selfBraneHalfCappedChains_class :
    closeSelfChordHalfClass L j positive r (selfBraneHalfSquareClass L j f hLower hUpper positive hClosed) =
      PolygonClass.ofChains (X := Ambient) L (selfBraneHalfCappedAmbientChain L j f positive r)
        (PolygonClass.side (X := Ambient) L j 1 (selfBraneHalfCappedSideChain L j f hLower hUpper positive hClosed r)) := by
  cases positive <;>
    simp only [closeSelfChordHalfClass,selfBraneHalfSquareClass,selfBraneSquareClass,selfBraneSideClass,
      SelfChordReferenceCap.polygonClass,selfBraneHalfCappedAmbientChain,selfBraneHalfCappedSideChain,
      PolygonClass.ofChains,chordEndSign,Bool.false_eq_true,ite_false,ite_true,neg_one_zsmul,one_zsmul,
      sub_neg_eq_add,map_add,map_sub,map_neg,map_zero,zero_sub] <;> abel

variable (hChord : ∀ t : Interval, f ((if positive then 1 else 0),t) = γ t)

include hChord in
private theorem selfBraneHalfCappedChains_boundary :
    PolygonClass.boundary (X := Ambient) L
      (PolygonClass.ofChains (X := Ambient) L (selfBraneHalfCappedAmbientChain L j f positive r)
        (PolygonClass.side (X := Ambient) L j 1 (selfBraneHalfCappedSideChain L j f hLower hUpper positive hClosed r))) = 0 := by
  rw [← selfBraneHalfCappedChains_class,closeSelfChordHalfClass,map_sub,map_zsmul,
    selfBraneHalfSquareClass_boundary L j f hLower hUpper positive hClosed hChord h₀ h₁,
    r.boundary_polygonClass]
  exact sub_self _

/-- Project the actual signed triangle chains to the relative homology
of the mixed piece's own brane before applying the common character. -/
def selfBraneHalfSquareCappedRelativeClass : ↥((TopPair.ofSubset (X := Ambient) (L j)).singularHomology Zₘ 2) :=
  projectedCappedRelativeClass L j (selfBraneHalfCappedAmbientChain L j f positive r)
    (selfBraneHalfCappedSideChain L j f hLower hUpper positive hClosed r)
    (selfBraneHalfCappedChains_boundary L j f hLower hUpper positive hClosed r hChord)

/-- The ordinary class read from the projected chain gives the exact
capped class in the common labelled ambient complex. -/
theorem disc_selfBraneHalfSquareCappedRelativeClass :
    PolygonClass.disc (X := Ambient) L j
      (selfBraneHalfSquareCappedRelativeClass L j f hLower hUpper positive hClosed r hChord) =
        closeSelfChordHalfClass L j positive r (selfBraneHalfSquareClass L j f hLower hUpper positive hClosed) := by
  unfold selfBraneHalfSquareCappedRelativeClass
  rw [disc_projectedCappedRelativeClass]
  exact (selfBraneHalfCappedChains_class L j f hLower hUpper positive hClosed r).symm

variable {K : Type} [Field K] (w : PolygonClass (TopCat.of M) L →+ Additive Kˣ)

/-- On either mixed half, recover its original open coefficient using
the same single generator unit that gauges the native differential. -/
theorem selfChordHalf_openWeight_eq (u : PolygonClass Ambient L) :
    (w u).toMul = (w (closeSelfChordHalfClass L j positive r u)).toMul *
      (if positive then (w (r.polygonClass L j)).toMul else (w (r.polygonClass L j)).toMul⁻¹) := by
  cases positive
  · simp only [closeSelfChordHalfClass,chordEndSign,Bool.false_eq_true,ite_false,neg_one_zsmul,sub_neg_eq_add,
      map_add,toMul_add]
    group
  · simp only [closeSelfChordHalfClass,chordEndSign,ite_true,one_zsmul,map_sub,toMul_sub,div_eq_mul_inv]
    group

end JainFirst.Floer
