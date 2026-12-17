module

public import JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.RelativeEvaluation

/-! The signed integral class of an actual self-strip square and its two
chosen reference caps, before weighting or specializing the coefficients. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

variable {M ι : Type} [TopologicalSpace M] (L : ι → Set M) (j : ι)

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)
local notation "Ambient" => TopCat.of M
local notation "incl" => (labelledInclusion Ambient L)

variable (f : C(Square,M))
    (hLower : ∀ s : Interval, f (s,0) ∈ L j)
    (hUpper : ∀ s : Interval, f (s,1) ∈ L j)

private def labelledHorizontalTrace (t : Interval) (h : ∀ s : Interval, f (s,t) ∈ L j) :
    C(Interval,L j) :=
  ⟨fun s ↦ ⟨f (s,t),h s⟩,
    (f.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The native oriented square with both horizontal sides in the same
global brane label. The two vertical edges are open. -/
def selfBraneSquareClass : PolygonClass Ambient L :=
  PolygonClass.ofChains (X := Ambient) L (selfSquareChain f)
    (PolygonClass.side (X := Ambient) L j 1 (selfPathChain (labelledHorizontalTrace L j f 0 hLower) -
      selfPathChain (labelledHorizontalTrace L j f 1 hUpper)))

/-- The end of the oriented native piece is the positive longitudinal
chord charge minus the negative longitudinal chord charge. -/
theorem selfBraneSquareClass_boundary
    {negChord posChord : C(Interval,M)}
    (hNeg : ∀ t : Interval, f (0,t) = negChord t) (hPos : ∀ t : Interval, f (1,t) = posChord t)
    (hNeg0 : negChord 0 ∈ L j) (hNeg1 : negChord 1 ∈ L j)
    (hPos0 : posChord 0 ∈ L j) (hPos1 : posChord 1 ∈ L j) :
    PolygonClass.boundary (X := Ambient) L (selfBraneSquareClass L j f hLower hUpper) =
      selfChordEndChain L j posChord hPos0 hPos1-selfChordEndChain L j negChord hNeg0 hNeg1 := by
  let a := labelledHorizontalTrace L j f 0 hLower
  let b := labelledHorizontalTrace L j f 1 hUpper
  have hAl : a 0 = (⟨negChord 0,hNeg0⟩ : L j) := Subtype.ext (hNeg 0)
  have hAr : a 1 = (⟨posChord 0,hPos0⟩ : L j) := Subtype.ext (hPos 0)
  have hBl : b 0 = (⟨negChord 1,hNeg1⟩ : L j) := Subtype.ext (hNeg 1)
  have hBr : b 1 = (⟨posChord 1,hPos1⟩ : L j) := Subtype.ext (hPos 1)
  have hA : f.comp (squareHorizontalEdge 0) =
      ((ContinuousMap.subtypeVal (L j)).comp a).comp (simplexWeight 1) := by
    ext t
    rfl
  have hB : f.comp (squareHorizontalEdge 1) =
      ((ContinuousMap.subtypeVal (L j)).comp b).comp (simplexWeight 1) := by
    ext t
    rfl
  have hN : f.comp (squareVerticalEdge 0) = negChord.comp (simplexWeight 1) := by
    ext t
    exact hNeg _
  have hP : f.comp (squareVerticalEdge 1) = posChord.comp (simplexWeight 1) := by
    ext t
    exact hPos _
  have hPush : (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 (selfPathChain a-selfPathChain b)) =
      selfPathChain ((ContinuousMap.subtypeVal (L j)).comp a) -
        selfPathChain ((ContinuousMap.subtypeVal (L j)).comp b) := by
    simp only [map_sub]
    exact congrArg₂ (fun x y : (Cₛ M).X 1 ↦ x-y)
      (label_selfPathChain L j a) (label_selfPathChain L j b)
  unfold selfBraneSquareClass selfChordEndChain
  rw [PolygonClass.boundary_ofChains,selfSquareChain_boundary,hA,hB,hN,hP]
  change inrX incl 1 (selfPathChain ((ContinuousMap.subtypeVal (L j)).comp a) -
      selfPathChain ((ContinuousMap.subtypeVal (L j)).comp b) +
      (selfPathChain posChord-selfPathChain negChord) - (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 (selfPathChain a-selfPathChain b))) +
    inlX incl 0 1 rfl ((labelledChains Ambient L).d 1 0
      (PolygonClass.side (X := Ambient) L j 1 (selfPathChain a-selfPathChain b))) = _
  rw [hPush,label_selfSide_boundary]
  simp only [map_add,map_sub,selfPathChain_boundary,hAl,hAr,hBl,hBr]
  abel

private theorem exists_relativeClass_singleLabel (c : (Cₛ M).X 2) (l : (Cₛ (L j)).X 1)
    (hZero : PolygonClass.boundary (X := Ambient) L (PolygonClass.ofChains (X := Ambient) L c (PolygonClass.side (X := Ambient) L j 1 l)) = 0) :
    ∃ B : ↥((TopPair.ofSubset (X := Ambient) (L j)).singularHomology Zₘ 2),
      PolygonClass.disc (X := Ambient) L j B = PolygonClass.ofChains (X := Ambient) L c (PolygonClass.side (X := Ambient) L j 1 l) := by
  rw [PolygonClass.boundary_ofChains] at hZero
  have hAmbient := congrArg (sndX incl 1) hZero
  rw [map_add,← ModuleCat.comp_apply (inrX incl 1),← ModuleCat.comp_apply (inlX incl 0 1 rfl),
    inrX_sndX,inlX_sndX incl 0 1 rfl] at hAmbient
  have h : (Cₛ M).d 2 1 c = (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 l) :=
    sub_eq_zero.mp (show (Cₛ M).d 2 1 c-(incl).f 1 (PolygonClass.side (X := Ambient) L j 1 l) = 0 by simpa using hAmbient)
  have hPair : (Cₛ M).d 2 1 c =
      ((TopPair.ofSubset (X := Ambient) (L j)).singularChainComplexShortComplex Zₘ).f.f 1 l := by
    rwa [← ModuleCat.comp_apply,PolygonClass.side_labelledInclusion] at h
  obtain ⟨z,_,hB⟩ := PolygonClass.disc_ofChains (X := Ambient) L j c l hPair
  exact ⟨_,hB⟩

/-- Two chosen caps of the same chord differ by an integral class of its
own brane pair, with the same signed orientation as the native squares. -/
theorem exists_selfChordCap_relativeDifference {γ : C(Interval,M)}
    {h₀ : γ 0 ∈ L j} {h₁ : γ 1 ∈ L j}
    (q r : SelfChordReferenceCap (L j) γ h₀ h₁) :
    ∃ B : ↥((TopPair.ofSubset (X := Ambient) (L j)).singularHomology Zₘ 2),
      PolygonClass.disc (X := Ambient) L j B = q.polygonClass L j-r.polygonClass L j := by
  let c := selfSquareChain q.map-selfSquareChain r.map
  let l := capSides L j q-capSides L j r
  have hEq : q.polygonClass L j-r.polygonClass L j =
      PolygonClass.ofChains (X := Ambient) L c (PolygonClass.side (X := Ambient) L j 1 l) := by
    simp only [SelfChordReferenceCap.polygonClass,PolygonClass.ofChains,c,l,map_sub]
    abel
  rw [hEq]
  apply exists_relativeClass_singleLabel
  rw [← hEq,map_sub,q.boundary_polygonClass,r.boundary_polygonClass,sub_self]

section Capping

variable {negChord posChord : C(Interval,M)}
  {hNeg0 : negChord 0 ∈ L j} {hNeg1 : negChord 1 ∈ L j}
  {hPos0 : posChord 0 ∈ L j} {hPos1 : posChord 1 ∈ L j}
  (rNeg : SelfChordReferenceCap (L j) negChord hNeg0 hNeg1)
  (rPos : SelfChordReferenceCap (L j) posChord hPos0 hPos1)

/-- Cap a native piece at the two physical ends. The negative cap is
added and the positive cap removed, irrespective of count direction. -/
def closeSelfChordClass (u : PolygonClass Ambient L) : PolygonClass Ambient L :=
  rNeg.polygonClass L j+u-rPos.polygonClass L j

/-- Positive and negative chord end charges cancel before applying a
coefficient character. -/
theorem closeSelfChordClass_boundary (u : PolygonClass Ambient L)
    (hu : PolygonClass.boundary (X := Ambient) L u =
      selfChordEndChain L j posChord hPos0 hPos1-selfChordEndChain L j negChord hNeg0 hNeg1) :
    PolygonClass.boundary (X := Ambient) L (closeSelfChordClass L j rNeg rPos u) = 0 := by
  simp only [closeSelfChordClass,map_sub,map_add,hu,SelfChordReferenceCap.boundary_polygonClass]
  abel

/-- With one fixed self-brane label the closed capped square is carried
by the ordinary integral second relative group of that same pair. -/
theorem exists_selfBraneSquare_cappedRelativeClass
    (hNeg : ∀ t : Interval, f (0,t) = negChord t) (hPos : ∀ t : Interval, f (1,t) = posChord t) :
    ∃ B : ↥((TopPair.ofSubset (X := Ambient) (L j)).singularHomology Zₘ 2),
      PolygonClass.disc (X := Ambient) L j B =
        closeSelfChordClass L j rNeg rPos (selfBraneSquareClass L j f hLower hUpper) := by
  let c := selfSquareChain rNeg.map+selfSquareChain f-selfSquareChain rPos.map
  let l := capSides L j rNeg+
    (selfPathChain (labelledHorizontalTrace L j f 0 hLower)-
      selfPathChain (labelledHorizontalTrace L j f 1 hUpper))-capSides L j rPos
  have hClass : closeSelfChordClass L j rNeg rPos (selfBraneSquareClass L j f hLower hUpper) =
      PolygonClass.ofChains (X := Ambient) L c (PolygonClass.side (X := Ambient) L j 1 l) := by
    simp only [closeSelfChordClass,SelfChordReferenceCap.polygonClass,selfBraneSquareClass,c,l,map_add,map_sub,
      PolygonClass.ofChains]
    abel
  have hZero := closeSelfChordClass_boundary L j rNeg rPos _
    (selfBraneSquareClass_boundary L j f hLower hUpper hNeg hPos hNeg0 hNeg1 hPos0 hPos1)
  rw [hClass] at hZero ⊢
  exact exists_relativeClass_singleLabel L j c l hZero

/-- Recapping changes the class by the negative-end difference minus the
positive-end difference. Both differences themselves have zero end data. -/
theorem closeSelfChordClass_recap
    (qNeg : SelfChordReferenceCap (L j) negChord hNeg0 hNeg1)
    (qPos : SelfChordReferenceCap (L j) posChord hPos0 hPos1) (u : PolygonClass Ambient L) :
    closeSelfChordClass L j qNeg qPos u =
      (qNeg.polygonClass L j-rNeg.polygonClass L j) + closeSelfChordClass L j rNeg rPos u -
        (qPos.polygonClass L j-rPos.polygonClass L j) := by
  unfold closeSelfChordClass
  abel

variable {K : Type} [Field K] (w : PolygonClass (TopCat.of M) L →+ Additive Kˣ)

/-- The native open-end coefficient is the positively capped coefficient
times the positive-end unit divided by the negative-end unit. -/
theorem selfChord_openWeight_eq (u : PolygonClass Ambient L) :
    (w u).toMul = (w (closeSelfChordClass L j rNeg rPos u)).toMul *
      (w (rPos.polygonClass L j)).toMul * (w (rNeg.polygonClass L j)).toMul⁻¹ := by
  have h : closeSelfChordClass L j rNeg rPos u + rPos.polygonClass L j - rNeg.polygonClass L j = u := by
    unfold closeSelfChordClass
    abel
  calc
    _ = (w (closeSelfChordClass L j rNeg rPos u + rPos.polygonClass L j - rNeg.polygonClass L j)).toMul :=
      congrArg (fun b ↦ (w b).toMul) h.symm
    _ = _ := by simp only [map_add, map_sub, toMul_add, toMul_sub, div_eq_mul_inv]

/-- Recapping weights the same physical configurations by the previous
coefficient times the two endpoint factors. -/
theorem selfChord_closedWeight_recap
    (qNeg : SelfChordReferenceCap (L j) negChord hNeg0 hNeg1)
    (qPos : SelfChordReferenceCap (L j) posChord hPos0 hPos1) (u : PolygonClass Ambient L) :
    (w (closeSelfChordClass L j qNeg qPos u)).toMul =
      (w (qNeg.polygonClass L j - rNeg.polygonClass L j)).toMul *
        (w (closeSelfChordClass L j rNeg rPos u)).toMul *
        (w (qPos.polygonClass L j - rPos.polygonClass L j)).toMul⁻¹ := by
  rw [closeSelfChordClass_recap L j rNeg rPos qNeg qPos u]
  simp only [map_add, map_sub, toMul_add, toMul_sub, div_eq_mul_inv]

end Capping
end JainFirst.Floer
