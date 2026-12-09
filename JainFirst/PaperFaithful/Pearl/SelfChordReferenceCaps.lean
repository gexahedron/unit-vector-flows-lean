module

public import JainFirst.StripRelativeClassSquare
public import JainFirst.Floer.Strip
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare

/-! Continuous reference caps for the actual Hamiltonian self-chords.
The integral class uses the same oriented square as a native strip.
The right chord edge stays open, and the other three sides lie in the
same global brane label. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Convexity HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber
open scoped unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {M ι : Type} [TopologicalSpace M]

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" Y => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of Y)) Zₘ
local notation "Interval" => ChordInterval
local notation "Square" => (Interval × Interval)

/-- Regard the continuous chord as a path between its two actual endpoints. -/
@[expose] def continuousChordPath (γ : C(Interval,M)) : Path (γ 0) (γ 1) where
  toContinuousMap := γ
  source' := rfl
  target' := rfl

/-- A reference cap is a homotopy of the actual chord into its own brane
relative to the two endpoints. The positive vertical edge is the given chord. -/
structure SelfChordReferenceCap (L : Set M) (γ : C(Interval,M))
    (h₀ : γ 0 ∈ L) (h₁ : γ 1 ∈ L) where
  trace : Path (⟨γ 0,h₀⟩ : L) ⟨γ 1,h₁⟩
  homotopy : (trace.map continuous_subtype_val).Homotopy (continuousChordPath γ)

namespace SelfChordReferenceCap

variable {L : Set M} {γ : C(Interval,M)} {h₀ : γ 0 ∈ L} {h₁ : γ 1 ∈ L}

instance [SimplyConnectedSpace M] [PathConnectedSpace L] :
    Nonempty (SelfChordReferenceCap L γ h₀ h₁) := by
  let p := PathConnectedSpace.somePath (⟨γ 0,h₀⟩ : L) ⟨γ 1,h₁⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p.map continuous_subtype_val) (continuousChordPath γ)
  exact ⟨⟨p,H⟩⟩

variable (c : SelfChordReferenceCap L γ h₀ h₁)

/-- The literal continuous compact square used by the reference cap. -/
def map : C(Square,M) :=
  c.homotopy.toHomotopy.toContinuousMap

theorem map_left (t : Interval) : c.map (0,t) = c.trace t :=
  c.homotopy.toHomotopy.apply_zero t

theorem map_right (t : Interval) : c.map (1,t) = γ t :=
  c.homotopy.toHomotopy.apply_one t

theorem map_lower (s : Interval) : c.map (s,0) = γ 0 := c.homotopy.source s

theorem map_upper (s : Interval) : c.map (s,1) = γ 1 := c.homotopy.target s

end SelfChordReferenceCap

section Chains

variable {N : Type} [TopologicalSpace N]

private def selfPointChain (x : N) : (Cₛ N).X 0 :=
  squareSimplexChain (X := TopCat.of N) (ContinuousMap.const _ x)

private def selfPathChain (g : C(Interval,N)) : (Cₛ N).X 1 :=
  squareSimplexChain (X := TopCat.of N) (g.comp (simplexWeight 1))

private theorem selfPathChain_boundary (g : C(Interval,N)) :
    (Cₛ N).d 1 0 (selfPathChain g) = selfPointChain (g 1)-selfPointChain (g 0) := by
  rw [selfPathChain, d_squareSimplexChain_one]
  have h₁ : (g.comp (simplexWeight 1)).comp (simplexFace (n := 0) 0) =
      ContinuousMap.const _ (g 1) := by
    ext x
    apply congrArg g
    apply Subtype.ext
    change (simplexFace (n := 0) 0 x).weights 1 = 1
    exact (StdSimplex.weights_map_succAbove_of_eq
      (show (0 : Fin 2).succAbove 0 = 1 from rfl) x).trans (by simp)
  have h₀ : (g.comp (simplexWeight 1)).comp (simplexFace (n := 0) 1) =
      ContinuousMap.const _ (g 0) := by
    ext x
    apply congrArg g
    apply Subtype.ext
    exact StdSimplex.weights_map_succAbove_self (1 : Fin 2) x
  rw [h₁,h₀]
  rfl

private def selfSquareChain (f : C(Square,N)) : (Cₛ N).X 2 :=
  squareSimplexChain (X := TopCat.of N) (f.comp squareLowerTriangle) -
    squareSimplexChain (X := TopCat.of N) (f.comp squareUpperTriangle)

private theorem selfSquareChain_boundary (f : C(Square,N)) :
    (Cₛ N).d 2 1 (selfSquareChain f) =
      squareSimplexChain (X := TopCat.of N) (f.comp (squareHorizontalEdge 0)) -
      squareSimplexChain (X := TopCat.of N) (f.comp (squareHorizontalEdge 1)) +
        (squareSimplexChain (X := TopCat.of N) (f.comp (squareVerticalEdge 1)) -
          squareSimplexChain (X := TopCat.of N) (f.comp (squareVerticalEdge 0))) := by
  rw [selfSquareChain,map_sub,d_squareSimplexChain_two,d_squareSimplexChain_two]
  simp only [ContinuousMap.comp_assoc,squareLowerTriangle_face_zero,
    squareLowerTriangle_face_one,squareLowerTriangle_face_two,squareUpperTriangle_face_zero,
    squareUpperTriangle_face_one,squareUpperTriangle_face_two]
  abel

end Chains

variable (L : ι → Set M) (j : ι)

local notation "Ambient" => TopCat.of M
local notation "incl" => (labelledInclusion Ambient L)

/-- The end chain of the oriented chord. Its endpoint terms are in the
same labelled brane as the three remaining sides of the reference cap. -/
def selfChordEndChain (γ : C(Interval,M))
    (h₀ : γ 0 ∈ L j) (h₁ : γ 1 ∈ L j) : (polygonComplex Ambient L).X 1 :=
  inrX incl 1 (selfPathChain γ) +
    inlX incl 0 1 rfl (PolygonClass.side (X := Ambient) L j 0
      (selfPointChain (⟨γ 0,h₀⟩ : L j)-selfPointChain (⟨γ 1,h₁⟩ : L j)))

private theorem label_selfPathChain (g : C(Interval,L j)) :
    (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 (selfPathChain g)) =
      selfPathChain ((ContinuousMap.subtypeVal (L j)).comp g) := by
  rw [← ModuleCat.comp_apply, PolygonClass.side_labelledInclusion]
  exact chainComplexMap_squareSimplexChain (TopCat.ofHom (ContinuousMap.subtypeVal (L j))) _

private theorem label_selfSide_boundary (l : (Cₛ (L j)).X 1) :
    (labelledChains Ambient L).d 1 0 (PolygonClass.side (X := Ambient) L j 1 l) =
      PolygonClass.side (X := Ambient) L j 0 ((Cₛ (L j)).d 1 0 l) :=
  ConcreteCategory.congr_hom
    ((Sigma.ι (fun k ↦ Cₛ (L k)) j).comm 1 0) l

variable {γ : C(Interval,M)} {h₀ : γ 0 ∈ L j} {h₁ : γ 1 ∈ L j}
  (c : SelfChordReferenceCap (L j) γ h₀ h₁)

private def capSides : (Cₛ (L j)).X 1 :=
  selfPathChain (ContinuousMap.const Interval (⟨γ 0,h₀⟩ : L j)) -
    selfPathChain (ContinuousMap.const Interval (⟨γ 1,h₁⟩ : L j)) -
    selfPathChain c.trace.toContinuousMap

/-- The actual reference cap as an integral polygon class in the
native ambient labelled chain complex. -/
def SelfChordReferenceCap.polygonClass : PolygonClass Ambient L :=
  PolygonClass.ofChains (X := Ambient) L (selfSquareChain c.map) (PolygonClass.side (X := Ambient) L j 1 (capSides L j c))

/-- The cap contributes the positive end charge, before any weighting. -/
theorem SelfChordReferenceCap.boundary_polygonClass :
    PolygonClass.boundary (X := Ambient) L (c.polygonClass L j) = selfChordEndChain L j γ h₀ h₁ := by
  rw [SelfChordReferenceCap.polygonClass,PolygonClass.boundary_ofChains,selfChordEndChain]
  have hSide : (Cₛ (L j)).d 1 0 (capSides L j c) =
      selfPointChain (⟨γ 0,h₀⟩ : L j)-selfPointChain (⟨γ 1,h₁⟩ : L j) := by
    have hStart : c.trace.toContinuousMap 0 = (⟨γ 0,h₀⟩ : L j) := c.trace.source
    have hFinish : c.trace.toContinuousMap 1 = (⟨γ 1,h₁⟩ : L j) := c.trace.target
    simp only [capSides,map_sub,selfPathChain_boundary,ContinuousMap.const_apply,
      sub_self,hStart,hFinish,zero_sub,neg_sub]
  rw [label_selfSide_boundary,hSide]
  have hLower : c.map.comp (squareHorizontalEdge 0) =
      (ContinuousMap.const Interval (γ 0)).comp (simplexWeight 1) := by
    ext x
    exact c.map_lower _
  have hUpper : c.map.comp (squareHorizontalEdge 1) =
      (ContinuousMap.const Interval (γ 1)).comp (simplexWeight 1) := by
    ext x
    exact c.map_upper _
  have hRight : c.map.comp (squareVerticalEdge 1) = γ.comp (simplexWeight 1) := by
    ext x
    exact c.map_right _
  have hLeft : c.map.comp (squareVerticalEdge 0) =
      ((ContinuousMap.subtypeVal (L j)).comp c.trace.toContinuousMap).comp (simplexWeight 1) := by
    ext x
    exact c.map_left _
  have hAmbient : (Cₛ M).d 2 1 (selfSquareChain c.map) -
      (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 (capSides L j c)) = selfPathChain γ := by
    rw [selfSquareChain_boundary,hLower,hUpper,hRight,hLeft]
    change selfPathChain (ContinuousMap.const Interval (γ 0)) -
      selfPathChain (ContinuousMap.const Interval (γ 1)) +
      (selfPathChain γ - selfPathChain ((ContinuousMap.subtypeVal (L j)).comp c.trace.toContinuousMap)) -
      (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 (capSides L j c)) = selfPathChain γ
    have h₀const : (ContinuousMap.subtypeVal (L j)).comp
        (ContinuousMap.const Interval (⟨γ 0,h₀⟩ : L j)) = ContinuousMap.const Interval (γ 0) := by
      ext t
      rfl
    have h₁const : (ContinuousMap.subtypeVal (L j)).comp
        (ContinuousMap.const Interval (⟨γ 1,h₁⟩ : L j)) = ContinuousMap.const Interval (γ 1) := by
      ext t
      rfl
    have hPush : (incl).f 1 (PolygonClass.side (X := Ambient) L j 1 (capSides L j c)) =
        selfPathChain (ContinuousMap.const Interval (γ 0)) - selfPathChain (ContinuousMap.const Interval (γ 1)) -
          selfPathChain ((ContinuousMap.subtypeVal (L j)).comp c.trace.toContinuousMap) := by
      simp only [capSides,map_sub]
      let diff (a b : (Cₛ M).X 1) := a-b
      exact congrArg₂ diff (congrArg₂ diff
        ((label_selfPathChain L j _).trans (congrArg selfPathChain h₀const))
        ((label_selfPathChain L j _).trans (congrArg selfPathChain h₁const)))
        (label_selfPathChain L j c.trace.toContinuousMap)
    rw [hPush]
    abel
  rw [hAmbient]

end JainFirst.Floer
