module

public import JainFirst.Unconditional.FixedContinuationChain.Telescope
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrismClass
public import JainFirst.Pairwise.SignedSquareEndpointGauge
public import JainFirst.Pairwise.TrineNativeThomChainClass
public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore

/-! Use one prism to compare each actual lower collar with its tapered
representative. Record the full end trajectories before cancellation.
The contractible source rows are those of RetainedMovingKCollarPrismClass. -/


@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct

open GraphTrace NativeCylindricalSelectedComparison
set_option Elab.async false
local notation "CI" => ChordInterval
local notation "Square" => ChordInterval × ChordInterval
local notation "Cube" => ChordInterval × (ChordInterval × ChordInterval)
local notation "side" d:max => ite (d = true) chordFinish chordStart

private def prismRows (b : Bool) : Set Cube :=
  {z | z.2 = if b then (chordFinish,chordStart) else (chordStart,chordFinish)}

private def prismRowHomeomorph (b : Bool) :
    prismRows b ≃ₜ CI where
  toFun := fun z ↦ z.val.1
  invFun := fun s ↦ ⟨(s, if b then (chordFinish,chordStart) else (chordStart,chordFinish)), rfl⟩
  left_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv := fun _ ↦ rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

private instance (b : Bool) : ContractibleSpace (prismRows b) :=
  (prismRowHomeomorph b).contractibleSpace

private theorem row_lower (τ s : CI) : originalCollarPrism (τ,(s,0)) ∈ prismRows false :=
  congrArg Prod.snd (originalCollarPrism_lower τ s)

private theorem row_upper (τ s : CI) : originalCollarPrism (τ,(s,1)) ∈ prismRows true :=
  congrArg Prod.snd (originalCollarPrism_upper τ s)

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R}

structure Piece (W : NativeCylindricalTestWindow hR) (L : Bool → Set (Xₘ D)) where
  map : C(Square,Xₘ D)
  clock : CI → ℝ
  continuous : Continuous clock
  low : ∀ s, originalCollarPrismPush W continuous map (s,(chordStart,chordFinish)) ∈ L false
  high : ∀ s, originalCollarPrismPush W continuous map (s,(chordFinish,chordStart)) ∈ L true

namespace Piece

variable {W : NativeCylindricalTestWindow hR} {L : Bool → Set (Xₘ D)} (p : Piece W L)

def face (d : Bool) : ℝ × (I → Xₘ D) :=
  (p.clock (side d),fun t ↦ p.map (side d,t))

def prism : C(Cube, Xₘ D) := originalCollarPrismPush W p.continuous p.map

private theorem maps (b : Bool) : MapsTo p.prism (prismRows b) (L b) := by
  rintro ⟨s,t⟩ ht
  change t = if b then (chordFinish,chordStart) else (chordStart,chordFinish) at ht
  subst t
  cases b
  · exact p.low s
  · exact p.high s

def slice (τ : CI) : C(Square,Xₘ D) := p.prism.comp (collarPrismSlice originalCollarPrism τ)

theorem slice_low (τ s : CI) : p.slice τ (s,0) ∈ L false :=
  p.maps false (row_lower τ s)

theorem slice_high (τ s : CI) : p.slice τ (s,1) ∈ L true :=
  p.maps true (row_upper τ s)

def classAt (τ : CI) : PolygonClass (TopCat.of (Xₘ D)) L :=
  signedSquareClass L false true (p.slice τ) (p.slice_low τ) (p.slice_high τ)

def trace (d : Bool) : C(Square,Xₘ D) := p.prism.comp (collarPrismEnd originalCollarPrism (side d))

def correction (d : Bool) : PolygonClass (TopCat.of (Xₘ D)) L :=
  signedSquareClass L false true (p.trace d)
    (fun τ ↦ p.slice_low τ (side d)) (fun τ ↦ p.slice_high τ (side d))

theorem class_correction :
    p.classAt 1 = p.classAt 0 + p.correction true - p.correction false := by
  have h := signedSquareClass_collarPrism_correction prismRows originalCollarPrism row_lower row_upper
    (fun τ s ↦ (originalCollarPrism_lower τ s).trans (originalCollarPrism_lower 0 s).symm)
    (fun τ s ↦ (originalCollarPrism_upper τ s).trans (originalCollarPrism_upper 0 s).symm)
  have he := congrArg (fun c : PolygonClass (TopCat.of Cube) prismRows ↦
    PolygonClass.map prismRows L (TopCat.ofHom p.prism) id p.maps c) h
  rw [map_sub,map_add,signedSquareClass_map,signedSquareClass_map,
    signedSquareClass_map,signedSquareClass_map] at he
  exact he

theorem trace_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) :
    p.trace d = q.trace j := by
  have hc : p.clock (side d) = q.clock (side j) := congrArg Prod.fst h
  have hu (t : I) : p.map (side d,t) = q.map (side j,t) :=
    congrFun (congrArg Prod.snd h) t
  have hh (t r : I) : p.prism (side d,(t,r)) = q.prism (side j,(t,r)) := by
    change planarGaugeMotion W (-((r : ℝ)*p.clock (side d))) (p.map (side d,t)) =
      planarGaugeMotion W (-((r : ℝ)*q.clock (side j))) (q.map (side j,t))
    rw [hc,hu]
  apply ContinuousMap.ext
  rintro ⟨τ,t⟩
  exact hh (originalCollarPrism (τ,(side d,t))).2.1 (originalCollarPrism (τ,(side d,t))).2.2

omit [Fintype D] in
private theorem class_congr {f g : C(Square,Xₘ D)} (h : f = g)
    (hf₀ : ∀ s, f (s,0) ∈ L false) (hf₁ : ∀ s, f (s,1) ∈ L true)
    (hg₀ : ∀ s, g (s,0) ∈ L false) (hg₁ : ∀ s, g (s,1) ∈ L true) :
    signedSquareClass L false true f hf₀ hf₁ = signedSquareClass L false true g hg₀ hg₁ := by
  subst g
  rfl

theorem correction_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) :
    p.correction d = q.correction j :=
  class_congr (trace_eq h) _ _ _ _

theorem path_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) (τ : I) :
    signedSquareEnd (p.slice τ) (side d) = signedSquareEnd (q.slice τ) (side j) :=
  ContinuousMap.ext (fun t ↦ DFunLike.congr_fun (trace_eq h) (τ,t))

def endChain (τ : I) (d : Bool) : (polygonComplex (TopCat.of (Xₘ D)) L).X 1 :=
  signedChordEndChain L false true (signedSquareEnd (p.slice τ) (side d))
    (p.slice_low τ (side d)) (p.slice_high τ (side d))

theorem boundary_classAt (τ : I) :
    PolygonClass.boundary (X := TopCat.of (Xₘ D)) L (p.classAt τ) =
      p.endChain τ true - p.endChain τ false :=
  signedSquareClass_boundary_eq_endChain_sub L false true (p.slice τ) (p.slice_low τ) (p.slice_high τ)

theorem endChain_eq {p q : Piece W L} {d j : Bool} (h : p.face d = q.face j) (τ : I) :
    p.endChain τ d = q.endChain τ j := by
  unfold endChain
  simp only [path_eq h τ]

end Piece

end JainFirst.Unconditional.FixedContinuationChain
