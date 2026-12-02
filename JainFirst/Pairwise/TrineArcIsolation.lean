module

public import JainFirst.Pairwise.TrinePrescribedArcs
public import JainFirst.Pairwise.TrineNativeScalarClassification
public import JainFirst.Native.StripOrbitNeighborhood
public import JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.StripTopologyCore

/-! The two explicit arcs are isolated in the actual native translation
quotient. Compactified image containment and one coordinate sign give an
open isolating neighborhood after the proved local classification. -/

@[expose] public noncomputable section

open Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14 NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- The sign of the first sphere's second coordinate separates the arcs. -/
def arcHalfSpace (negative : Bool) : Set TrineProduct :=
  if negative then {p | (p.1 : Vec3) 1<0} else {p | 0<(p.1 : Vec3) 1}

theorem isOpen_arcHalfSpace (negative : Bool) : IsOpen (arcHalfSpace negative) := by
  have hc : Continuous (fun p : TrineProduct ↦ (p.1 : Vec3) 1) :=
    (contMDiff_sphereCoordinate 1).continuous.comp continuous_fst
  cases negative
  · exact isOpen_lt continuous_const hc
  · exact isOpen_lt hc continuous_const

/-- Every finite point of an explicit arc lies strictly in its own half-space. -/
theorem globalArcMap_mem_arcHalfSpace_iff (other negative : Bool)
    (ε : ℝ) (hε : 0<ε) (s : ℝ) (t : ChordInterval) (n : Bool) :
    globalArcMap other negative ε hε (stripParameter s,t) ∈ arcHalfSpace n ↔ negative=n := by
  have hp : 0<Real.sin (positiveGradientAngle ε s) := by
    rw [sin_positiveGradientAngle]
    exact div_pos zero_lt_one (Real.cosh_pos _)
  cases negative <;> cases n <;>
    simp [arcHalfSpace,globalArcMap_secondCoordinate,arcAngle,negativeGradientAngle,
      Real.sin_neg,hp,not_lt.mpr hp.le]

/-- The full compactified arc lies in its specified open model component. -/
theorem globalArcMap_mem_model (other negative : Bool) (ε : ℝ) (hε : 0<ε) (z : Square) :
    globalArcMap other negative ε hε z ∈
      modelSwap other '' (localModelTube : Set TrineProduct) := by
  let q := (flatArc negative ε hε z).1
  refine ⟨ambientMap (axisPoint q),?_,?_⟩
  · apply cleanCircle_subset_localModelTube
    rw [cleanCircle_eq_axis_range]
    exact mem_range_self q
  · exact modelSwap_ambientMap other (axisPoint q)

/-- The two open model components determine their Boolean label uniquely. -/
theorem modelTube_component_eq {other other' : Bool} {p : TrineProduct}
    (hp : p ∈ modelSwap other '' (localModelTube : Set TrineProduct))
    (hp' : p ∈ modelSwap other' '' (localModelTube : Set TrineProduct)) :
    other=other' := by
  cases other <;> cases other'
  · rfl
  · have h : p ∈ localModelTube := by simpa [modelSwap] using hp
    exact False.elim (Set.disjoint_left.mp localModelTube_disjoint_swap h hp')
  · have h : p ∈ localModelTube := by simpa [modelSwap] using hp'
    exact False.elim (Set.disjoint_left.mp localModelTube_disjoint_swap h hp)
  · rfl

/-- The actual native class of either prescribed arc is isolated using only
local classification and the compact-open quotient topology. -/
theorem prescribedArcClass_isOpen
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0<ε) (hεsmall : ε^2 ≤ 1)
    (hH : ∀ t x, D.hamiltonian (t,x)=globalHamiltonian ε x)
    (hJC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ globalTrine ∩ globalEquators,
      ∀ w : TangentSpace I₃ p,
        D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    {U : Set TrineProduct} (hU : IsOpen U) (hCU : globalTrine ∩ globalEquators ⊆ U)
    (hJU : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w=globalStructure p w)
    (other negative : Bool) :
    IsOpen ({prescribedArcClass D ε hH hJC other negative hε} :
      Set (StripModuli (prescribedArcChord D ε hH other true)
        (prescribedArcChord D ε hH other false))) := by
  let N := {u : Strip D (prescribedArcChord D ε hH other true)
    (prescribedArcChord D ε hH other false) // u.Nonstationary}
  let a : N := ⟨prescribedArcStrip D ε hH hJC other negative hε,
    prescribedArcStrip_nonstationary D ε hH hJC other negative hε⟩
  let W : Set TrineProduct := (modelSwap other '' (localModelTube : Set TrineProduct)) ∩ U
  have hW : IsOpen W :=
    ((modelSwap other).toHomeomorph.isOpenMap _ localModelTube.isOpen).inter hU
  apply isOpen_singleton_stripPoint_of_local_classification D _ _ a hW
    (isOpen_arcHalfSpace negative) (stripParameter 0,chordStart)
  · intro z
    exact ⟨globalArcMap_mem_model other negative ε hε z,
      hCU (globalArcMap_boundaries other negative ε hε z)⟩
  · exact (globalArcMap_mem_arcHalfSpace_iff other negative ε hε 0 chordStart negative).2 rfl
  · intro v hv hsign
    have hmodel : (∀ z, v.val.map z ∈ localModelTube) ∨
        (∀ z, v.val.map z ∈ swapLast '' (localModelTube : Set TrineProduct)) := by
      cases other
      · exact Or.inl (fun z ↦ by simpa [W,modelSwap] using (hv z).1)
      · exact Or.inr (fun z ↦ (hv z).1)
    have hJv (z : ℝ × ℝ) (hz : z ∈ openStrip)
        (w : TangentSpace I₃ (stripMap v.val.map z)) :
        D.complexStructure.tangentEndomorphism (z.2,stripMap v.val.map z) w=
          globalStructure (stripMap v.val.map z) w :=
      hJU z.2 ⟨hz.1.le,hz.2.le⟩ _ (hv (stripParameter z.1,chordParameter z.2)).2 w
    obtain ⟨other',negative',shift,he⟩ :=
      nativeStrip_exists_arc_translate_of_model ε hε hεsmall hH v.val v.property hmodel hJv
    have hother : other'=other := modelTube_component_eq
      (globalArcMap_mem_model other' negative' ε hε (stripParameter (0+shift),chordStart))
      ((he 0 chordStart) ▸ (hv (stripParameter 0,chordStart)).1)
    subst other'
    have hn : negative'=negative :=
      (globalArcMap_mem_arcHalfSpace_iff other negative' ε hε (0+shift) chordStart negative).1
        ((he 0 chordStart) ▸ hsign)
    subst negative'
    exact Quotient.sound ⟨shift,he⟩

end JainFirst.Pairwise.TrineAmbient
