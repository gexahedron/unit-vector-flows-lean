module

public import JainFirst.Pairwise.TrinePairLift
public import JainFirst.Pairwise.TrineCompactModelNeighborhood

/-! Concrete coordinate lifts of actual compactified strips, including the
literal boundary conditions and uniform convergence at both ends. -/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- The factor swap that identifies either model component with the first. -/
def modelSwap (other : Bool) : TrineProduct ≃ₘ⟮I₃,I₃⟯ TrineProduct :=
  if other then swapLast else Diffeomorph.refl I₃ TrineProduct ∞

@[simp] theorem modelSwap_twice (other : Bool) (p : TrineProduct) :
    modelSwap other (modelSwap other p)=p := by
  cases other <;> rfl

@[simp] theorem modelSwap_ambientMap (other : Bool) (z : ambientDomain) :
    modelSwap other (ambientMap z)=circleMap other z := by
  cases other <;> rfl

/-- An actual smooth square in either exact model has a continuous, smooth
coordinate lift in the correct normal-angle branch. -/
theorem exists_circleModel_lift (other : Bool) (u : C(Square,TrineProduct))
    (hu : ContMDiffOn IP I₃ ∞ (stripMap u) closedStrip)
    (hU : ∀ a, u a ∈ modelSwap other '' (localModelTube : Set TrineProduct)) :
    ∃ v : C(Square,ambientDomain),
      (∀ a, circleMap other (v a)=u a) ∧ (∀ a, v a ∈ pairDomain) ∧
        ContMDiffOn IP IS ∞ (stripMap v) closedStrip := by
  let w : C(Square,TrineProduct) :=
    ⟨fun a ↦ modelSwap other (u a),(modelSwap other).continuous.comp u.continuous⟩
  have hw (a : Square) : w a ∈ localModelTube := by
    obtain ⟨p,hp,he⟩ := hU a
    change modelSwap other (u a) ∈ localModelTube
    rw [← he,modelSwap_twice]
    exact hp
  have hfull (a : Square) : w a ∈ fullTarget := by
    obtain ⟨z,_hz,he⟩ := localModelTube_pair_preimage (hw a)
    exact ⟨z,he⟩
  let f : C(Square,fullTarget) :=
    ⟨fun a ↦ ⟨w a,hfull a⟩,w.continuous.subtype_mk hfull⟩
  let : ContractibleSpace ChordInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,by norm_num⟩
  let : LocallyPathConnectedSpace ChordInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨v,hv,hpair⟩ := exists_pair_ambientMap_lift f (chordStart,chordStart)
    (fun a ↦ (hw a).1.2)
  refine ⟨v,?_,hpair,?_⟩
  · intro a
    have he := congrArg (modelSwap other) (hv a)
    change modelSwap other (ambientMap (v a))=modelSwap other (modelSwap other (u a)) at he
    simpa only [modelSwap_ambientMap,modelSwap_twice] using he
  · apply ambientMap_lift_smooth w v
      ((modelSwap other).contMDiff.comp_contMDiffOn hu)
    exact hv

/-- Both circle charts impose the same exact lower boundary plane. -/
theorem circleMap_trine_iff (other : Bool) (z : ambientDomain) (hz : z ∈ pairDomain) :
    circleMap other z ∈ globalTrine ↔
      z.val.1.2=0 ∧ z.val.2.1.2=0 ∧ z.val.2.2.2=0 := by
  change trineMomentCoordinates (circleMap other z)=0 ↔ _
  rw [trineMomentCoordinates_eq_zero_iff]
  cases other
  · exact ambientMap_trine_iff z hz
  · exact otherAmbientMap_trine_iff z hz

/-- Both circle charts impose the same exact upper boundary plane. -/
theorem circleMap_equators_iff (other : Bool) (z : ambientDomain) :
    circleMap other z ∈ globalEquators ↔
      z.val.1.2=0 ∧ z.val.2.1.1=0 ∧ z.val.2.2.1=0 := by
  cases other
  · exact ambientMap_equators_iff z
  · change (((ambientMap z).1 : Vec3) 2=0 ∧
        ((ambientMap z).2.2 : Vec3) 2=0 ∧ ((ambientMap z).2.1 : Vec3) 2=0) ↔ _
    constructor
    · intro h
      exact (ambientMap_equators_iff z).1 ⟨h.1,h.2.2,h.2.1⟩
    · intro h
      have he := (ambientMap_equators_iff z).2 h
      exact ⟨he.1,he.2.2,he.2.1⟩

/-- Every actual strip confined to the nested neighborhood has genuine
smooth coordinates with the exact two boundary planes. Their compactified
continuity gives uniform end convergence without an exponential-decay input. -/
theorem nativeStrip_exists_pair_lift
    {D : StripData trineProductForm} {x y : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D x y) (hU : MapsTo (stripMap u.map) closedStrip nestedModelNeighborhood) :
    ∃ (other : Bool) (v : C(Square,ambientDomain)),
      (∀ a, circleMap other (v a)=u.map a) ∧
      (∀ a, v a ∈ pairDomain) ∧
      ContMDiffOn IP IS ∞ (stripMap v) closedStrip ∧
      (∀ s : ChordInterval,
        (v (s,chordStart)).val.1.2=0 ∧ (v (s,chordStart)).val.2.1.2=0 ∧
          (v (s,chordStart)).val.2.2.2=0) ∧
      (∀ s : ChordInterval,
        (v (s,chordFinish)).val.1.2=0 ∧ (v (s,chordFinish)).val.2.1.1=0 ∧
          (v (s,chordFinish)).val.2.2.1=0) ∧
      TendstoUniformly (fun s (t : ChordInterval) ↦ v (stripParameter s,t))
        (fun t ↦ v (chordFinish,t)) atTop ∧
      TendstoUniformly (fun s (t : ChordInterval) ↦ v (stripParameter s,t))
        (fun t ↦ v (chordStart,t)) atBot := by
  have hcomp := nativeStrip_compactified_model u hU
  obtain ⟨other,hother⟩ : ∃ other : Bool,
      ∀ a, u.map a ∈ modelSwap other '' (localModelTube : Set TrineProduct) := by
    rcases hcomp with hpos|hneg
    · exact ⟨false,fun a ↦ ⟨u.map a,hpos a,rfl⟩⟩
    · exact ⟨true,hneg⟩
  obtain ⟨v,hv,hpair,hsmooth⟩ := exists_circleModel_lift other u.map u.smooth hother
  refine ⟨other,v,hv,hpair,hsmooth,?_,?_,
    tendstoUniformly_stripMap_atTop v,tendstoUniformly_stripMap_atBot v⟩
  · intro s
    apply (circleMap_trine_iff other _ (hpair _)).1
    rw [hv]
    exact u.atLower s
  · intro s
    apply (circleMap_equators_iff other _).1
    rw [hv]
    exact u.atUpper s

end JainFirst.Pairwise.TrineAmbient
