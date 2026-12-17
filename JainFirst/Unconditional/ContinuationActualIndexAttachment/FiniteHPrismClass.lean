module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.FiniteHPrism
public import TauCeti.Topology.UnitInterval.Contractible

/-! The two actual finite-neck strips share entire input and output chords.
Their necks and interior clocks remain independent, including zero neck.
Their common source prism therefore cancels the two full end corrections
on subtraction. This compares the original unflattened and tapered
relative classes, before packaging them into the boundary kernel. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer _root_.JainFirst.Pairwise GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option Elab.async false

local notation "CI" => ChordInterval
local notation "Square" => ChordInterval × ChordInterval
local notation "Cube" => ChordInterval × (ChordInterval × ChordInterval)

private def originalCollarPrismClassRows (b : Bool) : Set Cube :=
  {z | z.2 = if b then (chordFinish,chordStart) else (chordStart,chordFinish)}

private def originalCollarPrismClassRowHomeomorph (b : Bool) :
    originalCollarPrismClassRows b ≃ₜ CI where
  toFun := fun z ↦ z.val.1
  invFun := fun s ↦ ⟨(s, if b then (chordFinish,chordStart) else (chordStart,chordFinish)), rfl⟩
  left_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.symm)
  right_inv := fun _ ↦ rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

private instance (b : Bool) : ContractibleSpace (originalCollarPrismClassRows b) :=
  (originalCollarPrismClassRowHomeomorph b).contractibleSpace

private theorem signedSquareClass_prismReadback {Y : Type} [TopologicalSpace Y]
    (J : Bool → Set Y) {f g : C(Square,Y)} (h : f = g)
    (hf₀ : ∀ s, f (s,chordStart) ∈ J false) (hf₁ : ∀ s, f (s,chordFinish) ∈ J true)
    (hg₀ : ∀ s, g (s,chordStart) ∈ J false) (hg₁ : ∀ s, g (s,chordFinish) ∈ J true) :
    signedSquareClass J false true f hf₀ hf₁ = signedSquareClass J false true g hg₀ hg₁ := by
  subst g
  rfl

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D D' : ContinuationData form}
  {lower upper lower' upper' : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U
local notation "hc" T:max => continuous_compactClock forward T
local notation "prismPush" T:max u:max => originalCollarPrismPush W (hc T) u

private theorem finiteH_originalCollarPrism_mapsToRows (T : ℝ)
    (u : ContinuationStrip D lower upper input output)
    (hLower : ∀ s, lower s = cobordismFixedBoundaryLower (profile W forward T s) L)
    (hUpper : ∀ s, upper s = U) :
    ∀ b, MapsTo (prismPush T (u.map)) (originalCollarPrismClassRows b) (Labels b) := by
  intro b z hz
  rcases z with ⟨s,w⟩
  change w = (if b then (chordFinish,chordStart) else (chordStart,chordFinish)) at hz
  subst w
  cases b
  · exact finiteH_originalCollarPrism_lower W forward T u L hLower s
  · exact finiteH_originalCollarPrism_upper W forward T u U hUpper s

/-- The selected original pair has the same signed square difference before
and after applying the tapered inverse gauge. This is a relative comparison
of the two literal squares, not invariance of either one separately. -/
theorem finiteH_originalCollarPair_signedDifference_eq_tapered (T₀ T₁ : ℝ)
    (u : ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D' lower' upper' input output)
    (hL₀ : ∀ s, lower s = cobordismFixedBoundaryLower (profile W forward T₀ s) L)
    (hU₀ : ∀ s, upper s = U)
    (hL₁ : ∀ s, lower' s = cobordismFixedBoundaryLower (profile W forward T₁ s) L)
    (hU₁ : ∀ s, upper' s = U) :
    let A₀ := actualCollaredSquare W (hc T₀) u L hL₀
    let A₁ := actualCollaredSquare W (hc T₁) v L hL₁
    let V₀ := finiteHTaperedCenter W forward T₀ u.map
    let V₁ := finiteHTaperedCenter W forward T₁ v.map
    ∃ (hA₀L : ∀ s, A₀ (s,chordStart) ∈ Labels false)
      (hA₀U : ∀ s, A₀ (s,chordFinish) ∈ Labels true)
      (hA₁L : ∀ s, A₁ (s,chordStart) ∈ Labels false)
      (hA₁U : ∀ s, A₁ (s,chordFinish) ∈ Labels true)
      (hV₀L : ∀ s, V₀ (s,chordStart) ∈ Labels false)
      (hV₀U : ∀ s, V₀ (s,chordFinish) ∈ Labels true)
      (hV₁L : ∀ s, V₁ (s,chordStart) ∈ Labels false)
      (hV₁U : ∀ s, V₁ (s,chordFinish) ∈ Labels true),
      signedSquareClass Labels false true A₀ hA₀L hA₀U -
          signedSquareClass Labels false true A₁ hA₁L hA₁U =
        signedSquareClass Labels false true V₀ hV₀L hV₀U -
          signedSquareClass Labels false true V₁ hV₁L hV₁U := by
  intro A₀ A₁ V₀ V₁
  let F := prismPush T₀ (u.map)
  let G := prismPush T₁ (v.map)
  let H := originalCollarPrism
  have hLo (τ s : CI) : H (τ,(s,0)) ∈ originalCollarPrismClassRows false := by
    change (originalCollarPrism (τ,(s,chordStart))).2 = (chordStart,chordFinish)
    exact congrArg Prod.snd (originalCollarPrism_lower τ s)
  have hHi (τ s : CI) : H (τ,(s,1)) ∈ originalCollarPrismClassRows true := by
    change (originalCollarPrism (τ,(s,chordFinish))).2 = (chordFinish,chordStart)
    exact congrArg Prod.snd (originalCollarPrism_upper τ s)
  have hLoFixed (τ s : CI) : H (τ,(s,0)) = H (0,(s,0)) :=
    (originalCollarPrism_lower τ s).trans (originalCollarPrism_lower 0 s).symm
  have hHiFixed (τ s : CI) : H (τ,(s,1)) = H (0,(s,1)) :=
    (originalCollarPrism_upper τ s).trans (originalCollarPrism_upper 0 s).symm
  have hF : ∀ b, MapsTo F (originalCollarPrismClassRows b) (Labels b) :=
    finiteH_originalCollarPrism_mapsToRows W forward L U T₀ u hL₀ hU₀
  have hG : ∀ b, MapsTo G (originalCollarPrismClassRows b) (Labels b) :=
    finiteH_originalCollarPrism_mapsToRows W forward L U T₁ v hL₁ hU₁
  have hEnds := originalCollarPrismPush_pair_end_eq W (hc T₀) (hc T₁) u v
    (by rw [compactClock_chordStart,compactClock_chordStart])
    (by rw [compactClock_chordFinish,compactClock_chordFinish])
  have hDifference := signedSquareClass_collarPrism_pair_sub originalCollarPrismClassRows H
    hLo hHi hLoFixed hHiFixed Labels F G hF hG hEnds.1 hEnds.2
  have a₀ : F.comp (collarPrismSlice H chordFinish) = A₀ :=
    originalCollarPrismPush_finish_actual W (hc T₀) u L hL₀
  have a₁ : G.comp (collarPrismSlice H chordFinish) = A₁ :=
    originalCollarPrismPush_finish_actual W (hc T₁) v L hL₁
  have v₀ : F.comp (collarPrismSlice H chordStart) = V₀ :=
    finiteH_originalCollarPrism_start W forward T₀ u.map
  have v₁ : G.comp (collarPrismSlice H chordStart) = V₁ :=
    finiteH_originalCollarPrism_start W forward T₁ v.map
  have a₀l (s : CI) : A₀ (s,chordStart) ∈ Labels false := by
    rw [← a₀]
    exact hF false (hLo chordFinish s)
  have a₀u (s : CI) : A₀ (s,chordFinish) ∈ Labels true := by
    rw [← a₀]
    exact hF true (hHi chordFinish s)
  have a₁l (s : CI) : A₁ (s,chordStart) ∈ Labels false := by
    rw [← a₁]
    exact hG false (hLo chordFinish s)
  have a₁u (s : CI) : A₁ (s,chordFinish) ∈ Labels true := by
    rw [← a₁]
    exact hG true (hHi chordFinish s)
  have v₀l (s : CI) : V₀ (s,chordStart) ∈ Labels false := by
    rw [← v₀]
    exact hF false (hLo chordStart s)
  have v₀u (s : CI) : V₀ (s,chordFinish) ∈ Labels true := by
    rw [← v₀]
    exact hF true (hHi chordStart s)
  have v₁l (s : CI) : V₁ (s,chordStart) ∈ Labels false := by
    rw [← v₁]
    exact hG false (hLo chordStart s)
  have v₁u (s : CI) : V₁ (s,chordFinish) ∈ Labels true := by
    rw [← v₁]
    exact hG true (hHi chordStart s)
  have hA₀ := signedSquareClass_prismReadback Labels a₀
    (fun s ↦ hF false (hLo chordFinish s)) (fun s ↦ hF true (hHi chordFinish s)) a₀l a₀u
  have hA₁ := signedSquareClass_prismReadback Labels a₁
    (fun s ↦ hG false (hLo chordFinish s)) (fun s ↦ hG true (hHi chordFinish s)) a₁l a₁u
  have hV₀ := signedSquareClass_prismReadback Labels v₀
    (fun s ↦ hF false (hLo chordStart s)) (fun s ↦ hF true (hHi chordStart s)) v₀l v₀u
  have hV₁ := signedSquareClass_prismReadback Labels v₁
    (fun s ↦ hG false (hLo chordStart s)) (fun s ↦ hG true (hHi chordStart s)) v₁l v₁u
  refine ⟨a₀l, a₀u, a₁l, a₁u, v₀l, v₀u, v₁l, v₁u, ?_⟩
  have hActual := congrArg₂ (· - ·) hA₀ hA₁
  have hTapered := congrArg₂ (· - ·) hV₀ hV₁
  exact hActual.symm.trans (hDifference.trans hTapered)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_originalCollarPair_signedDifference_eq_tapered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_originalCollarPair_signedDifference_eq_tapered

end JainFirst.Unconditional.ContinuationActualIndexAttachment
