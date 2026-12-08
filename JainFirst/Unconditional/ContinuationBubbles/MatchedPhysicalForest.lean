module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapRebase
public import JainFirst.Unconditional.ContinuationBubbles.MaximalPhysicalPacking
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalScaleTree

/-! A matched continuation bubble tree retains the actual chart packing,
frozen label and physical maps, not just their areas. Parent edges carry
their original affine attaching coordinates and equality of the target
values established by the neck argument. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "R2" => (ℝ × ℝ)

/-- The unchanged root value of the filled selected level, together
with the actual local data frozen at that root. -/
structure NativeBubbleRootDatum (form : SmoothTwoForm I M) where
  datum : ContinuationData form
  site : R2
  lower : Set M
  upper : Set M
  filledValue : M

/-- This is an actual labelled, matched forest on a physical packing.
Its raw bubble maps agree on the native affine domains. Equality at
edges is a real equality in M, not equality of frozen-label names. -/
structure MatchedNativeBubbleForest {ρ : Type*}
    {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) (roots : ρ → NativeBubbleRootDatum form) where
  root : Fin N → ρ
  bubble : (i : Fin N) → NativeFrozenBubblePayload (roots (root i)).datum (roots (root i)).site
    (roots (root i)).lower (roots (root i)).upper
  domain_exact : ∀ i, P.domain i = (bubble i).affineDomain
  curve_exact : ∀ i, EqOn (P.map i) (bubble i).affineMap (P.domain i)
  parent : Fin N → Option (Fin N × ℂ)
  parent_site : ∀ {i j z}, parent i = some (j,z) →
    z ∈ P.attachment j ∧ z ∈ P.domain j ∧ root i = root j ∧
    Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) ∧
    NativeScaleBelow P.scale i j
  parent_match : ∀ {i j z}, parent i = some (j,z) →
    (bubble i).attachmentValue = P.map j z
  root_match : ∀ i, parent i = none → (bubble i).attachmentValue = (roots (root i)).filledValue

namespace MatchedNativeBubbleForest

variable {ρ : Type*} {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {roots : ρ → NativeBubbleRootDatum form}
  (F : MatchedNativeBubbleForest P roots)

def IsParent (j i : Fin N) : Prop := ∃ z, F.parent i = some (j,z)

/-- Repeated traversal to the parent is well founded: the strict reverse
scale relation on the finite actual chart family supplies the rank. -/
theorem parent_wellFounded : WellFounded F.IsParent := by
  let R (j i : Fin N) := NativeScaleBelow P.scale i j
  let _ : IsTrans (Fin N) R := ⟨fun _ _ _ h₁ h₂ ↦ nativeScaleBelow_trans P.scale_nonzero h₂ h₁⟩
  let _ : Std.Irrefl R := ⟨nativeScaleBelow_irrefl P.scale_nonzero⟩
  apply Subrelation.wf (r := R) (q := F.IsParent) ?_ (Finite.wellFounded_of_trans_of_irrefl R)
  rintro j i ⟨z,h⟩
  exact (F.parent_site h).2.2.2.2

/-- Every extracted bubble lies in a finite tree ending at a selected
filled-level root. All steps keep its original root identity. -/
theorem reaches_original_root (i : Fin N) :
    ∃ j, F.parent j = none ∧ F.root j = F.root i ∧
      Relation.ReflTransGen (Function.swap F.IsParent) i j := by
  induction i using F.parent_wellFounded.induction with
  | h i ih =>
    cases hp : F.parent i with
    | none => exact ⟨i,hp,rfl,.refl⟩
    | some v =>
      obtain ⟨j,z⟩ := v
      obtain ⟨k,hk,hroot,hpath⟩ := ih j ⟨z,hp⟩
      exact ⟨k,hk,hroot.trans (F.parent_site hp).2.2.1.symm,
        Relation.ReflTransGen.head ⟨z,hp⟩ hpath⟩

/-- The genuine relative disc class or unchanged absolute sphere map
is available for each actual attached node. -/
def classData (i : Fin N) :=
  (F.bubble i).topologicalData

end MatchedNativeBubbleForest
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.parent_wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.parent_wellFounded

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.reaches_original_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.reaches_original_root

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.classData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.classData
