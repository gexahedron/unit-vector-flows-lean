module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalForestAntichainFootprintSeparation
public import JainFirst.Unconditional.ContinuationLevelClass.ActualForestSlowRadiusDiagonal


/-! A new cut is slowed against its original parent and every incomparable future chart. Existing cut schedules are preserved by subsequent strict refinement. -/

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


namespace MatchedNativeBubbleForest

variable {ρ : Type} {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {roots : ρ → NativeBubbleRootDatum form}
  (F : MatchedNativeBubbleForest P roots)

/-- A common strict choice preserves each actual cut certificate and
makes its physical width negligible both at the original parent and
relative to every distant original chart. This also covers original
moving boundary labels; no property of a modified square is assumed. -/
theorem exists_original_cut_diagonal_with_distant_chart_control
    (hNearest : NativeForestNearestRows F) (node : Fin N)
    (hAnchor : Tendsto (P.scale node) atTop (𝓝 0))
    (radius : ℕ → ℝ) (certificate : ℕ → ℕ → Prop)
    (hCertificate : ∀ k,∀ᶠ n in atTop,certificate k n) :
    ∃ τ : ℕ → ℕ,StrictMono τ ∧ (∀ k,certificate k (τ k)) ∧
      Tendsto (fun k ↦ radius k*|P.scale node (τ k)|) atTop (𝓝 0) ∧
      (∀ parent q,F.parent node = some (parent,q) →
        Tendsto (fun k ↦ radius k*|P.scale node (τ k)|/|P.scale parent (τ k)|)
          atTop (𝓝 0)) ∧
      (∀ other,node ≠ other →
        ¬ Relation.ReflTransGen (Function.swap F.IsParent) node other →
        ¬ Relation.ReflTransGen (Function.swap F.IsParent) other node →
        Tendsto (fun k ↦ radius k*
          max |P.scale node (τ k)| |P.scale other (τ k)|/
            dist (P.center node (τ k)) (P.center other (τ k)))
          atTop (𝓝 0)) := by
  classical
  let Tag := Unit ⊕ (Fin N ⊕ Fin N)
  let weight (tag : Tag) (n : ℕ) : ℝ :=
    match tag with
    | .inl _ => |P.scale node n|
    | .inr (.inl parent) =>
        if ∃ q,F.parent node = some (parent,q)
        then |P.scale node n|/|P.scale parent n| else 0
    | .inr (.inr other) =>
        if node ≠ other ∧
            ¬ Relation.ReflTransGen (Function.swap F.IsParent) node other ∧
            ¬ Relation.ReflTransGen (Function.swap F.IsParent) other node
        then max |P.scale node n| |P.scale other n|/
          dist (P.center node n) (P.center other n) else 0
  have hWeight : ∀ tag,Tendsto (weight tag) atTop (𝓝 0) := by
    intro tag
    rcases tag with unitTag | tag
    · cases unitTag
      simpa only [weight,abs_zero] using hAnchor.abs
    · rcases tag with parent | other
      · by_cases hParent : ∃ q,F.parent node = some (parent,q)
        · obtain ⟨q,hq⟩ := hParent
          have h := (F.parent_site hq).2.2.2.2
          change Tendsto (fun n ↦ P.scale node n/P.scale parent n) atTop (𝓝 0) at h
          simpa only [weight,ite_eq_left (show ∃ q,F.parent node = some (parent,q) from ⟨q,hq⟩),
            abs_div,abs_zero] using h.abs
        · simpa only [weight,ite_eq_right hParent] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
      · by_cases hPair : node ≠ other ∧
            ¬ Relation.ReflTransGen (Function.swap F.IsParent) node other ∧
            ¬ Relation.ReflTransGen (Function.swap F.IsParent) other node
        · have hD := hNearest.path_incomparable_pair_distant hPair.1 hPair.2.1 hPair.2.2
          have h := tendsto_inv_atTop_zero.comp hD
          simpa only [weight,ite_eq_left hPair,Function.comp_def,inv_div] using h
        · simpa only [weight,ite_eq_right hPair] using
            (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  obtain ⟨τ,hτ,hCert,hSmall⟩ :=
    ContinuationLevelClass.exists_strict_refinement_vanishing_weighted_scales
      (fun _ : Tag ↦ radius) weight hWeight certificate hCertificate
  refine ⟨τ,hτ,hCert,?_,?_,?_⟩
  · simpa only [weight] using hSmall (.inl ())
  · intro parent q hParent
    simpa only [weight,ite_eq_left (show ∃ q,F.parent node = some (parent,q) from ⟨q,hParent⟩),
      mul_div_assoc] using hSmall (.inr (.inl parent))
  · intro other hNe hForward hBack
    simpa only [weight,ite_eq_left (show node ≠ other ∧
      ¬ Relation.ReflTransGen (Function.swap F.IsParent) node other ∧
      ¬ Relation.ReflTransGen (Function.swap F.IsParent) other node from
        ⟨hNe,hForward,hBack⟩),mul_div_assoc] using hSmall (.inr (.inr other))

end MatchedNativeBubbleForest
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_original_cut_diagonal_with_distant_chart_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.MatchedNativeBubbleForest.exists_original_cut_diagonal_with_distant_chart_control
