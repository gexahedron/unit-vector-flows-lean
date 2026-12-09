module

public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.Floer.PolygonFilling
public import JainFirst.Floer.StablePerturbationDescent
public import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.StablePerturbationDescent
import all JainFirst.Floer.Cards.ClassInvariantExtension
import all JainFirst.Floer.Cards.ClassInvariantEnds
import JainFirst.NativeInterface.V2.ComponentLabels

/-!
# Transport of expanded polygon sources

The expansion of a normalized marked disc pulls back with its actual perturbation
and end charts. Its boundary intervals and their normalized end parameters are
unchanged. This transports a supplied expansion; constructing the initial
normalized expansions is a separate obligation.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}

/-- Pull back an expanded source along a marked disc automorphism preserving the
labelled sides. The transported ends have exactly the same normalized parameter. -/
def PolygonExpansion.pullback {D : PolygonData e form} (Q : PolygonExpansion D)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hside : ∀ i, f.toFun '' d.side i = e.side i) :
    PolygonExpansion (D.pullback f hf) := by
  let F := f.surfaceHomeomorph hf
  have hImage (i : Fin (n + 1)) :
      F '' {z : d.surface | z.val ∈ d.side i} =
        {z : e.surface | z.val ∈ e.side i} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (F z).val ∈ e.side i
      dsimp [F, DiscAutomorphism.surfaceHomeomorph]
      rw [← hside i]
      exact ⟨z.val, hz, rfl⟩
    · intro hy
      obtain ⟨z, hz, hzy⟩ := (show y.val ∈ f.toFun '' d.side i from (hside i).symm ▸ hy)
      refine ⟨⟨z, d.side_subset_surface i hz⟩, hz, ?_⟩
      apply Subtype.ext
      dsimp [F, DiscAutomorphism.surfaceHomeomorph]
      exact hzy
  refine
    { beginAngle := Q.beginAngle
      endAngle := Q.endAngle
      angleRange := Q.angleRange
      ordered := Q.ordered
      embed := Q.embed.comp ⟨F, F.continuous⟩
      isEmbedding := Q.isEmbedding.comp F.isEmbedding
      range_embed := ?_
      side_embed := ?_
      endLimit := ?_ }
  · change range (Q.embed ∘ F) = _
    rw [range_comp, F.surjective.range_eq, image_univ]
    exact Q.range_embed
  · intro i
    change (fun z : d.surface ↦ (Q.embed (F z) : ℂ)) '' _ = _
    change ((fun z : e.surface ↦ (Q.embed z : ℂ)) ∘ F) '' _ = _
    rw [image_comp, hImage]
    exact Q.side_embed i
  · intro i
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hQ := Metric.tendstoUniformlyOn_iff.mp (Q.endLimit i) ε hε
    have hhalf (out : Bool) : ∀ᶠ s in endFilter out,
        ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ endHalfStrip out := by
      cases out with
      | false => exact (eventually_ge_atTop 0).mono fun s hs t ht ↦ ⟨hs, ht⟩
      | true => exact (eventually_le_atBot 0).mono fun s hs t ht ↦ ⟨hs, ht⟩
    filter_upwards [hQ, hhalf (decide (i = 0))]
      with s hs hstrip t ht
    have hp : (s, (t : ℝ)) ∈ endHalfStrip (decide (i = 0)) := hstrip t t.property
    have hD := (D.endChart i).mapsTo_surface hp
    have hP := ((D.pullback f hf).endChart i).mapsTo_surface hp
    have heq : F ⟨((D.pullback f hf).endChart i).toFun (s, t), hP⟩ =
        ⟨(D.endChart i).toFun (s, t), hD⟩ := by
      apply Subtype.ext
      dsimp [F, DiscAutomorphism.surfaceHomeomorph]
      rw [PolygonData.pullback_endChart_apply, f.inverse.2 hD.1]
    have htQ := hs t ht
    simp only [dite_eq_left hD] at htQ
    simpa only [dite_eq_left hP, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, heq] using htQ

@[simp] theorem PolygonExpansion.pullback_beginAngle {D : PolygonData e form}
    (Q : PolygonExpansion D) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hside : ∀ i, f.toFun '' d.side i = e.side i) :
    (Q.pullback f hf hside).beginAngle = Q.beginAngle := by
  unfold PolygonExpansion.pullback
  rfl

@[simp] theorem PolygonExpansion.pullback_endAngle {D : PolygonData e form}
    (Q : PolygonExpansion D) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hside : ∀ i, f.toFun '' d.side i = e.side i) :
    (Q.pullback f hf hside).endAngle = Q.endAngle := by
  unfold PolygonExpansion.pullback
  rfl

@[simp] theorem PolygonExpansion.pullback_embed {D : PolygonData e form}
    (Q : PolygonExpansion D) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hside : ∀ i, f.toFun '' d.side i = e.side i) (z : d.surface) :
    (Q.pullback f hf hside).embed z = Q.embed (f.surfaceHomeomorph hf z) := by
  unfold PolygonExpansion.pullback
  rfl

end JainFirst.Floer

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ}

/-- A family of actual normalized expansions descends to every stable marked disc
with the same pulled-back perturbation and end charts. -/
def descendStablePolygonExpansion (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form)
    (Q : ∀ a : NormalizedDomain n, PolygonExpansion (P a)) (d : Domain n) :
    PolygonExpansion (descendStablePolygonData hn P d) :=
  (Q (stableNormalizedDomain hn d)).pullback (stableNormalizer hn d)
    (stableNormalizer_puncture hn d) (stableNormalizer_image_side hn d)

end JainFirst.NativeInterface.V2
