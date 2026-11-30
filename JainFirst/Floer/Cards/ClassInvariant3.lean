module

public import JainFirst.Floer.Cards.ClassInvariant3Extension
public import JainFirst.Floer.Cards.ClassInvariant3Sides
public import JainFirst.Floer.Cards.ClassInvariant2
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-!
# Class invariance for the project's Floer geometry

The actual compressed end germs give continuous compactified extensions of every marked
reparametrization. The extensions are homeomorphisms, preserve each labelled closed side,
and map the added end intervals affinely with the same normalized parameter. These facts
discharge the geometric premise of the integrated labelled chain comparison.
-/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}
  {D : PolygonData d form} {D' : PolygonData e form}

/-- The actual compressed germ is continuous and injective on a compact closed upper
half-ball. Its holomorphic interior preserves the strict upper half-plane. -/
theorem StripLikeEnd.exists_compressed_rectifiedTransition_closedBall
    {i : Fin (n + 1)} (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∃ r > 0,
      compressedStripTransition (a.rectifiedTransition b f) 0 = 0 ∧
      ContinuousOn (compressedStripTransition (a.rectifiedTransition b f))
        (closedBall 0 r ∩ {z : ℂ | 0 ≤ z.im}) ∧
      DifferentiableOn ℂ (compressedStripTransition (a.rectifiedTransition b f))
        (ball 0 r ∩ {z : ℂ | 0 < z.im}) ∧
      (∀ z ∈ closedBall (0 : ℂ) r, z.im = 0 →
        (compressedStripTransition (a.rectifiedTransition b f) z).im = 0) ∧
      MapsTo (compressedStripTransition (a.rectifiedTransition b f))
        (ball 0 r ∩ {z : ℂ | 0 < z.im}) {z : ℂ | 0 < z.im} ∧
      InjOn (compressedStripTransition (a.rectifiedTransition b f))
        (closedBall 0 r ∩ {z : ℂ | 0 ≤ z.im}) ∧
      (∀ s t, t ∈ Icc (0 : ℝ) 1 →
        compressedStripTransition (a.rectifiedTransition b f) (stripExp s t) =
          -Complex.exp (-(Real.pi : ℂ) * a.rectifiedTransition b f (stripPoint s t))) := by
  obtain ⟨r, hr, hc, hd, he, hu, hinj, hexp⟩ :=
    a.exists_compressed_rectifiedTransition b f hf
  have hclosed : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r :=
    closedBall_subset_ball (half_lt_self hr)
  have hball : ball (0 : ℂ) (r / 2) ⊆ ball 0 r :=
    ball_subset_ball (half_le_self hr.le)
  exact ⟨r / 2, half_pos hr, compressedStripTransition_zero _,
    hc.mono (inter_subset_inter_left _ hclosed),
    hd.mono (inter_subset_inter_left _ hball), fun z hz ↦ he z (hclosed hz),
    (fun z hz ↦ hu ⟨hball hz.1, hz.2⟩),
    hinj.mono (inter_subset_inter_left _ hclosed), hexp⟩

/-- An actual marked reparametrization has a compactified homeomorphism agreeing on the
punctured source, preserving every labelled side, and affine on every end interval. -/
theorem PolygonExpansion.exists_labelled_affine_homeomorph (P : PolygonExpansion D)
    (Q : PolygonExpansion D') (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    ∃ φ : closedDisc ≃ₜ closedDisc,
      (∀ z : d.surface, φ (P.embed z) = Q.embed (f.surfaceHomeomorph hf z)) ∧
      (∀ i t, φ (boundaryInclusion (P.sideArc i t)) ∈ Q.sideSet i) ∧
      (∀ i t, φ (boundaryInclusion (boundaryArc (P.beginAngle i) (P.endAngle i) t)) =
        boundaryInclusion (boundaryArc (Q.beginAngle i) (Q.endAngle i) t)) := by
  obtain ⟨φ, hφ, he⟩ := P.exists_affine_homeomorph Q f hf
  exact ⟨φ, hφ, P.mapsTo_sideSet_of_affine_homeomorph Q φ he, he⟩

/-- The polygon class is invariant under every marked conformal reparametrization for
the project's actual `FloerGeometry`, without an extension or compressed-germ premise. -/
theorem FloerGeometry.classInvariant {L : O → Set M}
    (G : FloerGeometry (form := form) L) : G.ClassInvariant := by
  apply G.classInvariant_of_affine_extensions
  intro n X d e f hf
  obtain ⟨φ, hφ, hs, he⟩ := (G.expand n X d).exists_labelled_affine_homeomorph
    (G.expand n X e) f hf
  exact ⟨⟨φ, φ.continuous⟩, hφ, hs, he⟩

end JainFirst.Floer
