module

public import JainFirst.Pairwise.NativeCylindricalTraceAtlas
public import JainFirst.Pairwise.NativeCylindricalTraceEnds
public import JainFirst.Pairwise.NativeCylindricalTraceBounds
public import JainFirst.Pairwise.NativeCylindricalTraceLocal

/-! Acceptance of the particular global cylindrical edge trace. -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- The particular lifted trace is one proper embedded Lagrangian three-manifold.
Outside a compact planar window, it has the original torus and antidiagonal
as its two incoming cylinders and the completed surgery fibre as its outgoing
cylinder. Its carrier extends the literal local trace by the preceding local
inclusion theorem. No gluing, properness, or Lagrangian hypothesis remains. -/
theorem cylindricalTrace_acceptance {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    ∃ c : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR),
      letI := c
      IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) ∧
        nativeLiftedCollarNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, (ℝ × ℝ) × ℝ)
          (Subtype.val : cylindricalTrace hR → ℂ × (UnitSphere × UnitSphere)) ∧
        IsProperMap (Subtype.val : cylindricalTrace hR → ℂ × (UnitSphere × UnitSphere)) ∧
        ∃ C : ℝ, 0 < C ∧ ∃ K : Set ℂ, IsCompact K ∧
          (∀ p : ℂ × (UnitSphere × UnitSphere), p ∈ cylindricalTrace hR → p.1 ∉ K →
            p.1.re < -C ∨ C < p.1.re) ∧
          (∀ p : ℂ × (UnitSphere × UnitSphere), p.1.re < -C →
            (p ∈ cylindricalTrace hR ↔
              (p.1.im = 0 ∧ (p.2.1 : Vec3) 2 = 0 ∧ (p.2.2 : Vec3) 2 = 0) ∨
              (p.1.im = 8 * R * horizontalTraceRotation.im ∧ p.2.1 = -p.2.2))) ∧
          (∀ p : ℂ × (UnitSphere × UnitSphere), C < p.1.re →
            (p ∈ cylindricalTrace hR ↔
              p.1.im = -4 * R * horizontalTraceRotation.im ∧
                p.2 ∈ nativeSmoothedSurgerySphere R)) := by
  obtain ⟨c, hc, hL, hP⟩ := cylindricalTrace_isProperLagrangian hR hsmall
  obtain ⟨C, hC, hleft, hright⟩ := cylindricalTrace_cylindrical_ends hR hsmall
  obtain ⟨K, hK, hwindow⟩ := cylindricalTrace_compact_planar_window hR hsmall C
  exact ⟨c, hc, hL, hP, C, hC, K, hK, hwindow, hleft, hright⟩

end JainFirst.Pairwise.GraphTrace
