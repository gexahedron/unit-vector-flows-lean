module

public import JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
# The normalized three-pointed disc and its actual plumbing chart

The normalized domain of a triangle has exactly one point. Its zero-parameter
chart and identity component embedding satisfy the coordinate-chart clause used
by `PlumbingCoordinateRealization`. This is a constructed base chart, not an
existence assertion for the full stable-disc atlas or for coherent perturbations.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2

/-- The three fixed boundary punctures in the native normalization. -/
def normalizedTriangle : Domain 2 where
  angle := ![0, 2 * Real.pi / 3, 4 * Real.pi / 3]
  angle_nonneg := by
    intro i
    fin_cases i <;> simp <;> positivity
  angle_lt := by
    intro i
    fin_cases i <;> simp <;> linarith [Real.pi_pos]
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def] <;> linarith [Real.pi_pos]

/-- The explicit triangle satisfies all three normalization equations. -/
theorem normalizedTriangle_mem : normalizedTriangle ∈ NormalizedDomain 2 := by
  refine ⟨rfl, rfl, ?_⟩
  intro i hi
  have h : i = 1 := Fin.ext hi
  subst i
  rfl

/-- There are no unrecorded conformal parameters in a normalized triangle. -/
theorem eq_normalizedTriangle {d : Domain 2} (hd : d ∈ NormalizedDomain 2) :
    d = normalizedTriangle := by
  have ha : d.angle = normalizedTriangle.angle := by
    funext i
    fin_cases i
    · exact hd.1
    · exact hd.2.2 1 rfl
    · exact hd.2.1
  have hext (d e : Domain 2) (h : d.angle = e.angle) : d = e := by
    cases d
    cases e
    cases h
    rfl
  exact hext d normalizedTriangle ha

@[instance_reducible] private def normalizedTriangleUnique : Unique (NormalizedDomain 2) where
  default := ⟨normalizedTriangle, normalizedTriangle_mem⟩
  uniq d := Subtype.ext (eq_normalizedTriangle d.property)

@[instance_reducible] private def zeroSewingParametersUnique : Unique (SewingParameters 0 0) where
  default := (fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i)
  uniq _ := Subsingleton.elim _ _

/-- The actual zero-dimensional chart, using Mathlib's unique-space homeomorphism. -/
def normalizedTriangleChart :
    OpenPartialHomeomorph (SewingParameters 0 0) (NormalizedDomain 2) := by
  letI := normalizedTriangleUnique
  letI := zeroSewingParametersUnique
  exact (Homeomorph.homeomorphOfUnique _ _).toOpenPartialHomeomorph

/-- The unglued triangle patch retains every boundary label and its whole surface.
Its thin region is supplied separately by the strip-like-end construction. -/
def triangleSewingPatch {O : Type} (X : Fin 3 → O) (thin : Set ℂ) :
    SewingPatch O 0 0 2 2 where
  parentLabels := X
  componentLabels := X
  parentDomain _ := normalizedTriangle
  componentDomain _ := normalizedTriangle
  region := univ ×ˢ normalizedTriangle.surface
  thin := univ ×ˢ thin
  embed _ := id

/-- The base patch has an actual domain chart of the required dimension and source.
This proves the first clause of the plumbing-coordinate specification for this patch. -/
theorem triangleSewingPatch_coordinates {O : Type} (X : Fin 3 → O) (thin : Set ℂ) :
    (0 : ℕ) + 0 = 2 - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 0 0) (NormalizedDomain 2),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧
          (triangleSewingPatch X thin).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (triangleSewingPatch X thin).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  refine ⟨rfl, normalizedTriangleChart, ?_, ?_, ?_⟩
  · ext p
    simp [normalizedTriangleChart, SewingPositive]
  · intro p hp
    exact ⟨fun i ↦ Fin.elim0 i, (eq_normalizedTriangle (normalizedTriangleChart p).property).symm⟩
  · intro p z hz hp
    simp [normalizedTriangleChart]

end JainFirst.NativeInterface.V2
