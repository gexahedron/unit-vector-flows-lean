module

public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
public import JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.V4.Regularity

/-!
# The normalized native source consists of cut domains

The native polygon chart of the selected geometry
(`JainFirst.Floer.V4.exists_graphPolygonSeed_localModel`) is built on the normalized moving
source `harmonicNormalizedSource hn d₀`, centred at a normalized domain `d₀`. Every
`NormalizedDomain` has output angle `0`, so every domain of this source is an output-angle-zero
("cut") domain.

Consequently an operator chart whose domain map takes values in normalized domains (in
particular `domain b := (harmonicNormalizedSource hn d₀).domain b.2`, the chart data first
proposed for package G2-C1c) can never satisfy the centre clause `A.domain 0 = u.val.1` of
`V4.OperatorChart.Realizes` at an interior configuration (`0 < u.val.1.angle 0`):
`not_realizes_of_domain_normalized`. A chart at an interior representative must be
transported from the normalized representative by a disc automorphism.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Chart

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

/-- A normalized domain has its output puncture at angle `0`. -/
theorem angle_zero_of_mem_normalizedDomain {n : ℕ} {d : PolygonDomain n}
    (hd : d ∈ NormalizedDomain n) : d.angle 0 = 0 :=
  hd.1

/-- An interior domain (positive output angle) is not normalized. -/
theorem not_mem_normalizedDomain_of_interior {n : ℕ} {d : PolygonDomain n}
    (hd : 0 < d.angle 0) : d ∉ NormalizedDomain n := fun h ↦
  (angle_zero_of_mem_normalizedDomain h ▸ hd).false

/-- Every domain of the normalized native source is a cut domain. -/
theorem harmonicNormalizedSource_domain_mem {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)
    (p : Fin (n - 2) → ℝ) : (harmonicNormalizedSource hn d₀).domain p ∈ NormalizedDomain n := by
  rw [harmonicNormalizedSource_domain]
  exact (harmonicNormalizedDomainChart hn p).2

/-- Every domain of the normalized native source has output angle `0`. -/
theorem harmonicNormalizedSource_domain_angle_zero {n : ℕ} (hn : 2 ≤ n)
    (d₀ : NormalizedDomain n) (p : Fin (n - 2) → ℝ) :
    ((harmonicNormalizedSource hn d₀).domain p).angle 0 = 0 :=
  angle_zero_of_mem_normalizedDomain (harmonicNormalizedSource_domain_mem hn d₀ p)

/-- No domain of the normalized native source is an interior domain. -/
theorem harmonicNormalizedSource_domain_ne_of_interior {n : ℕ} (hn : 2 ≤ n)
    (d₀ : NormalizedDomain n) (p : Fin (n - 2) → ℝ) {d : PolygonDomain n}
    (hd : 0 < d.angle 0) : (harmonicNormalizedSource hn d₀).domain p ≠ d := by
  rintro rfl
  exact not_mem_normalizedDomain_of_interior hd (harmonicNormalizedSource_domain_mem hn d₀ p)

section Chart

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- **No normalized chart at an interior configuration.** An operator chart whose centre
domain is normalized (for instance any chart with `domain b` in the normalized native source)
does not realize an interior configuration. -/
theorem not_realizes_of_domain_normalized {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : V4.OperatorChart D X B F)
    (u : D.Configurations X x z) (hu : 0 < u.val.1.angle 0)
    (hA : A.domain 0 ∈ NormalizedDomain n) : ¬ V4.OperatorChart.Realizes D A u := by
  intro h
  unfold V4.OperatorChart.Realizes at h
  obtain ⟨-, -, -, -, -, -, hdom, -⟩ := h
  exact not_mem_normalizedDomain_of_interior hu (hdom ▸ hA)

/-- The chart data first proposed for G2-C1c, `domain b := (harmonicNormalizedSource hn d₀).domain
(π b)` for any parameter projection `π`, never realizes an interior configuration. -/
theorem not_realizes_of_harmonicNormalizedSource {B F : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F] (hn : 2 ≤ n)
    (d₀ : NormalizedDomain n) (π : B → Fin (n - 2) → ℝ) (A : V4.OperatorChart D X B F)
    (hA : ∀ b, A.domain b = (harmonicNormalizedSource hn d₀).domain (π b))
    (u : D.Configurations X x z) (hu : 0 < u.val.1.angle 0) :
    ¬ V4.OperatorChart.Realizes D A u :=
  not_realizes_of_domain_normalized D A u hu
    ((hA 0).symm ▸ harmonicNormalizedSource_domain_mem hn d₀ (π 0))

end Chart

end JainFirst.Unconditional.Polygon.Chart
