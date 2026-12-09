module

public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Unconditional.Extraction.StripGauge
public import JainFirst.Unconditional.DiscWindowData.Interfaces
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Gauge clauses of minimal-disc building convergence: statements

Blueprint action `ordinary-low-dimensional-compactification--disc-gauge-clauses`.

* `GaugeClauses D J X x z u b r`: the conjunction of the domain, node-collapse, landing,
  breaking-collapse, external-end and side clauses of `NativeInterface.V2.ParametrizedConverges`
  (`JainFirst/NativeInterface/V2/Boundary.lean`), copied literally, for a fixed gauge family `r`.
* `parametrizedConverges_iff_gaugeClauses`: `ParametrizedConverges` is exactly the existence of a
  gauge family satisfying the map clause, `GaugeClauses`, the smooth clause, the equation clause, and
  the energy and class clauses (pure regrouping of the conjunction).
* `discBuildingGauges u d′ c σ t₀ ε`: the gauge family of a two-component minimal-disc building, the
  level gauge `levelGauge (u m).val.1 d′ (c m)` at the root (vertex `0`) and the boundary window
  `boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)` at the disc vertex (vertex `1`),
  in the spelling of the sibling actions.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscGaugeClauses

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.DiscWindowData

set_option autoImplicit false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

variable {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- **The gauge clauses** of `ParametrizedConverges` for the gauge family `r`: the domain clause,
the node-collapse clause, the landing clause, the breaking-collapse clause, the external-end clause
and the side clause, each copied literally from `NativeInterface.V2.ParametrizedConverges`. These are
all its clauses except the map, smooth, equation, energy and class clauses. -/
def GaugeClauses (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J)
    (r : Fin (b.val.edges + 1) → ℕ → Floer.SphereAutomorphism) : Prop :=
  (∀ v (K : Set (OnePoint ℂ)), IsCompact K → K ⊆ buildingLocus D J b v →
      ∀ᶠ m in atTop, MapsTo (r v m) K
        ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface)) ∧
    (∀ e p q, b.val.link e = .node p q →
      ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
        (∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
        MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
      (∀ K' : Set (OnePoint ℂ), IsCompact K' → K' ⊆ {p}ᶜ →
        ∀ U' ∈ 𝓝 q, ∀ᶠ m in atTop,
          MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K' U')) ∧
    (∀ v K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      ∀ᶠ m in atTop, ∀ w ∈ K,
        (r v m) (w : OnePoint ℂ) ∈
          (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface) ∧
    (∀ e i j, b.val.link e = .breaking i j →
      ∃ p q, (b.val.component (b.val.parent e)).endPoint D J i = some p ∧
        (b.val.component e.succ).endPoint D J j = some q ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
          ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
            MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {p}ᶜ →
          ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop,
            MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K U)) ∧
    (∃ external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ,
      Function.Injective external ∧
      (∀ i, ((b.val.component (external i).1).ends D J)[(external i).2]? =
        some (D.endPaths X x z i)) ∧
      (∀ v i chord, ((b.val.component v).ends D J)[i]? = some chord →
        (∀ e k l, b.val.link e = .breaking k l →
          ¬ (b.val.parent e = v ∧ k = i) ∧ ¬ (e.succ = v ∧ l = i)) →
        ∃ j, external j = (v, i)) ∧
      (∀ i q, (b.val.component (external i).1).endPoint D J (external i).2 = some q →
        Tendsto (fun m ↦ (r (external i).1 m).symm
          ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q)) ∧
      external 0 = (0, 0)) ∧
    (∀ v a K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      (∀ w ∈ K, (w : OnePoint ℂ) ∈ (b.val.component v).side D J a) →
      ∀ᶠ m in atTop, ∀ w ∈ K, ∃ j,
        Floer.FloerGeometry.sideLabels X j = a ∧
        (((r v m) (w : OnePoint ℂ)).elim 0 id) ∈ (u m).val.1.side j)

/-- **Regrouping.** `ParametrizedConverges` is exactly the existence of one gauge family `r` with
the map clause, the gauge clauses `GaugeClauses`, the smooth clause, the equation clause, and the
energy and class clauses, the five non-gauge clauses written literally as in
`NativeInterface.V2.ParametrizedConverges`. -/
theorem parametrizedConverges_iff_gaugeClauses (u : ℕ → D.Configurations X x z)
    (b : ParametrizedBuilding D J) :
    ParametrizedConverges D J X x z u b ↔
      ∃ r : Fin (b.val.edges + 1) → ℕ → Floer.SphereAutomorphism,
        (∀ v, AllChartMapConverges (I := I)
          (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
          ((b.val.component v).map D J) (r v) (buildingLocus D J b v)) ∧
        GaugeClauses D J X x z u b r ∧
        (∀ v, ∀ K : Set ℂ, IsCompact K →
          K ⊆ smoothBuildingLocus D J b v →
          (∀ e, ∀ p q, b.val.link e = .node p q →
            (b.val.parent e = v → p ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
            (e.succ = v → q ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)) →
          ∀ y : M, (∀ w ∈ K, (b.val.component v).map D J (w : OnePoint ℂ) ∈
            (extChartAt I y).source) → ∀ k : ℕ,
            TendstoUniformlyOn
              (fun m ↦ iteratedFDerivWithin ℝ k
                (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
                  (((r v m) (w : OnePoint ℂ)).elim 0 id)))
                  (smoothBuildingLocus D J b v))
              (iteratedFDerivWithin ℝ k
                (fun w : ℂ ↦ extChartAt I y ((b.val.component v).map D J (w : OnePoint ℂ)))
                  (smoothBuildingLocus D J b v))
              atTop K) ∧
        (∀ v, EquationConverges
          (fun m ↦ NativeInterface.oneForm (D.polygonData n X (u m).val.1))
          (fun m w ↦ ((D.polygonData n X (u m).val.1).complexStructure w).toEndomorphism)
          ((b.val.component v).oneForm D J)
          (fun w ↦ (b.val.component v).structure D J (w : OnePoint ℂ)) (r v)
          (smoothBuildingLocus D J b v)) ∧
        Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop (𝓝 (b.energy D J)) ∧
        (∀ᶠ m in atTop, D.configurationClass X x z (u m) = b.class D J) := by
  constructor
  · rintro ⟨r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
    exact ⟨r, h₁, ⟨h₂, h₄, h₅, h₆, h₇, h₈⟩, h₃, h₉, h₁₀, h₁₁⟩
  · rintro ⟨r, h₁, ⟨h₂, h₄, h₅, h₆, h₇, h₈⟩, h₃, h₉, h₁₀, h₁₁⟩
    exact ⟨r, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

variable {D}

/-- **The gauges of a minimal-disc building**: vertex `0` (the unary main root, domain `d′`) gets the
level gauge `levelGauge (u m).val.1 d′ (c m)`, vertex `1` (the disc) the boundary window
`boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)`. -/
def discBuildingGauges {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (u : ℕ → D.Configurations X x z)
    (d' : PolygonDomain 1) (c σ : ℕ → ℝ) (t₀ : ℝ) (ε : ℕ → ℝ) :
    Fin 2 → ℕ → SphereAutomorphism :=
  ![fun m ↦ levelGauge (u m).val.1 d' (c m),
    fun m ↦ boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m)]

/-- The root gauge of `discBuildingGauges`. -/
theorem discBuildingGauges_zero {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (u : ℕ → D.Configurations X x z)
    (d' : PolygonDomain 1) (c σ : ℕ → ℝ) (t₀ : ℝ) (ε : ℕ → ℝ) :
    discBuildingGauges u d' c σ t₀ ε 0 = fun m ↦ levelGauge (u m).val.1 d' (c m) := rfl

/-- The disc gauge of `discBuildingGauges`. -/
theorem discBuildingGauges_one {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))} (u : ℕ → D.Configurations X x z)
    (d' : PolygonDomain 1) (c σ : ℕ → ℝ) (t₀ : ℝ) (ε : ℕ → ℝ) :
    discBuildingGauges u d' c σ t₀ ε 1 =
      fun m ↦ boundaryWindowGauge (u m).val.1 (σ m) ((2 * t₀ - 1 : ℝ) : ℂ) (ε m) := rfl

end JainFirst.Unconditional.DiscGaugeClauses
