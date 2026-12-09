module

public import JainFirst.Unconditional.Polygon.Lift.Slice
public import JainFirst.NativeInterface.PolygonValueInjective
public import JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.GeometricCounts

/-!
# Chart zeros are injective modulo reparametrization; isolated orbits give isolated zeros

Transported chart data (package G2-C1, interface of agent "gate2-chain"): a reference
surface `d₀` with a completed value tube `T : PolygonValueTube d₀ S F p`, a domain parameter
space `P` with domains `dom : P → PolygonDomain n` and inverse source transports
`σ p : (dom p).surface → d₀.surface`. A chart point `b = (ξ, p)` presents the map
`T.map ξ ∘ σ p` on the domain `dom p`.

* `eq_of_reparametrization`: if `dom` is a slice for reparametrization on the parameter set
  `Q` (`Lift/Slice.lean` proves this for the literal normalized source and for its
  transports by one fixed automorphism) and each `σ p` maps onto the reference surface, then
  two chart points in the tube region over `Q` whose presented configurations are conformal
  reparametrizations of each other are equal.
* `eventually_eq_of_isolated_class`: abstract topology. If a map into a space with a setoid
  is continuous at `z₀`, the class of its value is an isolated point of the quotient, and
  equivalence to the value at `z₀` forces equality, then `z₀` is isolated.
* `isolated_chartZero_of_isolated_orbit`: the combination, stated for the classwise quotient
  `D.Moduli = Quotient (D.configurationSetoid X x z)`. An isolated orbit gives an isolated
  chart zero, provided the map from chart zeros to configurations is continuous at the
  centre (hypothesis `hcont`, the remaining open part of item (i)).
-/

public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ENNReal ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Lift

open JainFirst.Floer JainFirst.NativeInterface

/-- **Isolated class ⇒ isolated point**, abstract form. -/
theorem eventually_eq_of_isolated_class {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (r : Setoid Y) (cfg : Z → Y) {z₀ : Z} (hcont : ContinuousAt cfg z₀)
    (hiso : IsOpen ({Quotient.mk r (cfg z₀)} : Set (Quotient r)))
    (hinj : ∀ᶠ w in 𝓝 z₀, r (cfg w) (cfg z₀) → w = z₀) :
    ∀ᶠ w in 𝓝 z₀, w = z₀ := by
  have hopen : IsOpen (Quotient.mk r ⁻¹' {Quotient.mk r (cfg z₀)}) :=
    hiso.preimage continuous_quotient_mk'
  have hev : ∀ᶠ w in 𝓝 z₀, cfg w ∈ Quotient.mk r ⁻¹' {Quotient.mk r (cfg z₀)} :=
    hcont (hopen.mem_nhds rfl)
  filter_upwards [hev, hinj] with w hw hw'
  exact hw' (Quotient.exact hw)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}
  {d₀ : PolygonDomain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {pe : ℝ≥0∞} [Fact (1 ≤ pe)] (T : PolygonValueTube (I := I) (M := M) d₀ S F pe)
  {P : Type}

omit [IsManifold I ∞ M] in
/-- A chart point of the tube region is determined by its domain parameter and its map on the
reference surface. -/
theorem eq_of_map_eqOn (hS : S.Valid d₀) {U : Set P} {b c : PolygonW1p S d₀ F pe × P}
    (hb : b ∈ T.region U) (hc : c ∈ T.region U) (hParam : b.2 = c.2)
    (hMap : EqOn (T.map b.1) (T.map c.1) d₀.surface) : b = c := by
  refine Prod.ext (T.read_injective hS ?_) hParam
  apply BoundedContinuousFunction.ext
  intro w
  rw [← T.valueAt_eq w.property, ← T.valueAt_eq w.property]
  exact T.tube_injective w.val w.property (T.valueAt_ball hb w.property)
    (T.valueAt_ball hc w.property) (hMap w.property)

/-- **Chart zeros are injective modulo reparametrization.** Transported chart points `b, c`
in the tube region over a slice `Q`, presenting configurations `u, v` that are conformal
reparametrizations of each other, are equal. -/
theorem eq_of_reparametrization (hS : S.Valid d₀) {Q : Set P}
    (dom : P → PolygonDomain n) (σ : P → ℂ → ℂ)
    (hslice : ∀ p ∈ Q, ∀ q ∈ Q, ∀ f : DiscAutomorphism,
      (∀ i, f.toFun ((dom p).puncture i) = (dom q).puncture i) →
        p = q ∧ EqOn f.toFun id closedDisc)
    (hσ : ∀ p ∈ Q, SurjOn (σ p) (dom p).surface d₀.surface)
    {b c : PolygonW1p S d₀ F pe × P} (hb : b ∈ T.region Q) (hc : c ∈ T.region Q)
    (u v : D.Configurations X x z) (hu : u.val.1 = dom b.2) (hv : v.val.1 = dom c.2)
    (huMap : EqOn u.val.2.solution.toFun (T.map b.1 ∘ σ b.2) (dom b.2).surface)
    (hvMap : EqOn v.val.2.solution.toFun (T.map c.1 ∘ σ c.2) (dom c.2).surface)
    (hrel : (polygonReparametrization (D.polygonData n X) (L ∘ FloerGeometry.sideLabels X)
      (D.endPaths X x z)).r (D.forgetExpansion X x z u) (D.forgetExpansion X x z v)) :
    b = c := by
  obtain ⟨f, hf, hEq⟩ := hrel
  change ∀ i, f.toFun (u.val.1.puncture i) = v.val.1.puncture i at hf
  change EqOn u.val.2.solution.toFun (v.val.2.solution.toFun ∘ f.toFun) u.val.1.surface at hEq
  rw [hu, hv] at hf
  obtain ⟨hpq, hid⟩ := hslice b.2 hb.2 c.2 hc.2 f hf
  have hMap : EqOn (T.map b.1) (T.map c.1) d₀.surface := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := hσ b.2 hb.2 hy
    have hwc : w ∈ (dom c.2).surface := hpq ▸ hw
    have hfw : f.toFun w = w := hid hw.1
    calc T.map b.1 (σ b.2 w) = u.val.2.solution.toFun w := (huMap hw).symm
      _ = v.val.2.solution.toFun (f.toFun w) := hEq (by rw [hu]; exact hw)
      _ = v.val.2.solution.toFun w := by rw [hfw]
      _ = T.map c.1 (σ c.2 w) := hvMap hwc
      _ = T.map c.1 (σ b.2 w) := by rw [hpq]
  exact eq_of_map_eqOn T hS hb hc hpq hMap

/-- **Isolated orbit ⇒ isolated chart zero.** Let `Zs` be a set of chart points (the zeros
of the chart near the centre `b₀`) in the tube region over a slice `Q`, presenting the
configurations `cfg b`. If `b ↦ cfg b` is continuous at `b₀` and the class of `cfg b₀` is an
isolated point of the classwise quotient `D.Moduli`, then `b₀` is an isolated point of `Zs`. -/
theorem isolated_chartZero_of_isolated_orbit [TopologicalSpace P] (hS : S.Valid d₀) {Q : Set P}
    (dom : P → PolygonDomain n) (σ : P → ℂ → ℂ)
    (hslice : ∀ p ∈ Q, ∀ q ∈ Q, ∀ f : DiscAutomorphism,
      (∀ i, f.toFun ((dom p).puncture i) = (dom q).puncture i) →
        p = q ∧ EqOn f.toFun id closedDisc)
    (hσ : ∀ p ∈ Q, SurjOn (σ p) (dom p).surface d₀.surface)
    {Zs : Set (PolygonW1p S d₀ F pe × P)} (hZs : Zs ⊆ T.region Q)
    (cfg : Zs → D.Configurations X x z)
    (hdom : ∀ b : Zs, (cfg b).val.1 = dom b.val.2)
    (hmap : ∀ b : Zs, EqOn (cfg b).val.2.solution.toFun (T.map b.val.1 ∘ σ b.val.2)
      (dom b.val.2).surface)
    {b₀ : Zs} (hcont : ContinuousAt cfg b₀)
    (hiso : IsOpen ({Quotient.mk (D.configurationSetoid X x z) (cfg b₀)} :
      Set (Quotient (D.configurationSetoid X x z)))) :
    ∀ᶠ b in 𝓝 b₀, b = b₀ := by
  refine eventually_eq_of_isolated_class (D.configurationSetoid X x z) cfg hcont hiso
    (Eventually.of_forall fun b hb ↦ Subtype.ext ?_)
  exact eq_of_reparametrization D T hS dom σ hslice hσ (hZs b.2) (hZs b₀.2) (cfg b) (cfg b₀)
    (hdom b) (hdom b₀) (hmap b) (hmap b₀) hb.1

end JainFirst.Unconditional.Polygon.Lift
