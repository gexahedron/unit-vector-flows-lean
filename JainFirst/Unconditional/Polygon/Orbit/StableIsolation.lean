module

public import JainFirst.Unconditional.Polygon.Lift.ZeroInjective
public import JainFirst.Unconditional.Polygon.Chart.OrbitParity
public import JainFirst.Unconditional.Polygon.Chart.CentreLocalization
public import JainFirst.PolygonFredholmExcision
public import JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.GeometricCounts

/-!
# Isolated orbit ⇒ isolated chart zero ⇒ degree law, at a normalized representative

Package 1 of agent "gate2-orbit" (endpoint row M2). The argument uses NO quotient-map openness
and NO inverse local coverage:

* the chart is a transported chart at a normalized stable domain `d₀`: domain parameter
  `p ∈ Fin (n - 2) → ℝ` through the literal normalized native source
  `harmonicNormalizedSource hn d₀`, map `T.map ξ ∘ discTransportInverse p` for the value tube `T`;
* the zeros of the section near the centre `(0, Center)` are presented by configurations
  `cfg` with exactly that domain and map; if `cfg` is continuous at the centre and the orbit
  of the centre configuration is an isolated point of `D.Moduli`, then the centre is an isolated
  zero (`Lift.isolated_chartZero_of_isolated_orbit`: slice property of the normalized source and
  injectivity of the value tube);
* at an isolated zero with surjective Fredholm derivative the index is `0`
  (`Chart.index_eq_zero_of_isolated_zero`), so the fixed-domain index is `2 - n`;
* the fixed-domain index parity `Σ deg x - deg z` then gives the degree law of
  `RespectsParity`.

Main results:
* `eventually_eq_of_isolated_subtype`: isolation in the zero subtype gives isolation among
  the zeros of the ambient section (open region).
* `degree_eq_of_fixedIndex`: the index arithmetic.
* `degree_law_of_isolated_transportedZero`: the combination, at any zero `b₀` of the chart
  (the centre, or the representing zero of a chart centred elsewhere).
-/

public noncomputable section

open Filter Function Set Topology TauCeti
open scoped BigOperators ENNReal ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

/-- Isolation of a point of the zero subtype inside an open region gives isolation among the
zeros of the ambient section. -/
theorem eventually_eq_of_isolated_subtype {B Y : Type*} [TopologicalSpace B] [Zero Y]
    {N : B → Y} {region : Set B} (hOpen : IsOpen region)
    {b₀ : {b : B // b ∈ region ∧ N b = 0}}
    (h : ∀ᶠ b in 𝓝 b₀, b = b₀) : ∀ᶠ c in 𝓝 b₀.val, N c = 0 → c = b₀.val := by
  have h1 : ∀ᶠ b : {b : B // b ∈ region ∧ N b = 0} in 𝓝 b₀, (b : B) = b₀ :=
    h.mono fun b hb ↦ congrArg Subtype.val hb
  have h2 : ∀ᶠ c : B in 𝓝[{b : B | b ∈ region ∧ N b = 0}] (b₀ : B), c = (b₀ : B) :=
    (eventually_nhds_subtype_iff {b : B | b ∈ region ∧ N b = 0} b₀
      (fun c ↦ c = (b₀ : B))).mp h1
  have h3 := eventually_nhdsWithin_iff.mp h2
  filter_upwards [h3, hOpen.mem_nhds b₀.property.1] with c hc hcU hc0 using hc ⟨hcU, hc0⟩

/-- **Index arithmetic.** If the full derivative (fixed-domain part plus `n - 2` domain
directions) has index `0`, the fixed-domain index parity `Σ deg x - deg z` gives the degree law
of `RespectsParity`. -/
theorem degree_eq_of_fixedIndex {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (input : ι → ZMod 2)
    (output : ZMod 2) (k : ℤ) (hk : k + ((n - 2 : ℕ) : ℤ) = 0)
    (hpar : (k : ZMod 2) = (∑ i, input i) - output) :
    output = (∑ i, input i) + (2 - (n : ZMod 2)) := by
  have hk' : (k : ZMod 2) = -((n : ZMod 2) - 2) := by
    have h := congrArg (fun m : ℤ ↦ (m : ZMod 2)) hk
    push_cast [Nat.cast_sub hn] at h
    linear_combination h
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [hk'] at hpar
  linear_combination hpar + ((n : ZMod 2) - 2) * h2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  {n : ℕ} (hn : 2 ≤ n) {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}
  (d₀ : NormalizedDomain n) {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {pe : ℝ≥0∞} [Fact (1 ≤ pe)] (T : PolygonValueTube (I := I) (M := M) d₀.val S F pe)

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "W" => PolygonW1p S d₀.val F pe
local notation "B" => (Fin (n - 2) → ℝ)

/-- **Isolated orbit ⇒ degree law, at a zero of a transported chart.**

Data: a transported chart at the normalized stable domain `d₀` (value tube `T`, section `N` of
class `C¹` on an open region inside the tube region over the transport parameters of the
normalized native source), a zero `b₀` of `N` in the region (for instance the centre
`(0, Center)`), and configurations `cfg` presenting the zeros in the region with the transported
domain and map.

Hypotheses: `cfg` is continuous at `b₀`; the orbit `q` of the configuration at `b₀` is an
isolated point of `D.Moduli`; at `b₀` the fixed-domain derivative is Fredholm with the index
parity `Σ deg x - deg z` and the full derivative is surjective.

Conclusion: the degree law of `RespectsParity` at `q`. -/
theorem degree_law_of_isolated_transportedZero (hS : S.Valid d₀.val)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [CompleteSpace W]
    (N : W × B → Y) (region : Set (W × B)) (hOpen : IsOpen region)
    (hReg : region ⊆ T.region (Src).transportParameters) (hN : ContDiffOn ℝ 1 N region)
    {b₀ : W × B} (hb₀ : b₀ ∈ region) (hz₀ : N b₀ = 0)
    (cfg : {b : W × B // b ∈ region ∧ N b = 0} → D.Configurations X x z)
    (hdom : ∀ b, (cfg b).val.1 = (Src).domain b.val.2)
    (hmap : ∀ b, EqOn (cfg b).val.2.solution.toFun
      (T.map b.val.1 ∘ (Src).discTransportInverse b.val.2) ((Src).domain b.val.2).surface)
    (hcont : ContinuousAt cfg ⟨b₀, hb₀, hz₀⟩)
    (q : D.Moduli X x z) (hq : IsOpen ({q} : Set (D.Moduli X x z)))
    (hcq : moduliPoint D X x z (cfg ⟨b₀, hb₀, hz₀⟩) = q)
    (hFixed : ((fderiv ℝ N b₀).comp (ContinuousLinearMap.inl ℝ W B)).IsFredholm)
    (hParity : (((fderiv ℝ N b₀).comp (ContinuousLinearMap.inl ℝ W B)).index : ZMod 2) =
      (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) - D.degree (X 0) (X (Fin.last n)) z)
    (hSurj : Surjective (fderiv ℝ N b₀)) :
    D.degree (X 0) (X (Fin.last n)) z =
      (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) + (2 - (n : ZMod 2)) := by
  set c₀ : {b : W × B // b ∈ region ∧ N b = 0} := ⟨b₀, hb₀, hz₀⟩ with hc₀def
  -- the zero `b₀` is isolated
  have hslice : ∀ p ∈ (Src).transportParameters, ∀ p' ∈ (Src).transportParameters,
      ∀ f : DiscAutomorphism, (∀ i, f.toFun (((Src).domain p).puncture i) =
        ((Src).domain p').puncture i) → p = p' ∧ EqOn f.toFun id closedDisc :=
    fun _ _ _ _ f hf ↦ Lift.harmonicNormalizedSource_slice hn d₀ f hf
  have hσ : ∀ p ∈ (Src).transportParameters,
      SurjOn ((Src).discTransportInverse p) ((Src).domain p).surface d₀.val.surface := by
    intro p hp
    obtain ⟨hbij, hleft, -, -, -, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
    exact hleft.surjOn hbij.mapsTo
  have hiso' : IsOpen ({Quotient.mk (D.configurationSetoid X x z) (cfg c₀)} :
      Set (Quotient (D.configurationSetoid X x z))) := by
    have h : moduliPoint D X x z (cfg c₀) = q := hcq
    rw [← h] at hq
    exact hq
  have hisoZ : ∀ᶠ b in 𝓝 c₀, b = c₀ :=
    Lift.isolated_chartZero_of_isolated_orbit D T hS (Src).domain (Src).discTransportInverse
      hslice hσ (Zs := {b | b ∈ region ∧ N b = 0}) (fun b hb ↦ hReg hb.1) cfg hdom hmap hcont
      hiso'
  have hiso : ∀ᶠ c in 𝓝 c₀.val, N c = 0 → c = c₀.val :=
    eventually_eq_of_isolated_subtype hOpen hisoZ
  -- the full derivative is Fredholm of index `fixed + (n - 2)`
  set A := fderiv ℝ N b₀ with hAdef
  have hcop := Chart.coprod_comp_inl_inr A
  obtain ⟨hAF, hAidx⟩ := PolygonFredholm.fredholm_index_with_parameters
    (A.comp (ContinuousLinearMap.inl ℝ W B)) (A.comp (ContinuousLinearMap.inr ℝ W B)) hFixed
  rw [hcop] at hAF hAidx
  -- isolated zero ⇒ index zero
  have h0 := Chart.index_eq_zero_of_isolated_zero (hOpen.mem_nhds hb₀) hN hz₀ hAF hSurj hiso
  rw [hAidx, Module.finrank_fin_fun] at h0
  exact degree_eq_of_fixedIndex hn _ _ _ h0 hParity

end JainFirst.Unconditional.Polygon.Orbit
