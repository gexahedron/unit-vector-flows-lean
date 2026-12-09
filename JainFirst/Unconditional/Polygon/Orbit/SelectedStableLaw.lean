module

public import JainFirst.Unconditional.Polygon.Orbit.CentreContinuity
public import JainFirst.Unconditional.Polygon.Orbit.SelectedTube
public import JainFirst.Unconditional.Polygon.Close.NativeRepresent
public import JainFirst.Unconditional.Polygon.Lift.QuotientChart
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Unconditional.Polygon.Chart.OrbitLaw
public import JainFirst.NativeInterface.V2.HarmonicPolygonSobolev
public import JainFirst.Floer.V4.Cards.Generators
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.Cards.ClassInvariant3
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.Cards.BookkeepingPerturbation
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Disc
import all JainFirst.Unconditional.Polygon.Chart.OrbitLaw

/-!
# The stable orbit law of the selected geometry, from centre regularity

Package 1 of agent "gate2-orbit" (endpoint row M2), assembled for the literal selected geometry
`selectedGeometry G φ a`:

* `selectedGeometry_expand_embed`: the expansions of the selected geometry at stable arities are
  the explicit expansions (`expandPoint`).
* `NormalizedRepresentatives D`: every ISOLATED orbit of stable arity has a representative
  configuration on a normalized domain (package 1(a); OPEN for the selected geometry).
* `SelectedCentreRegularAt`, `SelectedCentreRegular a`: at every native polygon on a normalized
  stable domain, a transported native chart (the data of
  `V4.exists_graphPolygonSeed_localModel` at the parameter `a`, with the reference value tube)
  whose fixed-domain derivative at the centre is Fredholm with the index parity
  `Σ deg x - deg z` and whose full derivative there is surjective (the centre input of
  agent "gate2-fredholm": C2 Fredholm, C3 parity, G2-E surjectivity).
* `stableOrbitLaw_of_selectedCentreRegular`: `NormalizedRepresentatives`,
  `SelectedCentreRegular a` and the expanded-disc comparison `ExpansionTransportClose` (package
  1(b), domain half; OPEN) give `Chart.StableOrbitLaw (selectedGeometry G φ a)`.

No quotient-map openness and no inverse local coverage is used: the zero of the chart at the
normalized representative is isolated because the class of its configuration is isolated, the
represented configurations are continuous at the centre (`Orbit.continuousAt_cfg_of_transported`,
fixed-domain half proved in `Orbit/SelectedTube.lean`), the domain parameter is a slice and the
tube is injective (`Lift.isolated_chartZero_of_isolated_orbit`).
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2

universe uu in
/-- `Eq.mpr` is heterogeneously the identity. -/
theorem eq_mpr_heq' {α β : Sort uu} (h : α = β) (b : β) : HEq (h.mpr b) b := by
  subst h
  rfl

/-- The expansion embedding does not depend on the polygon datum up to equality. -/
theorem polygonExpansion_embed_eq_of_heq {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
    {D₁ D₂ : PolygonData d form} (e : D₁ = D₂) {P₁ : PolygonExpansion D₁}
    {P₂ : PolygonExpansion D₂} (h : HEq P₁ P₂) : P₁.embed = P₂.embed := by
  subst e
  rw [eq_of_heq h]

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-- **The expansions of the selected geometry at stable arities** are the explicit expansions. -/
theorem selectedGeometry_expand_embed (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (d : PolygonDomain n) (w : d.surface) :
    (((selectedGeometry G φ a).expand n X d).embed w : ℂ) =
      JainFirst.DiscBoundaryExpansion.expandPoint d w := by
  unfold selectedGeometry blockSeedParameterGeometry blockSeedFamilyFloerGeometry
  dsimp only
  split
  · refine (congrArg (fun f : C(d.surface, closedDisc) ↦ (f w : ℂ))
      (polygonExpansion_embed_eq_of_heq (D₂ := blockSeedFamilyPolygonData
        (fun r ↦ selectedSeed E r a) _ ((selectedBlockGeometry G φ).polygonData n X d)) ?_
        (eq_mpr_heq' _ _))).trans ?_
    · simp only [*, ↓reduceIte]
    · exact explicitPolygonExpansion_embed ((selectedBlockGeometry G φ).polygonData n X d) w
  · exact absurd hn ‹_›

/-- **Normalized representatives of isolated stable orbits** (package 1(a)). -/
@[expose] def NormalizedRepresentatives {E' H M O : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [MetricSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
    (D : FloerGeometry (form := form) L) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 3) → O)
    (x : ∀ i : Fin (n + 2), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 2)))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) →
      ∃ (d₀ : NormalizedDomain (n + 2)) (v : D.Configurations X x z),
        v.val.1 = d₀.val ∧ moduliPoint D X x z v = q

section Centre

variable (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n)
  (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
  (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
  (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "planes" A:max =>
  GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) A u.onSide
local notation "Wₕ" A:max => PolygonW1p (Sₕ) d₀.val (planes A) 4
local notation "B" => (Fin (n - 2) → ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- **The centre input at one normalized native polygon** `u` (agent "gate2-fredholm"): a
transported native chart with the reference value tube (the data of
`V4.exists_graphPolygonSeed_localModel` at the parameter `a`), whose fixed-domain derivative at
the centre is Fredholm with the index parity `Σ deg x - deg z`, and whose full derivative at the
centre is surjective. -/
@[expose] def SelectedCentreRegularAt : Prop :=
  ∃ (A : GraphPolygonReferenceField d₀.val u.toFun)
    (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) d₀.val
      (Sₕ) (planes A) 4)
    (N : (Wₕ A) × B → PolygonLp (V := Fibre) (Sₕ) 4) (region : Set ((Wₕ A) × B)),
    T.tube = A.tube G φ (FloerGeometry.sideLabels X) ∧ IsOpen region ∧
    ((0 : Wₕ A), Center) ∈ region ∧ N (0, Center) = 0 ∧
    region ⊆ T.region (Src).transportParameters ∧ ContDiffOn ℝ ∞ N region ∧
    (∀ b ∈ region, N b = 0 →
      ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X ((Src).domain b.2))
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
        ((selectedGeometry G φ a).endPaths X x z),
        w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
    ((fderiv ℝ N (0, Center)).comp (ContinuousLinearMap.inl ℝ (Wₕ A) B)).IsFredholm ∧
    ((((fderiv ℝ N (0, Center)).comp (ContinuousLinearMap.inl ℝ (Wₕ A) B)).index : ZMod 2) =
      (∑ i, (selectedGeometry G φ a).degree (X i.castSucc) (X i.succ) (x i)) -
        (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z) ∧
    Surjective (fderiv ℝ N (0, Center))

end Centre

/-- **The centre input at every normalized native polygon of stable arity.** -/
@[expose] def SelectedCentreRegular (a : Λ) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d₀ : NormalizedDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)),
    SelectedCentreRegularAt G φ a hn X d₀ x z u

section Zero

variable (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d : PolygonDomain n)
  (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
  (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
  (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z))
  (d₀ : NormalizedDomain n) (u₀ : ℂ → Dart E → UnitSphere)
  (hSide : ∀ i, MapsTo u₀ (d₀.val.side i) (V2.decoratedLabels G (FloerGeometry.sideLabels X i)))
  (A : GraphPolygonReferenceField d₀.val u₀)

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "planes" => GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) A hSide
local notation "Wₕ" => PolygonW1p (Sₕ) d₀.val (planes) 4
local notation "B" => (Fin (n - 2) → ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- **A regular zero representing `u`** in the transported native chart centred at the normalized
domain `d₀` with reference map `u₀` and reference field `A` (the data of
`V4.exists_graphPolygonSeed_localModel` at a centre `(a_j, u_j)`, evaluated at the parameter
`a`): the reference value tube, an open region, a zero `b₀` whose transported domain is `d` and
whose transported map is `u` on the surface, native-polygon zeros, and at `b₀`: Fredholm
fixed-domain derivative with the parity `Σ deg x - deg z` and surjective full derivative. -/
@[expose] def SelectedChartZeroAt : Prop :=
  ∃ (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) d₀.val
      (Sₕ) (planes) 4)
    (N : (Wₕ) × B → PolygonLp (V := Fibre) (Sₕ) 4) (region : Set ((Wₕ) × B)) (b₀ : (Wₕ) × B),
    T.tube = A.tube G φ (FloerGeometry.sideLabels X) ∧ IsOpen region ∧ b₀ ∈ region ∧
    N b₀ = 0 ∧ region ⊆ T.region (Src).transportParameters ∧ ContDiffOn ℝ ∞ N region ∧
    (∀ b ∈ region, N b = 0 →
      ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X ((Src).domain b.2))
        ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
        ((selectedGeometry G φ a).endPaths X x z),
        w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) ∧
    (Src).domain b₀.2 = d ∧
    EqOn (T.map b₀.1 ∘ (Src).discTransportInverse b₀.2) u.toFun d.surface ∧
    ((fderiv ℝ N b₀).comp (ContinuousLinearMap.inl ℝ (Wₕ) B)).IsFredholm ∧
    ((((fderiv ℝ N b₀).comp (ContinuousLinearMap.inl ℝ (Wₕ) B)).index : ZMod 2) =
      (∑ i, (selectedGeometry G φ a).degree (X i.castSucc) (X i.succ) (x i)) -
        (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z) ∧
    Surjective (fderiv ℝ N b₀)

end Zero

/-- **The zero input at one native polygon `u` on `d`**: some normalized centre `d₀`, reference
map `u₀` and reference field `A` with a regular zero representing `u`. -/
@[expose] def SelectedZeroRegularAt (a : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (d : PolygonDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)) : Prop :=
  ∃ (d₀ : NormalizedDomain n) (u₀ : ℂ → Dart E → UnitSphere)
    (hSide : ∀ i, MapsTo u₀ (d₀.val.side i) (V2.decoratedLabels G (FloerGeometry.sideLabels X i)))
    (A : GraphPolygonReferenceField d₀.val u₀),
    SelectedChartZeroAt G φ a hn X d x z u d₀ u₀ hSide A

/-- **The zero input at every native polygon on a normalized stable domain** (what the generic
parameter of agent "gate2-fredholm" supplies through its countable chart cover). -/
@[expose] def SelectedZeroRegular (a : Λ) : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → Label) (d : NormalizedDomain n)
    (x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ))
    (z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n)))
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d.val)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)),
    SelectedZeroRegularAt G φ a hn X d.val x z u

/-- The centre input is a special case of the zero input (the zero is the centre). -/
theorem selectedZeroRegular_of_centreRegular (a : Λ) (h : SelectedCentreRegular G φ a) :
    SelectedZeroRegular G φ a := by
  intro n hn X d₀ x z u
  obtain ⟨A, T, N, region, hTube, hOpen, hb₀, hz₀, hReg, hN, hzero, hFixed, hPar, hSurj⟩ :=
    h n hn X d₀ x z u
  refine ⟨d₀, u.toFun, u.onSide, A, T, N, region, _, hTube, hOpen, hb₀, hz₀, hReg, hN, hzero,
    harmonicNormalizedSource_center hn d₀, fun w hw ↦ ?_, hFixed, hPar, hSurj⟩
  change T.map 0 ((harmonicNormalizedSource hn d₀).discTransportInverse
    (harmonicNormalizedSourceCenter hn d₀) w) = u.toFun w
  rw [harmonicNormalizedSource_inverse_center_eqOn hn d₀ hw]
  change T.tube (w, T.valueAt 0 w) = u.toFun w
  rw [T.valueAt_eq hw, map_zero, hTube]
  exact A.tube_zero G φ (FloerGeometry.sideLabels X) hw

/-- **The stable orbit law of the selected geometry** from normalized representatives, the zero
input and the expanded-disc comparison at every transport parameter. Intermediate: the three
hypotheses are open (packages 1(a), gate2-fredholm, 1(b) domain half). -/
theorem stableOrbitLaw_of_selectedZeroRegular (a : Λ)
    (hR : NormalizedRepresentatives (selectedGeometry G φ a))
    (hC : SelectedZeroRegular G φ a)
    (hE : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters →
        ExpansionTransportCloseAt hn d₀ p₀) :
    Chart.StableOrbitLaw (selectedGeometry G φ a) := by
  unfold Chart.StableOrbitLaw
  intro n X x z q hq
  have hm : 2 ≤ n + 2 := by omega
  obtain ⟨d, v, hv, hvq⟩ := hR n X x z q hq
  rcases v with ⟨⟨d', Fv⟩, hpos⟩
  dsimp only at hv
  subst hv
  obtain ⟨d₀, u₀, hSide, A, T, N, region, b₀, hTube, hOpen, hb₀, hz₀, hReg, hN, hzero, hdom₀,
    hmap₀, hFixed, hPar, hSurj⟩ := hC (n + 2) hm X d x z Fv.solution
  obtain ⟨cfg, hcfg⟩ := Close.exists_zeroRepresent (selectedGeometry G φ a) X x z (by omega)
    (isClosed_decoratedLabels G) N region
    (fun b ↦ (harmonicNormalizedSource hm d₀).domain b.2)
    (fun b ↦ T.map b.1 ∘ (harmonicNormalizedSource hm d₀).discTransportInverse b.2) hzero
  have hdom : ∀ b, (cfg b).val.1 = (harmonicNormalizedSource hm d₀).domain b.val.2 :=
    fun b ↦ (hcfg b).1
  have hmap : ∀ b, EqOn (cfg b).val.2.solution.toFun
      (T.map b.val.1 ∘ (harmonicNormalizedSource hm d₀).discTransportInverse b.val.2)
      ((harmonicNormalizedSource hm d₀).domain b.val.2).surface :=
    fun b w _ ↦ congrFun (hcfg b).2 w
  have hcont := continuousAt_cfg_of_transported (selectedGeometry G φ a) hm d₀ T
    (selectedGeometry_expand_embed G φ a hm X) N region hReg hb₀ hz₀ cfg hdom hmap
    (fun ε hε ↦ polygonValueTube_map_close_at G φ A (FloerGeometry.sideLabels X) T hTube b₀.1 hε)
    (hE (n + 2) hm d₀ b₀.2 (hReg hb₀).2)
  set c₀ : {b // b ∈ region ∧ N b = 0} := ⟨b₀, hb₀, hz₀⟩ with hc₀def
  -- the configuration at `b₀` lies in the orbit `q`
  have hrel : (polygonReparametrization ((selectedGeometry G φ a).polygonData (n + 2) X)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X)
      ((selectedGeometry G φ a).endPaths X x z)).r
      ((selectedGeometry G φ a).forgetExpansion X x z (cfg c₀))
      ((selectedGeometry G φ a).forgetExpansion X x z ⟨⟨d.val, Fv⟩, hpos⟩) := by
    have hd : (cfg c₀).val.1 = d.val := (hdom c₀).trans hdom₀
    refine ⟨DiscAutomorphism.refl, fun i ↦ ?_, fun w hw ↦ ?_⟩
    · change (cfg c₀).val.1.puncture i = d.val.puncture i
      rw [hd]
    · change w ∈ (cfg c₀).val.1.surface at hw
      have hw' : w ∈ ((harmonicNormalizedSource hm d₀).domain c₀.val.2).surface := by
        rw [← hdom c₀]
        exact hw
      rw [hd] at hw
      change (cfg c₀).val.2.solution.toFun w = Fv.solution.toFun w
      rw [hmap c₀ hw']
      exact hmap₀ hw
  have hcq : moduliPoint (selectedGeometry G φ a) X x z (cfg c₀) = q := by
    rw [← hvq, Lift.moduliPoint_eq_iff]
    exact ⟨hrel, (selectedGeometry G φ a).classInvariant (n + 2) X x z _ _ hrel⟩
  exact degree_law_of_isolated_transportedZero (selectedGeometry G φ a) hm d₀ T
    (harmonicPolygonSobolevData_valid d₀.val hm (selectedWeight G φ)) N region hOpen hReg
    (hN.of_le (by exact_mod_cast le_top)) hb₀ hz₀ cfg hdom hmap hcont q hq hcq hFixed hPar hSurj

/-- The centre version: from the centre input. -/
theorem stableOrbitLaw_of_selectedCentreRegular (a : Λ)
    (hR : NormalizedRepresentatives (selectedGeometry G φ a))
    (hC : SelectedCentreRegular G φ a)
    (hE : ∀ (n : ℕ) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (p₀ : Fin (n - 2) → ℝ),
      p₀ ∈ (harmonicNormalizedSource hn d₀).transportParameters →
        ExpansionTransportCloseAt hn d₀ p₀) :
    Chart.StableOrbitLaw (selectedGeometry G φ a) :=
  stableOrbitLaw_of_selectedZeroRegular G φ a hR (selectedZeroRegular_of_centreRegular G φ a hC) hE

end JainFirst.Unconditional.Polygon.Orbit
