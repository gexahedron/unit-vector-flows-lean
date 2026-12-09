module

public import JainFirst.Unconditional.Polygon.Orbit.StableIsolation
public import JainFirst.DiscBoundaryExpansionBoundary
public import JainFirst.Floer.Cards.BookkeepingClassInvariant
import all JainFirst.Floer.GeometricCounts

/-!
# Centre continuity of the represented configurations of a transported chart

Package 1(b) of agent "gate2-orbit": exactly what the isolation argument
(`Orbit.degree_law_of_isolated_normalizedChart`) consumes, namely continuity AT THE CHART CENTRE
of the configurations presenting the chart zeros, in the topology of `D.Configurations`
(angles, and uniform convergence of the filled maps on the expanded closed disc).

The filled map of a configuration is determined by its solution on the original surface
(density of the expanded surface). Its distance to the centre configuration splits into
* the fixed-domain tube displacement `dist (T.map ξ w) (T.map 0 w)` on the reference surface
  (hypothesis `hTube`, a property of the value tube alone), and
* the comparison of the explicit expanded discs of the moved domain and of the reference
  domain along the inverse source transport (hypothesis `hE`, a property of the normalized
  native source and of the explicit expansion alone), through uniform continuity of the
  centre filled map.

Main results:
* `dist_filledMap_le_of_transported`: the distance estimate for one configuration.
* `continuousAt_cfg_of_transported`: continuity, at any zero `b₀`, of any configuration
  presentation of the zeros of a transported chart.
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped BigOperators ENNReal ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Orbit

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.DiscBoundaryExpansion

/-- **Expanded-disc comparison along the source transports** (the domain half of continuity at
a chart zero with domain parameter `p₀`): as the domain parameter `p` tends to `p₀`, the explicit
expansion of the domain at `p` and that of the domain at `p₀`, composed with the transport
`discTransport p₀ ∘ discTransportInverse p`, are uniformly close on the surface at `p`. -/
@[expose] def ExpansionTransportCloseAt {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)
    (p₀ : Fin (n - 2) → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ p in 𝓝 p₀,
    ∀ w ∈ ((harmonicNormalizedSource hn d₀).domain p).surface,
      ‖expandPoint ((harmonicNormalizedSource hn d₀).domain p₀)
          ((harmonicNormalizedSource hn d₀).discTransport p₀
            ((harmonicNormalizedSource hn d₀).discTransportInverse p w)) -
        expandPoint ((harmonicNormalizedSource hn d₀).domain p) w‖ < η

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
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

/-- The inverse source transport at the centre is the identity on the reference surface. -/
theorem harmonicNormalizedSource_inverse_center_eqOn :
    EqOn ((Src).discTransportInverse Center) id d₀.val.surface := by
  intro w hw
  have hl := (harmonicNormalizedSource_transport_realized hn d₀
    (harmonicNormalizedSource_center_mem hn d₀)).2.1 hw
  rw [harmonicNormalizedSource_center_id hn d₀ hw] at hl
  exact hl

include hn in
/-- **The distance estimate for one transported configuration**, relative to the configuration
at the domain parameter `p₀`. -/
theorem dist_filledMap_le_of_transported
    (hembed : ∀ (d : PolygonDomain n) (w : d.surface),
      ((D.expand n X d).embed w : ℂ) = expandPoint d w)
    {p₀ : B} (hp₀ : p₀ ∈ (Src).transportParameters) (ξ₀ : W)
    (v₀ : D.Configurations X x z) (hv₀ : v₀.val.1 = (Src).domain p₀)
    (hv₀map : EqOn v₀.val.2.solution.toFun (T.map ξ₀ ∘ (Src).discTransportInverse p₀)
      ((Src).domain p₀).surface)
    (v : D.Configurations X x z) {p : B} (hp : p ∈ (Src).transportParameters) (ξ : W)
    (hv : v.val.1 = (Src).domain p)
    (hvmap : EqOn v.val.2.solution.toFun (T.map ξ ∘ (Src).discTransportInverse p)
      ((Src).domain p).surface)
    {a a' η : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hT : ∀ w ∈ d₀.val.surface, dist (T.map ξ w) (T.map ξ₀ w) ≤ a)
    (hE : ∀ w ∈ ((Src).domain p).surface,
      ‖expandPoint ((Src).domain p₀) ((Src).discTransport p₀ ((Src).discTransportInverse p w)) -
        expandPoint ((Src).domain p) w‖ < η)
    (hunif : ∀ y y' : closedDisc, dist y y' < η → dist (v₀.val.2.map y) (v₀.val.2.map y') ≤ a') :
    dist v.val.2.map v₀.val.2.map ≤ a + a' := by
  have hσ : MapsTo ((Src).discTransportInverse p) ((Src).domain p).surface d₀.val.surface := by
    obtain ⟨hbij, hleft, -, -, -, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
    exact hleft.mapsTo hbij.surjOn
  obtain ⟨hbij₀, hleft₀, -, -, -, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp₀
  rcases v₀ with ⟨⟨d', F₀⟩, hpos₀⟩
  rcases v with ⟨⟨e, Fv⟩, hpos⟩
  dsimp only at hv₀ hv₀map hv hvmap hunif ⊢
  subst hv₀ hv
  apply (ContinuousMap.dist_le (add_nonneg ha ha')).2
  have hs : IsClosed {y : closedDisc | dist (Fv.map y) (F₀.map y) ≤ a + a'} :=
    isClosed_le (Fv.map.continuous.dist F₀.map.continuous) continuous_const
  refine fun y ↦ closure_minimal ?_ hs ((D.expand n X ((Src).domain p)).dense_range_embed y)
  rintro _ ⟨w, rfl⟩
  have hw₀ : (Src).discTransportInverse p w.val ∈ d₀.val.surface := hσ w.property
  set y : ((Src).domain p₀).surface :=
    ⟨(Src).discTransport p₀ ((Src).discTransportInverse p w), hbij₀.mapsTo hw₀⟩ with hy
  have h1 : Fv.map ((D.expand n X ((Src).domain p)).embed w) =
      T.map ξ ((Src).discTransportInverse p w) := by
    rw [Fv.map_eq w]
    exact hvmap w.property
  have h2 : F₀.map ((D.expand n X ((Src).domain p₀)).embed y) =
      T.map ξ₀ ((Src).discTransportInverse p w) := by
    rw [F₀.map_eq y]
    have h := hv₀map y.property
    rw [h]
    change T.map ξ₀ ((Src).discTransportInverse p₀ ((Src).discTransport p₀
      ((Src).discTransportInverse p w))) = _
    rw [hleft₀ hw₀]
  have h3 : dist ((D.expand n X ((Src).domain p₀)).embed y)
      ((D.expand n X ((Src).domain p)).embed w) < η := by
    rw [Subtype.dist_eq, dist_eq_norm, hembed, hembed]
    exact hE w w.property
  have h4 := hunif _ _ h3
  rw [h2] at h4
  calc dist (Fv.map ((D.expand n X ((Src).domain p)).embed w))
        (F₀.map ((D.expand n X ((Src).domain p)).embed w))
      ≤ dist (Fv.map ((D.expand n X ((Src).domain p)).embed w))
          (T.map ξ₀ ((Src).discTransportInverse p w)) +
          dist (T.map ξ₀ ((Src).discTransportInverse p w))
            (F₀.map ((D.expand n X ((Src).domain p)).embed w)) := dist_triangle _ _ _
    _ ≤ a + a' := by
        rw [h1]
        exact add_le_add (hT _ hw₀) h4

/-- **Continuity of the represented configurations of a transported chart at a zero `b₀`.** -/
theorem continuousAt_cfg_of_transported
    (hembed : ∀ (d : PolygonDomain n) (w : d.surface),
      ((D.expand n X d).embed w : ℂ) = expandPoint d w)
    {Y : Type} [Zero Y] (N : W × B → Y) (region : Set (W × B))
    (hReg : region ⊆ T.region (Src).transportParameters)
    {b₀ : W × B} (hb₀ : b₀ ∈ region) (hz₀ : N b₀ = 0)
    (cfg : {b : W × B // b ∈ region ∧ N b = 0} → D.Configurations X x z)
    (hdom : ∀ b, (cfg b).val.1 = (Src).domain b.val.2)
    (hmap : ∀ b, EqOn (cfg b).val.2.solution.toFun
      (T.map b.val.1 ∘ (Src).discTransportInverse b.val.2) ((Src).domain b.val.2).surface)
    (hTube : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ ξ : W, ‖T.read ξ - T.read b₀.1‖ < ρ →
      ∀ w ∈ d₀.val.surface, dist (T.map ξ w) (T.map b₀.1 w) < ε)
    (hE : ExpansionTransportCloseAt hn d₀ b₀.2) :
    ContinuousAt cfg ⟨b₀, hb₀, hz₀⟩ := by
  set c₀ : {b : W × B // b ∈ region ∧ N b = 0} := ⟨b₀, hb₀, hz₀⟩ with hc₀def
  let g : D.Configurations X x z → (Fin (n + 1) → ℝ) × C(closedDisc, M) :=
    fun u ↦ (u.val.1.angle, u.val.2.map)
  have hg : IsInducing g := ⟨rfl⟩
  rw [hg.continuousAt_iff]
  refine ContinuousAt.prodMk ?_ ?_
  · -- the angles
    have he : (fun b ↦ (cfg b).val.1.angle) =
        fun b : {b : W × B // b ∈ region ∧ N b = 0} ↦ ((Src).domain b.val.2).angle :=
      funext fun b ↦ by rw [hdom b]
    change ContinuousAt (fun b ↦ (cfg b).val.1.angle) c₀
    rw [he]
    exact ((harmonicNormalizedSource_angle_contDiff hn d₀).continuous.comp
      (continuous_snd.comp continuous_subtype_val)).continuousAt
  · -- the filled maps
    change ContinuousAt (fun b ↦ (cfg b).val.2.map) c₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set v₀ := cfg c₀ with hv₀def
    obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous v₀.val.2.map.continuous) (ε / 3)
      (by positivity)
    obtain ⟨ρ, hρ, hρT⟩ := hTube (ε / 3) (by positivity)
    have hpar : Tendsto (fun b : {b : W × B // b ∈ region ∧ N b = 0} ↦ b.val.2) (𝓝 c₀)
        (𝓝 b₀.2) :=
      (continuous_snd.comp continuous_subtype_val).continuousAt
    have hread : Tendsto (fun b : {b : W × B // b ∈ region ∧ N b = 0} ↦ T.read b.val.1) (𝓝 c₀)
        (𝓝 (T.read b₀.1)) :=
      (T.read.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousAt
    have hp₀ : b₀.2 ∈ (Src).transportParameters := (hReg hb₀).2
    filter_upwards [hpar.eventually (hE η hη),
      hread.eventually (Metric.ball_mem_nhds (T.read b₀.1) hρ)] with b hbE hbρ
    have hbρ' : ‖T.read b.val.1 - T.read b₀.1‖ < ρ := by
      rw [← dist_eq_norm]
      exact hbρ
    have hp : b.val.2 ∈ (Src).transportParameters := (hReg b.property.1).2
    have hle := dist_filledMap_le_of_transported D hn d₀ T hembed hp₀ b₀.1 v₀ (hdom c₀)
      (hmap c₀) (cfg b) hp b.val.1 (hdom b) (hmap b) (a := ε / 3) (a' := ε / 3)
      (by positivity) (by positivity) (fun w hw ↦ (hρT _ hbρ' w hw).le) hbE
      (fun y y' h ↦ (hηu h).le)
    linarith

end JainFirst.Unconditional.Polygon.Orbit
