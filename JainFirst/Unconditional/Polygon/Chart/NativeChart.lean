module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.NativeInterface.V2.HarmonicSourceInterior
public import JainFirst.NativeInterface.PolygonValueTubeTransportRealization
public import JainFirst.NativeInterface.PolygonTrace
public import JainFirst.Unconditional.Polygon.Chart.NormalizedCut
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Tube
import all JainFirst.NativeInterface.V2.Sobolev
import all JainFirst.NativeInterface.PolygonValueTubeTransportFrame

/-!
# The native polygon chart of a normalized native section

The native analytic interface (`JainFirst.NativeInterface.V2.PolygonChart`,
`PolygonChart.Realized`, `PolygonRegularityAcceptance`, `NativeInterface/V2/Analysis.lean`) is a
slice chart in transported coordinates: reference domain, normalized domain coordinates
(`n - 2` of them), source transport and inverse, the residual read at the transported point along
the transported first frame vector, representatives of zeros and a quotient chart.

`nativePolygonChart` assembles its coordinate data from a native value tube `T` on a normalized
reference domain `d₀`, the normalized moving source `harmonicNormalizedSource hn d₀`, a section `N`
and an open region (exactly the objects of `JainFirst.Floer.V4.exists_graphPolygonSeed_localModel`).
The zero representatives and the quotient chart are left as arguments (package G2-C1g, coverage).

`nativePolygonChart_realized_core` proves, for every choice of those two arguments, the conjuncts
of `PolygonChart.Realized` that concern the section and the coordinates:
admissible exponent; open region with dense smooth core, `C^∞` section, smooth maps and the
transported residual pinning on the core (packages C1c, C1d, C1e); transport and inverse
transport, sides and smoothness; matching ends; the tubular chart; first variations in map
directions; boundary traces; the normalized domain chart; smooth angles.
The remaining conjuncts are listed in `research/agents/gate2/STATE.md` §6.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Chart

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n))) (d₀ : NormalizedDomain n)
  {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  (T : PolygonValueTube (I := I) (M := M) d₀.val S F 4)

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "W" => PolygonW1p S d₀.val F 4
local notation "B" => (Fin (n - 2) → ℝ)

/-- **Package C1c.** The coordinate data of the native polygon chart of a normalized native
section: the literal completions, the normalized domain chart, the source transport, the
transported off-shell maps and frames. Zero representatives and the quotient chart are
arguments. -/
def nativePolygonChart (N : W × B → PolygonLp (V := E) S 4) (region : Set (W × B))
    (represent : {b // b ∈ region ∧ N b = 0} → D.Configurations X x z)
    (quotientChart : OpenPartialHomeomorph {b // N b = 0} (D.Moduli X x z)) :
    PolygonChart D X x z 4 where
  reference := d₀.val
  normData := S
  planes := F
  sectionMap := N
  region := region
  core := region ∩ T.core (Src).transportParameters
  domain := (Src).domain
  domainChart := harmonicNormalizedDomainChart hn
  transport := (Src).discTransport
  inverseTransport := (Src).discTransportInverse
  map := fun b ↦ T.map b.1 ∘ (Src).discTransportInverse b.2
  frame := fun b w ↦ T.transportedFrame b.1 ((Src).discTransport b.2)
    ((Src).discTransportInverse b.2) w
  represent := represent
  quotientChart := quotientChart

/-- The section and coordinate conjuncts of `PolygonChart.Realized` (its conjuncts 2 and 4–11,
verbatim): admissible exponent, region/core/`C^∞` section/pinning, transport, matching ends,
tubular chart, first variations, normalized domain chart, traces, smooth angles. -/
def CoreRealized (c : PolygonChart D X x z 4) : Prop :=
    AdmissibleExponent 4 ∧
    (IsOpen c.region ∧ c.core ⊆ c.region ∧ c.region ⊆ closure c.core ∧
      ContDiffOn ℝ ∞ c.sectionMap c.region ∧
      ∀ b ∈ c.core,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (c.map b) (c.domain b.2).surface ∧
        (c.sectionMap b : ℂ → E) =ᵐ[c.normData.measure]
          (fun w ↦ c.normData.weight w • c.frame b w
            ((D.polygonData n X (c.domain b.2)).residualAlong (c.map b) (c.transport b.2 w)
              (fderivWithin ℝ (c.transport b.2) c.reference.surface w (c.normData.first w))))) ∧
    (∀ b ∈ c.region,
      Set.BijOn (c.transport b.2) c.reference.surface (c.domain b.2).surface ∧
      (∀ w ∈ c.reference.surface, c.inverseTransport b.2 (c.transport b.2 w) = w) ∧
      (∀ w ∈ (c.domain b.2).surface, c.transport b.2 (c.inverseTransport b.2 w) = w) ∧
      (∀ i w, w ∈ c.reference.side i → c.transport b.2 w ∈ (c.domain b.2).side i) ∧
      ContDiffOn ℝ ∞ (c.transport b.2) c.reference.surface ∧
      ContDiffOn ℝ ∞ (c.inverseTransport b.2) (c.domain b.2).surface) ∧
    (∀ b ∈ c.region, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : Floer.ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      c.transport b.2 (((D.polygonData n X c.reference).endChart i).toFun (s, t)) =
        ((D.polygonData n X (c.domain b.2)).endChart i).toFun (s, t)) ∧
    TubularChartRealization (I := I) c.reference.surface c.normData.measure 4
      (weightedJet c.normData c.reference)
      (ContinuousLinearMap.fst ℝ _ _) (PolygonW1p c.normData c.reference c.planes 4).subtypeL
      Prod.snd c.region c.core (fun b w ↦ c.map b (c.transport b.2 w)) ∧
    VariationRealization c.normData c.planes 4 (ContinuousLinearEquiv.refl ℝ _)
      c.region c.core (fun b w ↦ c.map b (c.transport b.2 w)) c.frame ∧
    (∀ b ∈ c.region, b.2 ∈ c.domainChart.source ∧
      c.domain b.2 = (c.domainChart b.2).val) ∧
    (∀ i, ∃ (γ : ℝ → ℂ)
      (trace : PolygonW1p c.normData c.reference c.planes 4 →L[ℝ]
        Lp E 4 (volume.restrict (Ioo (0 : ℝ) 1))),
      TraceRealization c.normData c.planes 4 γ i trace) ∧
    (∀ i, ContDiffOn ℝ ∞ (fun b : c.Model ↦ (c.domain b.2).angle i) c.region)

/-- **Packages C1c, C1d, C1e in the native interface.** For the data of a normalized native
section with the clauses of the native local model, every chart `nativePolygonChart` satisfies
the section and coordinate conjuncts of `PolygonChart.Realized`. -/
theorem nativePolygonChart_realized_core
    (N : W × B → PolygonLp (V := E) S 4) (region : Set (W × B)) (hOpen : IsOpen region)
    (hReg : region ⊆ T.region (Src).transportParameters)
    (hN : ContDiffOn ℝ ∞ N region)
    (hPin : ∀ b ∈ region, ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d₀.val.surface →
      (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d₀.val ξ →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
          ((Src).domain b.2).surface ∧
        (N b : ℂ → E) =ᵐ[S.measure] fun w ↦ S.weight w •
          T.transportedFrame b.1 ((Src).discTransport b.2) ((Src).discTransportInverse b.2) w
            ((D.polygonData n X ((Src).domain b.2)).residualAlong
              (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
              (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w (S.first w))))
    (hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p (((D.polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((D.polygonData n X ((Src).domain p)).endChart i).toFun (s, t))
    (represent : {b // b ∈ region ∧ N b = 0} → D.Configurations X x z)
    (quotientChart : OpenPartialHomeomorph {b // N b = 0} (D.Moduli X x z))
    (c : PolygonChart D X x z 4)
    (hc : c = nativePolygonChart D hn X x z d₀ T N region represent quotientChart) :
    CoreRealized D X x z c := by
  subst hc
  unfold CoreRealized
  dsimp only [nativePolygonChart, PolygonChart.Model]
  have hP : IsOpen (Src).transportParameters := harmonicNormalizedSource_isOpen hn d₀
  have hparam : ∀ b ∈ region, b.2 ∈ (Src).transportParameters := fun b hb ↦ (hReg hb).2
  have hInv : ∀ p ∈ (Src).transportParameters,
      LeftInvOn ((Src).discTransportInverse p) ((Src).discTransport p) d₀.val.surface :=
    fun p hp ↦ (harmonicNormalizedSource_transport_realized hn d₀ hp).2.1
  obtain ⟨hDense, hTube⟩ := T.transported_tubularChartRealization hP hOpen hReg
    (Src).discTransport (Src).discTransportInverse hInv
  refine ⟨⟨by norm_num, by simp⟩, ⟨hOpen, inter_subset_left, hDense, hN, ?_⟩, ?_, ?_, hTube,
    ?_, ?_, ?_, ?_⟩
  · -- C1e: pinning on the smooth core
    rintro b ⟨hb, hbc⟩
    obtain ⟨ξ, hξ, hj⟩ := T.core_has_rawJet hbc
    exact hPin b hb ξ hξ hj
  · -- C1c: the source transport
    intro b hb
    obtain ⟨hbij, hleft, hright, hside, hsmooth, hinv⟩ :=
      harmonicNormalizedSource_transport_realized hn d₀ (hparam b hb)
    exact ⟨hbij, fun w hw ↦ hleft hw, fun w hw ↦ hright hw, fun i w hw ↦ hside i hw,
      hsmooth, hinv⟩
  · intro b _
    exact hEnd b.2
  · -- first variations in map directions
    rintro b ⟨⟨hb, -⟩, -⟩ ξ v hξ hj w hw
    have hs : ∀ t : ℝ, (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).2 = b.2 := by
      intro t
      simp
    have h1 : ∀ t : ℝ, (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).1 =
        b.1 + t • v := by
      intro t
      simp
    have heq : (fun t : ℝ ↦ (T.map (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).1 ∘
          (Src).discTransportInverse
            (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).2)
          ((Src).discTransport (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).2 w)) =
        fun t : ℝ ↦ (T.map (b.1 + t • v) ∘ (Src).discTransportInverse b.2)
          ((Src).discTransport b.2 w) := by
      funext t
      rw [hs t, h1 t]
    change HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ (T.map (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).1 ∘
          (Src).discTransportInverse
            (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).2)
          ((Src).discTransport (b + t • (ContinuousLinearEquiv.refl ℝ (W × B)).symm (v, 0)).2 w)) 0 _
    rw [heq]
    exact T.hasMFDerivAt_transportedMap_direction (hReg hb) (hInv _ (hparam b hb)) v ξ hξ hj hw
  · intro b _
    refine ⟨?_, ?_⟩
    · rw [harmonicNormalizedDomainChart_source]
      exact mem_univ _
    · exact harmonicNormalizedSource_domain hn d₀ b.2
  · intro i
    exact ⟨polygonTraceArc d₀.val i, exists_polygonTraceRealization d₀.val T.read T.read_realizes i⟩
  · intro i
    have h := harmonicNormalizedSource_angle_contDiff hn d₀
    have hi : ContDiff ℝ ∞ (fun p : B ↦ ((Src).domain p).angle i) := contDiff_pi.mp h i
    exact (hi.comp contDiff_snd).contDiffOn

omit [FiniteDimensional ℝ E] in
/-- **Assembly of `PolygonChart.Realized`.** The core conjuncts and the six remaining ones
(brane supports, Sobolev realization on the core, representatives, quotient chart, derivative
regularity at zeros, sliced index and parity) give the native realization. -/
theorem polygonChart_realized_of_core (c : PolygonChart D X x z 4)
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ)
    (hcore : CoreRealized D X x z c)
    (hbranes : ∀ a, (branes a).support = L a)
    (hsob : ∀ b ∈ c.core, SobolevRealization (D.polygonData n X c.reference) c.normData
      δ (gap 0) 4 (branes ∘ Floer.FloerGeometry.sideLabels X)
      (fun w ↦ c.map b (c.transport b.2 w)) (c.frame b) c.planes)
    (hrep : ∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
      (c.represent b).val.1 = c.domain b.val.2 ∧
      (c.represent b).val.2.solution.toFun = c.map b.val)
    (hquot : QuotientChartRealization D X x z c.sectionMap c.region c.represent c.quotientChart)
    (hderiv : SectionDerivativeRegularity c.sectionMap c.region (fderiv ℝ c.sectionMap))
    (hindex : ∀ b ∈ c.region, c.sectionMap b = 0 →
      let A := fderiv ℝ c.sectionMap b
      let fixed := A.comp (ContinuousLinearMap.inl ℝ
        (PolygonW1p c.normData c.reference c.planes 4) (Fin (n - 2) → ℝ))
      PolygonIndexRealization hn fixed A A.index ∧
      (A.index : ZMod 2) =
        (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) -
          D.degree (X 0) (X (Fin.last n)) z + n) :
    c.Realized D X x z hn branes δ gap := by
  obtain ⟨hp, hsec, htr, hend, htube, hvar, hdom, htrace, hang⟩ := hcore
  exact ⟨hbranes, hp, hsob, hsec, htr, hend, htube, hvar, hdom, htrace, hang, hrep, hquot,
    hderiv, hindex⟩

end JainFirst.Unconditional.Polygon.Chart
