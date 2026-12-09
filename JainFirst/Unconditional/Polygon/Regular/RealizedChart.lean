module

public import JainFirst.Unconditional.Polygon.Regular.QuotientRealize
public import JainFirst.Unconditional.Polygon.Regular.ExceptParity
public import JainFirst.Unconditional.Polygon.Close.NativeRepresent
public import JainFirst.NativeInterface.V2.PolygonMarkedIndex
import all JainFirst.Unconditional.Polygon.Chart.NativeChart
import all JainFirst.Unconditional.Polygon.Chart.SelectedRealized
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry

/-!
# Realized native charts at regular parameters (parity-free)

Source: McDuff–Salamon, *J-holomorphic curves and symplectic topology*, Theorem 3.1.6 (at a regular
parameter the moduli space is a smooth manifold, charted by the zero sets of the section in slices),
Theorem A.3.3; Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9j–9k.

* `realizedExceptParity_of_parametricSection` (generic): the parity-free replacement of
  `Chart.realized_of_parametricSection`. For the native chart of the slice
  `b ↦ sectionMap (a, b)` of a jointly smooth parametric section on an open region, with pinning,
  matching ends, brane supports, fixed-tube Sobolev realization, representatives (conjunct 12) and a
  quotient chart (conjunct 13), regularity at every zero of the region (Fredholm and surjective
  slice derivative, Fredholm fixed-domain part) gives `PolygonChart.RealizedExceptParity`. No
  shrinking to a centre neighbourhood and no index parity is used.
* **`exists_goodRealizedChart`**: for a good cover, a regular parameter `q` of it, a chart `j` of
  the cover whose transported centre chords are `x, z`, and a zero `b₀` in its good region, there is
  a native polygon chart of `D⋆ q` (on the good region, with the literal slice section) that is
  `RealizedExceptParity` with the selected branes, the weight `δ⋆` and any gaps above `δ⋆` at the
  output, whose quotient chart's target contains the moduli point of every configuration presented
  by a zero of the good region, and which satisfies `ParityFormula` as soon as the native chart
  has the centre parity (`SelectedNativeChart.CentreParity`, package C3, not assumed).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Regular

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Centre JainFirst.Unconditional.Polygon.Cover
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Chart

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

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

set_option maxHeartbeats 2700000 in
/-- **Parity-free realization of the native chart of a parametric section.** -/
theorem realizedExceptParity_of_parametricSection {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] (a : Λ) (sectionMap : Λ × (W × B) → PolygonLp (V := E) S 4)
    (region : Set (W × B)) (hOpen : IsOpen region)
    (hReg : region ⊆ T.region (Src).transportParameters)
    (hSmooth : ContDiffOn ℝ ∞ sectionMap (univ ×ˢ region))
    (hPin : ∀ b ∈ region, ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d₀.val.surface →
      (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d₀.val ξ →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
          ((Src).domain b.2).surface ∧
        (sectionMap (a, b) : ℂ → E) =ᵐ[S.measure] fun w ↦ S.weight w •
          T.transportedFrame b.1 ((Src).discTransport b.2) ((Src).discTransportInverse b.2) w
            ((D.polygonData n X ((Src).domain b.2)).residualAlong
              (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
              (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w (S.first w))))
    (hEnd : ∀ p : B, ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval),
      (if i = 0 then s ≤ -R else R ≤ s) →
      (Src).discTransport p (((D.polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((D.polygonData n X ((Src).domain p)).endChart i).toFun (s, t))
    (branes : O → BraneData I M) (δ : ℝ) (gap : Fin (n + 1) → ℝ)
    (hbranes : ∀ Y, (branes Y).support = L Y)
    (hfix : ∀ b ∈ T.core (Src).transportParameters,
      SobolevRealization (D.polygonData n X d₀.val) S δ (gap 0) 4
        (branes ∘ FloerGeometry.sideLabels X) (T.map b.1) (T.frame b.1) F)
    (represent : {b // b ∈ region ∧ sectionMap (a, b) = 0} → D.Configurations X x z)
    (quotientChart : OpenPartialHomeomorph {b // sectionMap (a, b) = 0} (D.Moduli X x z))
    (c : PolygonChart D X x z 4)
    (hc : c = nativePolygonChart D hn X x z d₀ T (fun b ↦ sectionMap (a, b)) region represent
      quotientChart)
    (hrep : ∀ b : {b // b ∈ c.region ∧ c.sectionMap b = 0},
      (c.represent b).val.1 = c.domain b.val.2 ∧
      (c.represent b).val.2.solution.toFun = c.map b.val)
    (hquot : QuotientChartRealization D X x z c.sectionMap c.region c.represent c.quotientChart)
    (hregular : ∀ b ∈ region, sectionMap (a, b) = 0 →
      (fderiv ℝ (fun b ↦ sectionMap (a, b)) b).IsFredholm ∧
      Surjective (fderiv ℝ (fun b ↦ sectionMap (a, b)) b) ∧
      ((fderiv ℝ (fun b ↦ sectionMap (a, b)) b).comp
        (ContinuousLinearMap.inl ℝ W B)).IsFredholm) :
    c.RealizedExceptParity D X x z hn branes δ gap := by
  have hcore := coreRealized_of_parametricSection D hn X x z d₀ T a sectionMap region hOpen hReg
    hSmooth hPin hEnd represent quotientChart c hc
  have hsob := nativePolygonChart_sobolevRealization D hn X x z d₀ T _ region hReg branes δ (gap 0)
    hfix represent quotientChart c hc
  have hN : ContDiffOn ℝ ∞ (fun b ↦ sectionMap (a, b)) region := contDiffOn_slice a hSmooth
  subst hc
  obtain ⟨hp, hsec, htr, hend, htube, hvar, hdom, htrace, hang⟩ := hcore
  refine ⟨hbranes, hp, hsob, hsec, htr, hend, htube, hvar, hdom, htrace, hang, hrep, hquot,
    fun b hb h0 ↦ ?_, fun b hb h0 ↦ ?_⟩
  · obtain ⟨hF, hS, -⟩ := hregular b hb h0
    have hd : DifferentiableAt ℝ (fun b ↦ sectionMap (a, b)) b :=
      ((hN b hb).contDiffAt (hOpen.mem_nhds hb)).differentiableAt (by simp)
    exact ⟨hd.hasFDerivAt, hF, hS⟩
  · exact polygonIndexRealization_of_fixed_fredholm hn _ (hregular b hb h0).2.2

end Generic

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

private theorem exists_polygon_of_eq₄ {n : ℕ} {X : Fin (n + 1) → Label} (a : Λ)
    {d : PolygonDomain n}
    {e e' : Fin (n + 1) → C(ChordInterval, Dart E → UnitSphere)} (he : e = e')
    (u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e) :
    ∃ w : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d)
      ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) e', w.toFun = u.toFun := by
  subst he
  exact ⟨u, rfl⟩

/-- The source transports of the selected geometry match the ends. -/
theorem selected_hEnd (q : Λ) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → Label)
    (d₀ : NormalizedDomain n) (p : Fin (n - 2) → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval), (if i = 0 then s ≤ -R else R ≤ s) →
      (harmonicNormalizedSource hn d₀).discTransport p
          ((((selectedGeometry G φ q).polygonData n X d₀.val).endChart i).toFun (s, t)) =
        ((((selectedGeometry G φ q).polygonData n X
          ((harmonicNormalizedSource hn d₀).domain p)).endChart i).toFun (s, t)) := by
  obtain ⟨R, hR, h⟩ := blockFloerGeometry_harmonicSourceTransport_tail (selectedPair G φ)
    (potentialProductStructure (Dart E)) (Native.Slice.Block.productStructure_compatible (Dart E))
    (selectedDegree G φ) X hn d₀ p
  refine ⟨R, hR, fun i s t hst ↦ ?_⟩
  rw [selectedGeometry_eq]
  simpa only [blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart] using h i s t hst

variable {m : ℕ} {hn : 2 ≤ m + 2} {X : Fin (m + 3) → Label}

set_option maxHeartbeats 2800000 in
/-- Realization on the good region, retaining the native section, source and
the readback of its actual representatives. -/
theorem exists_goodRealizedChart_with_witness (cov : GoodCover G φ) {q : Λ} (hq : cov.RegularAt q)
    (j : cov.ι (m + 2) hn X)
    {x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2)))}
    (hx : ∀ i, x i = selectedGeneratorsSeedEquiv G φ (cov.chart (m + 2) hn X j).1.a q _ _
      ((cov.chart (m + 2) hn X j).1.x i))
    (hz : z = selectedGeneratorsSeedEquiv G φ (cov.chart (m + 2) hn X j).1.a q _ _
      (cov.chart (m + 2) hn X j).1.z)
    (b₀ : {b // b ∈ goodRegion (cov.chart (m + 2) hn X j) q ∧
      (cov.chart (m + 2) hn X j).2.model.sectionMap (q, b) = 0})
    (gap : Fin (m + 3) → ℝ) (hgap : selectedWeight G φ < gap 0) :
    ∃ C : PolygonChart (selectedGeometry G φ q) X x z 4,
      C.RealizedExceptParity (selectedGeometry G φ q) X x z hn (selectedBranes G φ)
        (selectedWeight G φ) gap ∧
      (∀ (b : {b // b ∈ goodRegion (cov.chart (m + 2) hn X j) q ∧
          (cov.chart (m + 2) hn X j).2.model.sectionMap (q, b) = 0})
        (v : (selectedGeometry G φ q).Configurations X x z),
        v.val.1 = (harmonicNormalizedSource hn (cov.chart (m + 2) hn X j).1.d).domain b.val.2 →
        EqOn v.val.2.solution.toFun ((cov.chart (m + 2) hn X j).2.model.T.map b.val.1 ∘
          (harmonicNormalizedSource hn (cov.chart (m + 2) hn X j).1.d).discTransportInverse
            b.val.2) v.val.1.surface →
        moduliPoint (selectedGeometry G φ q) X x z v ∈ C.quotientChart.target) ∧
      ((cov.chart (m + 2) hn X j).2.CentreParity → C.ParityFormula (selectedGeometry G φ q) X x z) ∧
      (let c := cov.chart (m + 2) hn X j
       let N := fun b ↦ c.2.model.sectionMap (q, b)
       let U := goodRegion c q
       ∃ (represent : {b // b ∈ U ∧ N b = 0} → (selectedGeometry G φ q).Configurations X x z)
         (qc : OpenPartialHomeomorph {b // N b = 0} ((selectedGeometry G φ q).Moduli X x z)),
         C = nativePolygonChart (selectedGeometry G φ q) hn X x z c.1.d c.2.model.T N U
            represent qc ∧
         ∀ b, (represent b).val.1 = (harmonicNormalizedSource hn c.1.d).domain b.val.2 ∧
           (represent b).val.2.solution.toFun = c.2.model.T.map b.val.1 ∘
             (harmonicNormalizedSource hn c.1.d).discTransportInverse b.val.2) := by
  classical
  set c := cov.chart (m + 2) hn X j with hcdef
  set Src := harmonicNormalizedSource hn c.1.d with hSrc
  -- representatives (conjunct 12)
  have hends : (selectedGeometry G φ c.1.a).endPaths X c.1.x c.1.z =
      (selectedGeometry G φ q).endPaths X x z := by
    rw [show x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i) from funext hx, hz,
      selectedGeometry_endPaths_seed]
  obtain ⟨represent, hrep⟩ := Close.exists_zeroRepresent (selectedGeometry G φ q) X x z
    (by omega) (fun Y ↦ isClosed_decoratedLabels G Y)
    (fun b ↦ c.2.model.sectionMap (q, b)) (goodRegion c q) (fun b ↦ Src.domain b.2)
    (fun b ↦ c.2.model.T.map b.1 ∘ Src.discTransportInverse b.2)
    (fun b hb h0 ↦ by
      obtain ⟨-, w, hw⟩ := c.2.model.zeros b (goodRegion_subset_valueRegion c q hb).1 q h0
      obtain ⟨w', hw'⟩ := exists_polygon_of_eq₄ (G := G) (φ := φ) (X := X) q hends w
      exact ⟨w', hw'.trans hw⟩)
  -- the quotient chart (conjunct 13)
  obtain ⟨qc, hqc⟩ := exists_goodQuotientChart c q hx hz represent (fun b ↦ (hrep b).1)
    (fun b ↦ (hrep b).2) b₀
  refine ⟨nativePolygonChart (selectedGeometry G φ q) hn X x z c.1.d c.2.model.T
    (fun b ↦ c.2.model.sectionMap (q, b)) (goodRegion c q) represent qc,
    ?_, ?_, ?_, ⟨represent, qc, rfl, hrep⟩⟩
  · -- realization
    obtain ⟨Cn, hCn, hNb⟩ := c.2.model.vertical_bound
    have hfix : ∀ b ∈ c.2.model.T.core Src.transportParameters,
        SobolevRealization ((selectedGeometry G φ q).polygonData (m + 2) X c.1.d.val)
          (harmonicPolygonSobolevData c.1.d.val hn (selectedWeight G φ)) (selectedWeight G φ)
          (gap 0) 4 (selectedBranes G φ ∘ FloerGeometry.sideLabels X) (c.2.model.T.map b.1)
          (c.2.model.T.frame b.1)
          (GraphPolygonReferenceField.planes G φ (FloerGeometry.sideLabels X) c.2.model.A
            c.1.u.onSide) := fun b hb ↦
      GraphPolygonReferenceField.polygonValueTube_sobolevRealization G φ
        (FloerGeometry.sideLabels X) c.2.model.A c.1.u.onSide c.2.model.tube_eq
        ((selectedGeometry G φ q).polygonData (m + 2) X c.1.d.val) ⟨by norm_num, by simp⟩
        ⟨selectedWeight_pos G φ, hgap⟩
        (harmonicPolygonSobolevData_valid c.1.d.val hn (selectedWeight G φ))
        (harmonicPolygonSobolevData_cylindricalOnEnds hn _ (selectedWeight G φ)
          (fun i p hp ↦ Recover.selected_endChart_eq_harmonic (G := G) (φ := φ) (X := X)
            (hn := hn) q c.1.d.val i hp.2)) hCn hNb hb
    refine realizedExceptParity_of_parametricSection (selectedGeometry G φ q) hn X x z c.1.d
      c.2.model.T q c.2.model.sectionMap (goodRegion c q) (isOpen_goodRegion c q)
      (goodRegion_subset_tubeRegion c q)
      (c.2.model.smooth.mono (prod_mono subset_rfl
        (fun b hb ↦ (goodRegion_subset_valueRegion c q hb).1)))
      (fun b hb ξ hξ hj ↦ c.2.model.residual b (goodRegion_subset_valueRegion c q hb).1 ξ hξ hj q)
      (selected_hEnd q hn X c.1.d) (selectedBranes G φ) (selectedWeight G φ) gap
      (selectedBranes_support G φ) hfix represent qc _ rfl (fun b ↦ hrep b) hqc ?_
    intro b hb h0
    obtain ⟨hCD, -, hFred, -, hFix, -⟩ := c.2.regular _ hb.1
    have hdiff : DifferentiableAt ℝ c.2.model.sectionMap (q, b) := hCD.differentiableAt (by simp)
    have hslice := fderiv_slice_eq hdiff
    refine ⟨?_, ?_, ?_⟩
    · rw [hslice]
      exact hFred
    · exact hq (m + 2) hn X j b hb.1 h0
    · rw [hslice]
      exact hFix
  · -- coverage of the presented configurations
    intro b v hvd hvm
    have hsrc : (⟨b.val, b.property.2⟩ : {b // c.2.model.sectionMap (q, b) = 0}) ∈ qc.source := by
      rw [hqc.1]
      exact b.property.1
    have hmem := qc.map_source hsrc
    rw [hqc.2.1 b] at hmem
    have heq : moduliPoint (selectedGeometry G φ q) X x z (represent b) =
        moduliPoint (selectedGeometry G φ q) X x z v := by
      refine moduliPoint_eq_of_eqOn _ _ ((hrep b).1.trans hvd.symm) ?_
      intro w hw
      have hw' : w ∈ v.val.1.surface := by
        rw [hvd, ← (hrep b).1]
        exact hw
      rw [(hrep b).2]
      exact (hvm hw').symm
    rw [heq] at hmem
    exact hmem
  · -- parity from the centre parity
    intro hpar b hb h0
    obtain ⟨hCD, -, -, -, hFix, hFixIdx⟩ := c.2.regular _ hb.1
    have hdiff : DifferentiableAt ℝ c.2.model.sectionMap (q, b) := hCD.differentiableAt (by simp)
    have hslice := fderiv_slice_eq hdiff
    let D₀ := fderiv ℝ (fun y ↦ c.2.model.sectionMap (q, y)) b
    have hFixSlice : (D₀.comp (ContinuousLinearMap.inl ℝ c.2.model.W (Fin (m + 2 - 2) → ℝ))).IsFredholm := by
      dsimp only [D₀]
      rw [hslice]
      exact hFix
    change (D₀.index : ZMod 2) = _
    apply (polygonIndex_mod_two_iff_fixed hn D₀ hFixSlice
      (fun i ↦ (selectedGeometry G φ q).degree _ _ (x i)) ((selectedGeometry G φ q).degree _ _ z)).2
    dsimp only [D₀]
    rw [hslice, hFixIdx]
    have hpar' := hpar
    simp only [SelectedNativeChart.CentreParity, SelectedUniversalChart.CentreParity] at hpar'
    change ((c.2.model.centreDerivative.index : ℤ) : ZMod 2) = _ at hpar'
    rw [hpar']
    rw [show x = fun i ↦ selectedGeneratorsSeedEquiv G φ c.1.a q _ _ (c.1.x i) from funext hx, hz]
    simp only [selectedGeometry_degree_seed]
    rfl

set_option maxHeartbeats 1600000 in
/-- **A realized native chart (parity-free) on the good region at a regular parameter.** -/
theorem exists_goodRealizedChart (cov : GoodCover G φ) {q : Λ} (hq : cov.RegularAt q)
    (j : cov.ι (m + 2) hn X)
    {x : ∀ i : Fin (m + 2), (selectedGeometry G φ q).Generators (X i.castSucc) (X i.succ)}
    {z : (selectedGeometry G φ q).Generators (X 0) (X (Fin.last (m + 2)))}
    (hx : ∀ i, x i = selectedGeneratorsSeedEquiv G φ (cov.chart (m + 2) hn X j).1.a q _ _
      ((cov.chart (m + 2) hn X j).1.x i))
    (hz : z = selectedGeneratorsSeedEquiv G φ (cov.chart (m + 2) hn X j).1.a q _ _
      (cov.chart (m + 2) hn X j).1.z)
    (b₀ : {b // b ∈ goodRegion (cov.chart (m + 2) hn X j) q ∧
      (cov.chart (m + 2) hn X j).2.model.sectionMap (q, b) = 0})
    (gap : Fin (m + 3) → ℝ) (hgap : selectedWeight G φ < gap 0) :
    ∃ C : PolygonChart (selectedGeometry G φ q) X x z 4,
      C.RealizedExceptParity (selectedGeometry G φ q) X x z hn (selectedBranes G φ)
        (selectedWeight G φ) gap ∧
      (∀ (b : {b // b ∈ goodRegion (cov.chart (m + 2) hn X j) q ∧
          (cov.chart (m + 2) hn X j).2.model.sectionMap (q, b) = 0})
        (v : (selectedGeometry G φ q).Configurations X x z),
        v.val.1 = (harmonicNormalizedSource hn (cov.chart (m + 2) hn X j).1.d).domain b.val.2 →
        EqOn v.val.2.solution.toFun ((cov.chart (m + 2) hn X j).2.model.T.map b.val.1 ∘
          (harmonicNormalizedSource hn (cov.chart (m + 2) hn X j).1.d).discTransportInverse
            b.val.2) v.val.1.surface →
        moduliPoint (selectedGeometry G φ q) X x z v ∈ C.quotientChart.target) ∧
      ((cov.chart (m + 2) hn X j).2.CentreParity → C.ParityFormula (selectedGeometry G φ q) X x z) := by
  obtain ⟨C, hreal, hcov, hpar, _⟩ :=
    exists_goodRealizedChart_with_witness cov hq j hx hz b₀ gap hgap
  exact ⟨C, hreal, hcov, hpar⟩

end JainFirst.Unconditional.Polygon.Regular
