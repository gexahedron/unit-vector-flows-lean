module

public import JainFirst.Unconditional.Polygon.Chart.Slice
public import JainFirst.Unconditional.Polygon.Chart.NormalizedCut
public import JainFirst.NativeInterface.V2.HarmonicSourceInterior
public import JainFirst.NativeInterface.PolygonValueTubeTransportFrame
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Unconditional.Polygon.Chart.Slice

/-!
# Slice charts from a native normalized section

`exists_sliceChart_of_native` turns the data of a native polygon section on the normalized moving
source `harmonicNormalizedSource hn d₀` into a `SliceChart` realizing the centre polygon in
transported coordinates (`SliceChart.RealizesAt`):

* source `W × ℝ^{n-2}` (`W = PolygonW1p S d₀ F 4`), shifted so that the native centre
  `(0, harmonicNormalizedSourceCenter hn d₀)` becomes `0`;
* `domain b`, `transport b`, `map b := T.map b.1 ∘ discTransportInverse b.2` exactly as in the native
  chart (package C1c), all domains normalized;
* the hypotheses are exactly the clauses that the native local model
  `JainFirst.Floer.V4.exists_graphPolygonSeed_localModel` supplies: a `C^∞` section on an open
  region (C1d), the pinning at every smooth parameter of the region in transported coordinates
  (C1e), and native polygons at the zeros.

The geometric clauses (transport diffeomorphisms, interior transport, positivity of the weight,
nonvanishing direction, the measure charging every open subset of the disc) are proved here from
the normalized source and `S.Valid`.
-/

public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Chart

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

/-- A density that is positive on the open disc gives positive mass to every nonempty open subset
of the disc. -/
theorem sobolevMeasure_ne_zero {n : ℕ} {S : SobolevData} {d : PolygonDomain n} (hS : S.Valid d)
    {V : Set ℂ} (hV : IsOpen V) (hne : (V ∩ openDisc).Nonempty) : S.measure V ≠ 0 := by
  have hs : IsOpen (V ∩ openDisc) := hV.inter Metric.isOpen_ball
  have hpos : 0 < (volume : Measure ℂ) (V ∩ openDisc) := hs.measure_pos volume hne
  have hρ : Measurable S.density := hS.2.2.2.2.1
  have hρpos : ∀ y ∈ V ∩ openDisc, S.density y ≠ 0 := fun y hy ↦
    ((hS.2.2.2.2.2 y (DiscBoundaryExpansion.openDisc_subset_surface d hy.2)).2.1).ne'
  rw [SobolevData.measure, Measure.restrict_apply hV.measurableSet,
    withDensity_apply _ hs.measurableSet]
  intro h0
  rw [lintegral_eq_zero_iff hρ, Filter.EventuallyEq, ae_restrict_iff' hs.measurableSet] at h0
  have hzero : (volume : Measure ℂ) (V ∩ openDisc) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with y hy hys
    exact hρpos y hys (hy hys)
  exact hpos.ne' hzero

/-- The reading direction of valid Sobolev data does not vanish on the surface. -/
theorem sobolevFirst_ne_zero {n : ℕ} {S : SobolevData} {d : PolygonDomain n} (hS : S.Valid d)
    {w : ℂ} (hw : w ∈ d.surface) : S.first w ≠ 0 := by
  intro h
  have hinj := (hS.2.2.2.2.2 w hw).2.2.2.injective
  have h10 := @hinj (1, 0) (0, 0) (by simp [h])
  simp at h10

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) {n : ℕ} (hn : 2 ≤ n) (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n))) (d₀ : NormalizedDomain n)
  {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  (T : PolygonValueTube (I := I) (M := M) d₀.val S F 4) (f : ℂ → M)

local notation "Src" => harmonicNormalizedSource hn d₀
local notation "Center" => harmonicNormalizedSourceCenter hn d₀
local notation "W" => PolygonW1p S d₀.val F 4
local notation "B" => (Fin (n - 2) → ℝ)

/-- **Packages C1c, C1d, C1e from the native section.** A native section on the normalized source
with the clauses of the native local model is a realizing slice chart, all of whose domains are
normalized. -/
theorem exists_sliceChart_of_native (hS : S.Valid d₀.val)
    (N : W × B → Lp E 4 S.measure) (region : Set (W × B)) (hOpen : IsOpen region)
    (hCenter : ((0 : W), Center) ∈ region)
    (hReg : region ⊆ T.region (Src).transportParameters)
    (hN : ContDiffOn ℝ ∞ N region)
    (hf : ∀ w ∈ d₀.val.surface, T.tube (w, 0) = f w)
    (hPin : ∀ b ∈ region, ∀ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d₀.val.surface →
      (b.1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d₀.val ξ →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.map b.1 ∘ (Src).discTransportInverse b.2)
          ((Src).domain b.2).surface ∧
        (N b : ℂ → E) =ᵐ[S.measure] fun w ↦ S.weight w •
          T.transportedFrame b.1 ((Src).discTransport b.2) ((Src).discTransportInverse b.2) w
            ((D.polygonData n X ((Src).domain b.2)).residualAlong
              (T.map b.1 ∘ (Src).discTransportInverse b.2) ((Src).discTransport b.2 w)
              (fderivWithin ℝ ((Src).discTransport b.2) d₀.val.surface w (S.first w))))
    (hZeros : ∀ b ∈ region, N b = 0 →
      ∃ w : Floer.Polygon (D.polygonData n X ((Src).domain b.2)) (L ∘ FloerGeometry.sideLabels X)
        (D.endPaths X x z), w.toFun = T.map b.1 ∘ (Src).discTransportInverse b.2) :
    ∃ A : SliceChart D X, A.reference = d₀.val ∧ (∀ b, A.domain b ∈ NormalizedDomain n) ∧
      A.RealizesAt x z d₀.val f := by
  let c : W × B := (0, Center)
  let A : SliceChart D X :=
    { source := W × B
      measure := S.measure
      reference := d₀.val
      domain := fun b ↦ (Src).domain (b + c).2
      transport := fun b ↦ (Src).discTransport (b + c).2
      map := fun b ↦ T.map (b + c).1 ∘ (Src).discTransportInverse (b + c).2
      smoothParameters := {b | ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ d₀.val.surface ∧
        ((b + c).1.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d₀.val ξ}
      nonlinear := fun b ↦ N (b + c)
      weight := S.weight
      direction := S.first
      frame := fun b w ↦ T.transportedFrame (b + c).1 ((Src).discTransport (b + c).2)
        ((Src).discTransportInverse (b + c).2) w }
  have hP : IsOpen (Src).transportParameters := harmonicNormalizedSource_isOpen hn d₀
  have hparam : ∀ b ∈ region, b.2 ∈ (Src).transportParameters := fun b hb ↦ (hReg hb).2
  refine ⟨A, rfl, fun b ↦ harmonicNormalizedSource_domain_mem hn d₀ _, ?_⟩
  let U : Set (W × B) := (fun b ↦ b + c) ⁻¹' region
  have hU : IsOpen U := hOpen.preimage (continuous_id.add continuous_const)
  have h0U : (0 : W × B) ∈ U := by
    change 0 + c ∈ region
    rw [zero_add]
    exact hCenter
  have hc0 : (0 : W × B) + c = c := zero_add c
  refine ⟨U, hU, h0U, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the smooth parameters are dense in `U`
    intro b hb
    have hcl : b + c ∈ closure (T.core (Src).transportParameters) :=
      T.region_subset_closure_core hP (hReg hb)
    have hsub : (fun b ↦ b + c) ⁻¹' T.core (Src).transportParameters ⊆ A.smoothParameters := by
      intro b' hb'
      exact T.core_has_rawJet hb'
    have hcl' : b ∈ closure ((fun b ↦ b + c) ⁻¹' T.core (Src).transportParameters) := by
      have h := (Homeomorph.addRight c).preimage_closure (T.core (Src).transportParameters)
      have hb' : b ∈ (Homeomorph.addRight c) ⁻¹' closure (T.core (Src).transportParameters) := hcl
      rw [h] at hb'
      exact hb'
    exact hU.inter_closure ⟨hb, closure_mono hsub hcl'⟩
  · -- C1d
    have hmaps : MapsTo (fun b : W × B ↦ b + c) U region := fun b hb ↦ hb
    exact (hN.comp (contDiff_id.add contDiff_const).contDiffOn hmaps).of_le
      (by exact_mod_cast le_top)
  · change (Src).domain ((0 : W × B) + c).2 = d₀.val
    rw [hc0]
    exact harmonicNormalizedSource_center hn d₀
  · intro w hw
    change T.map ((0 : W × B) + c).1 ((Src).discTransportInverse ((0 : W × B) + c).2 w) = f w
    rw [hc0]
    have hcm := harmonicNormalizedSource_center_mem hn d₀
    have hid := harmonicNormalizedSource_center_id hn d₀ hw
    have hleft := (harmonicNormalizedSource_transport_realized hn d₀ hcm).2.1 hw
    have hσ : (Src).discTransportInverse Center w = w := by
      rw [show (Src).discTransport Center w = w from hid] at hleft
      exact hleft
    change T.tube ((Src).discTransportInverse Center w,
      T.valueAt 0 ((Src).discTransportInverse Center w)) = f w
    rw [hσ, T.valueAt_eq hw, map_zero]
    exact hf w hw
  · intro b hb
    have hp := hparam _ hb
    obtain ⟨hbij, -, -, -, hsmooth, -⟩ := harmonicNormalizedSource_transport_realized hn d₀ hp
    exact ⟨hbij, harmonicNormalizedSource_transport_contDiffOn hn d₀ _,
      harmonicSourceTransport_mapsTo_openDisc hn d₀ _⟩
  · intro w hw
    exact ⟨(hS.2.2.2.2.2 w hw).1, sobolevFirst_ne_zero hS hw⟩
  · change S.measure = S.measure.restrict openDisc
    rw [SobolevData.measure, Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_self]
  · intro V hV hne
    exact sobolevMeasure_ne_zero hS hV hne
  · rintro b hb ⟨ξ, hξ, hjet⟩
    exact hPin (b + c) hb ξ hξ hjet
  · intro b hb h0
    obtain ⟨w, hw⟩ := hZeros (b + c) hb h0
    exact ⟨w, fun y _ ↦ congrFun hw y⟩

end JainFirst.Unconditional.Polygon.Chart
