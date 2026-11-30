module

public import JainFirst.Floer.V4.Cards.PinnedChartConsequences
public import JainFirst.StripUniversalRegularity
import all JainFirst.Floer.V4.Cards.PinnedFredholm
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.GeometricCounts

/-!
# Geometric criteria for pinned orbit slices

Infinitesimal invariance follows by differentiating a local parametrization of the
actual nonlinear level. Slice isolation follows from a continuous local chart into
the actual class-labelled quotient which is injective near the base point. Neither
an index nor a kernel dimension is assumed.

Surjectivity uses the same continuous-annihilator criterion as the strip regularity
stream. This does not select a regular perturbation: annihilator detection, local orbit
parametrizations and quotient charts still have to be constructed for the common datum.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PolygonFredholm

/-- An isolated quotient value and a locally injective continuous chart on a level
make that level isolated in its ambient source. The level need not be a manifold. -/
theorem isolated_level_of_local_quotient_chart
    {S T Q : Type*} [TopologicalSpace S] [Zero S] [TopologicalSpace Q]
    (f : S → T) (c : {s : S // f s = f 0} → Q)
    (hc : ContinuousAt c ⟨0, rfl⟩) (hq : IsOpen ({c ⟨0, rfl⟩} : Set Q))
    (hinj : ∃ W ∈ 𝓝 (⟨0, rfl⟩ : {s : S // f s = f 0}), InjOn c W) :
    ∃ U ∈ 𝓝 (0 : S), ∀ s ∈ U, f s = f 0 → s = 0 := by
  obtain ⟨W, hW, hWinj⟩ := hinj
  have hzero : ∀ᶠ s : {s : S // f s = f 0} in 𝓝 ⟨0, rfl⟩, s.val = 0 := by
    filter_upwards [hW, hc.tendsto.eventually (hq.mem_nhds (mem_singleton _))]
      with s hs hc
    exact congrArg Subtype.val (hWinj hs (mem_of_mem_nhds hW) (mem_singleton_iff.1 hc))
  rw [nhds_subtype_eq_comap] at hzero
  obtain ⟨U, hU, hsub⟩ := Filter.mem_comap.1 hzero
  exact ⟨U, hU, fun s hs hlevel ↦ hsub (show (⟨s, hlevel⟩ : {s // f s = f 0}) ∈
    Subtype.val ⁻¹' U from hs)⟩

end JainFirst.PolygonFredholm

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {D : FloerGeometry (form := form) L}
  {n : ℕ} {X : Fin (n + 1) → O} {A : BanachOperatorChart D X}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- The strip regularity annihilator criterion applies to the identical pinned
derivative once its range is closed by the Fredholm theorem. -/
theorem BanachOperatorChart.surjective_of_annihilator
    (A : BanachOperatorChart D X) (hFred : (BanachOperatorChart.linearization D A).IsFredholm)
    (hann : ∀ ℓ : A.target →L[ℝ] ℝ,
      (∀ b, ℓ (BanachOperatorChart.linearization D A b) = 0) → ℓ = 0) :
    Surjective (BanachOperatorChart.linearization D A) := by
  have hs := UREG.surjective_coprod_of_annihilator
    (B := (0 : ℝ →L[ℝ] A.target)) hFred (fun ℓ hb _ ↦ hann ℓ hb)
  intro y
  obtain ⟨b, hb⟩ := hs y
  exact ⟨b.1, by simpa using hb⟩

/-- Differentiating a local nonlinear orbit kills its tangent directions. The orbit
is required only near the centre and may be nonlinear in the Banach coordinates. -/
theorem OperatorOrbitSlice.orbitDirectionsKilled_of_parametrization
    (S : OperatorOrbitSlice A) {u : D.Configurations X x z}
    (hreal : OperatorChart.Realizes D A.chart u)
    (ρ : (Fin 3 → ℝ) → A.source) (hρ0 : ρ 0 = 0)
    (hρ : HasFDerivAt ρ
      (S.coordinates.symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ S.source (Fin 3 → ℝ))) 0)
    (hinvariant : (A.chart.nonlinear ∘ ρ) =ᶠ[𝓝 0] fun _ ↦ A.chart.nonlinear 0) :
    S.OrbitDirectionsKilled := by
  have hf : HasFDerivAt A.chart.nonlinear (BanachOperatorChart.linearization D A) (ρ 0) := by
    rw [hρ0]
    exact hreal.hasStrictFDerivAt.hasFDerivAt
  have hd := hf.comp 0 hρ
  have hz : HasFDerivAt (A.chart.nonlinear ∘ ρ)
      (0 : (Fin 3 → ℝ) →L[ℝ] A.target) 0 :=
    (hasFDerivAt_const (A.chart.nonlinear 0) (0 : Fin 3 → ℝ)).congr_of_eventuallyEq
      hinvariant
  simpa only [OperatorOrbitSlice.OrbitDirectionsKilled, ContinuousLinearMap.comp_assoc]
    using hd.unique hz

/-- A continuous locally injective chart into D's actual moduli quotient proves
slice isolation at an isolated orbit. Its values retain the integral polygon class. -/
theorem OperatorOrbitSlice.isolatedLevel_of_moduli_chart
    (S : OperatorOrbitSlice A) (u : D.Configurations X x z)
    (c : {s : S.source // S.nonlinear s = S.nonlinear 0} → D.Configurations X x z)
    (hc0 : c ⟨0, rfl⟩ = u) (hc : ContinuousAt c ⟨0, rfl⟩)
    (hq : IsOpen ({Quotient.mk (D.configurationSetoid X x z) u} :
      Set (Quotient (D.configurationSetoid X x z))))
    (hinj : ∃ W ∈ 𝓝 (⟨0, rfl⟩ : {s // S.nonlinear s = S.nonlinear 0}),
      InjOn (fun s ↦ Quotient.mk (D.configurationSetoid X x z) (c s)) W) :
    S.IsolatedLevel := by
  apply PolygonFredholm.isolated_level_of_local_quotient_chart S.nonlinear
    (fun s ↦ Quotient.mk (D.configurationSetoid X x z) (c s))
  · exact (continuous_quotient_mk' (s := D.configurationSetoid X x z)).continuousAt.comp hc
  · simpa only [hc0] using hq
  · exact hinj

/-- Local orbit parametrizations and moduli charts reduce regular orbit slices to
the common-datum annihilator condition. These are geometric hypotheses, with no index
or kernel-dimension assertion among them. -/
theorem regularOrbitSlices_of_local_charts
    (P : EndWeightData D) (A : AnalyticDataPinned D) (C : PinnedCappingData D A)
    (S : PinnedOrbitSliceData D A) (hreal : PinnedNormRealization D P A)
    (hC : PinnedCappingComparison D A C)
    (hann : ∀ n X x z (q : Quotient (D.configurationSetoid X x z)), IsOpen {q} →
      ∀ u : D.Configurations X x z, Quotient.mk (D.configurationSetoid X x z) u = q →
      ∀ ℓ : (A (n + 1) X x z u).underlying.target →L[ℝ] ℝ,
        (∀ b, ℓ (BanachOperatorChart.linearization D (A (n + 1) X x z u).underlying b) = 0) →
          ℓ = 0)
    (horbit : ∀ n X x z (q : Quotient (D.configurationSetoid X x z)), IsOpen {q} →
      ∀ u : D.Configurations X x z, Quotient.mk (D.configurationSetoid X x z) u = q →
      ∃ ρ : (Fin 3 → ℝ) → (A (n + 1) X x z u).underlying.source,
        ρ 0 = 0 ∧ HasFDerivAt ρ
          ((S n X x z u).coordinates.symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.inr ℝ (S n X x z u).source (Fin 3 → ℝ))) 0 ∧
        ((A (n + 1) X x z u).underlying.chart.nonlinear ∘ ρ) =ᶠ[𝓝 0]
          fun _ ↦ (A (n + 1) X x z u).underlying.chart.nonlinear 0)
    (hslice : ∀ n X x z (q : Quotient (D.configurationSetoid X x z)), IsOpen {q} →
      ∀ u : D.Configurations X x z, Quotient.mk (D.configurationSetoid X x z) u = q →
      ∃ c : {s : (S n X x z u).source //
          (S n X x z u).nonlinear s = (S n X x z u).nonlinear 0} →
            D.Configurations X x z,
        c ⟨0, rfl⟩ = u ∧ ContinuousAt c ⟨0, rfl⟩ ∧
        ∃ W ∈ 𝓝 (⟨0, rfl⟩ : {s : (S n X x z u).source //
          (S n X x z u).nonlinear s = (S n X x z u).nonlinear 0}),
          InjOn (fun s ↦ Quotient.mk (D.configurationSetoid X x z) (c s)) W) :
    RegularOrbitSlices D A S := by
  unfold RegularOrbitSlices FloerGeometry.Moduli
  intro n X x z q hq u hu
  have hFred := (pinned_linearization_isFredholm_index D A C hC n X x z u).1
  obtain ⟨ρ, hρ0, hρ, hinv⟩ := horbit n X x z q hq u hu
  obtain ⟨c, hc0, hc, hinj⟩ := hslice n X x z q hq u hu
  refine ⟨(A (n + 1) X x z u).underlying.surjective_of_annihilator hFred
    (hann n X x z q hq u hu), ?_, ?_⟩
  · exact (S n X x z u).orbitDirectionsKilled_of_parametrization
      (hreal.2 n X x z u).1 ρ hρ0 hρ hinv
  · apply (S n X x z u).isolatedLevel_of_moduli_chart u c hc0 hc _ hinj
    simpa only [hu] using hq

end JainFirst.Floer.V4
