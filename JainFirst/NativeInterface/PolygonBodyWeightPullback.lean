module

public import JainFirst.Native.StripAnalysis.CompactFrameCutoff
public import JainFirst.NativeInterface.PolygonBoundaryBodyPatch
public import JainFirst.NativeInterface.PolygonInteriorPatch

/-! The exact physical body weight in a compact model chart. The input is
smooth only on the punctured surface and may have arbitrary values elsewhere. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Point" => (ℝ × ℝ)

private theorem exists_supportedScalar {U M s K : Set Point} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {ζ : Point → ℝ}
    (hζ : ContDiffOn ℝ ∞ ζ (U ∩ s)) (hActive : ∀ q ∈ M, ζ q ≠ 0 → q ∈ K) :
    ∃ χ : Point → ℝ, ContDiffOn ℝ ∞ χ s ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ EqOn χ ζ M := by
  obtain ⟨θ,hθ,_,hOne,hθc,hθU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let χ : Point → ℝ := fun q ↦ θ q • ζ q
  have hSupp : tsupport χ ⊆ tsupport θ := tsupport_smul_subset_left θ ζ
  refine ⟨χ,contDiffOn_smul_of_tsupport_subset_open hU hθ.contDiffOn hθU hζ,
    hθc.of_isClosed_subset (isClosed_tsupport _) hSupp,hSupp.trans hθU,?_⟩
  intro q hq
  by_cases hq₀ : ζ q = 0
  · simp [χ,hq₀]
  have hqθ : θ q = 1 := (hOne q (hActive q hq hq₀)).self_of_nhds
  simp [χ,hqθ]

/-- Pull a weight into an actual labelled half-disc. The cutoff is smooth
on the closed strip, including its lower boundary. -/
theorem BoundaryPatch.exists_modelWeight_of_compact {n : ℕ} {d : Domain n}
    {i : Fin (n+1)} (P : BoundaryPatch d i) {U : Set Point} (hU : IsOpen U)
    (hUW : U ⊆ P.modelWindow) {K : Set ℂ} (hK : IsCompact K)
    (hKWindow : K ⊆ P.chart '' (U ∩ closedStrip))
    {α : ℂ → ℝ} (hα : ContDiffOn ℝ ∞ α d.surface)
    (hActive : ∀ z ∈ d.surface, α z ≠ 0 → z ∈ K) :
    ∃ χ : Point → ℝ, ContDiffOn ℝ ∞ χ closedStrip ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ EqOn χ (α ∘ P.chart) P.modelSurface := by
  have hMap : MapsTo P.chart (U ∩ closedStrip) d.surface :=
    fun _ hq ↦ P.chart_mapsTo_surface ⟨hUW hq.1,hq.2⟩
  have hKS : K ⊆ d.surface := fun z hz ↦ (mapsTo_iff_image_subset.mp hMap) (hKWindow hz)
  have hK' : IsCompact (P.inverse '' K) :=
    hK.image_of_continuousOn (fun _ hz ↦ (P.inverse_contDiffAt (hKS hz)).continuousAt.continuousWithinAt)
  have hK'U : P.inverse '' K ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,hq,rfl⟩ := hKWindow hz
    rw [P.inverse_chart hq.2.1]
    exact hq.1
  have hPull : ContDiffOn ℝ ∞ (α ∘ P.chart) (U ∩ closedStrip) :=
    hα.comp (fun _ hq ↦ (P.chart_contDiffAt (hUW hq.1)).contDiffWithinAt) hMap
  apply exists_supportedScalar hU hK' hK'U hPull
  intro q hq hqα
  exact ⟨P.chart q,hActive _ (P.chart_mapsTo_surface hq) hqα,P.inverse_chart hq.2.1⟩

/-- Pull a weight into an actual interior disc. The weighted model
coefficient has a globally smooth extension supported inside its chart. -/
theorem InteriorPatch.exists_modelWeight_of_compact {n : ℕ} (d : Domain n)
    (P : InteriorPatch) {U : Set Point} (hU : IsOpen U)
    (hUM : U ⊆ P.model) {K : Set ℂ} (hK : IsCompact K)
    (hKWindow : K ⊆ P.chart '' U)
    {α : ℂ → ℝ} (hα : ContDiffOn ℝ ∞ α d.surface)
    (hActive : ∀ z ∈ d.surface, α z ≠ 0 → z ∈ K) :
    ∃ χ : Point → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ EqOn χ (α ∘ P.chart) P.model := by
  have hModel : MapsTo P.chart P.model d.surface :=
    fun _ hq ↦ P.physicalClosure_subset_surface d (P.physical_subset_closure hq)
  have hK' : IsCompact (P.chart.symm '' K) := hK.image P.chart.symm.continuous
  have hK'U : P.chart.symm '' K ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨q,hq,rfl⟩ := hKWindow hz
    rw [P.chart.symm_apply_apply]
    exact hq
  have hPull : ContDiffOn ℝ ∞ (α ∘ P.chart) (U ∩ univ) :=
    hα.comp P.chart_contDiff.contDiffOn (fun _ hq ↦ hModel (hUM hq.1))
  obtain ⟨χ,hχ,hχc,hχU,hχEq⟩ := exists_supportedScalar (M := P.model) hU hK' hK'U hPull
    (fun q hq hqα ↦ ⟨P.chart q,hActive _ (hModel hq) hqα,P.chart.symm_apply_apply q⟩)
  exact ⟨χ,contDiffOn_univ.mp hχ,hχc,hχU,hχEq⟩

end JainFirst.NativeInterface.PolygonBodyLocalization
