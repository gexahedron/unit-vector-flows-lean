module

public import JainFirst.NativeInterface.PolygonBodyWeightPullback

/-! Exact coefficient localization on physical polygon body patches. The
model read map carries the body cutoff times the selected partition function. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.PolygonBodyLocalization

open Floer Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => (ℝ × ℝ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ} {d : Domain n} {κ : ℝ}

local notation "Coeff" => (Point → V →L[ℝ] V)

private theorem bodyWeight_active {K : Set ℂ} {β ρ : ℂ → ℝ}
    (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K) :
    ∀ z ∈ d.surface, β z * ρ z ≠ 0 → z ∈ K ∩ tsupport ρ :=
  fun z hz h ↦ ⟨hβK z hz (mul_ne_zero_iff.mp h).1,
    subset_tsupport ρ (mul_ne_zero_iff.mp h).2⟩

/-- The coefficients on a genuine labelled half-disc preserve the actual
lower trace, intertwine the two principal fields, and compose to the
original physical weight on the whole punctured patch. -/
theorem BoundaryPatch.exists_compactFrameCoefficients {i : Fin (n+1)}
    (P : BoundaryPatch d i) (L : Bool → ℝ → Submodule ℝ V) (J : ℂ → V →L[ℝ] V)
    (F : StripTransverseLocalFrame L (fun q ↦ J (P.chart q)) κ)
    (hF : F.region ⊆ P.modelWindow) {K U : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ d.surface) (hU : closure U ⊆ P.physicalWindow)
    (hInv : MapsTo P.inverse (closure U) F.region) {β ρ : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β d.surface)
    (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K)
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ∃ (A B : Coeff) (η : Point → ℝ),
      ContDiffOn ℝ ∞ A closedStrip ∧ tsupport A ⊆ P.modelWindow ∧
      (∀ q ∈ P.modelSurface, ∀ v, F.model.principal 0 (A q v) = A q (J (P.chart q) v)) ∧
      (∀ s, (s,0) ∈ P.modelWindow → MapsTo (A (s,0)) (L false s) (F.model.planes false s)) ∧
      ContDiffOn ℝ ∞ B closedStrip ∧ tsupport B ⊆ P.modelWindow ∧
      (∀ q ∈ P.modelSurface, ∀ v, J (P.chart q) (B q v) = B q (F.model.principal 0 v)) ∧
      (∀ s, (s,0) ∈ P.modelWindow → MapsTo (B (s,0)) (F.model.planes false s) (L false s)) ∧
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ P.modelWindow ∧
      (∀ q ∈ tsupport A, η =ᶠ[𝓝 q] fun _ ↦ 1) ∧
      (∀ z ∈ P.physicalWindow ∩ d.surface, ∀ v,
        B (P.inverse z) (A (P.inverse z) v) = (β z * ρ z) • v) ∧
      HasCompactSupport A ∧ HasCompactSupport B ∧ HasCompactSupport η := by
  have hKU : K ∩ tsupport ρ ⊆ P.chart '' (F.region ∩ closedStrip) := by
    intro z hz
    have hzU : z ∈ closure U := subset_closure (hρU hz.2)
    have hzS : z ∈ d.surface := hKS hz.1
    have hq := P.inverse_mapsTo_surface (show z ∈ P.physicalWindow ∩ d.surface from ⟨hU hzU,hzS⟩)
    exact ⟨P.inverse z,⟨hInv hzU,hq.2⟩,P.chart_inverse hzS⟩
  obtain ⟨χ,hχ,hχc,hχF,hχEq⟩ := P.exists_modelWeight_of_compact F.regionOpen hF
    (hK.inter_right (isClosed_tsupport ρ)) hKU (hβ.mul hρ.contDiffOn) (bodyWeight_active hβK)
  obtain ⟨C⟩ := F.nonempty_compactCutoff hχc hχF
  refine ⟨C.read,C.write,C.guard,C.read_contDiffOn hχ,C.read_tsupport_subset.trans hF,
    ?_,?_,C.write_contDiffOn,C.write_tsupport_subset.trans hF,?_,?_,
    C.guardSmooth,C.guardSupport.trans hF,fun q hq ↦ C.guard_one_near_read hq,?_,
    C.read_compactSupport,C.write_compactSupport,C.guardCompact⟩
  · intro q hq v
    simpa only [StripTransverseModel.principal] using C.read_intertwines hq.2 v
  · intro s _
    simpa only [StripTransverseModel.planes_false] using (C.read_preserves_trace s).1
  · intro q hq v
    simpa only [StripTransverseModel.principal] using C.write_intertwines hq.2 v
  · intro s _
    simpa only [StripTransverseModel.planes_false] using (C.write_preserves_trace s).1
  · intro z hz v
    have hq := P.inverse_mapsTo_surface hz
    rw [C.write_read hq.2, hχEq hq, Function.comp_apply, P.chart_inverse hz.2]

/-- The interior affine patch carries the same physical scalar product,
with both model coefficients smooth on the ambient model plane. -/
theorem InteriorPatch.exists_compactFrameCoefficients (d : Domain n) (P : InteriorPatch)
    (L : Bool → ℝ → Submodule ℝ V) (J : ℂ → V →L[ℝ] V)
    (F : StripTransverseLocalFrame L (fun q ↦ J (P.chart q)) κ)
    (hF : F.region ⊆ P.model) {K U : Set ℂ} (hK : IsCompact K)
    (hInv : MapsTo P.chart.symm (closure U) F.region) {β ρ : ℂ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β d.surface)
    (hβK : ∀ z ∈ d.surface, β z ≠ 0 → z ∈ K)
    (hρ : ContDiff ℝ ∞ ρ) (hρU : tsupport ρ ⊆ U) :
    ∃ (A B : Coeff) (η : Point → ℝ),
      ContDiff ℝ ∞ A ∧ tsupport A ⊆ P.model ∧
      (∀ q ∈ P.model, ∀ v, F.model.principal 0 (A q v) = A q (J (P.chart q) v)) ∧
      ContDiff ℝ ∞ B ∧ tsupport B ⊆ P.model ∧
      (∀ z ∈ P.physical, ∀ v, J z (B (P.chart.symm z) v) =
        B (P.chart.symm z) (F.model.principal 0 v)) ∧
      ContDiff ℝ ∞ η ∧ tsupport η ⊆ P.model ∧
      (∀ q ∈ tsupport A, η =ᶠ[𝓝 q] fun _ ↦ 1) ∧
      (∀ z ∈ P.physical, ∀ v, B (P.chart.symm z) (A (P.chart.symm z) v) = (β z * ρ z) • v) ∧
      HasCompactSupport A ∧ HasCompactSupport B ∧ HasCompactSupport η := by
  have hKU : K ∩ tsupport ρ ⊆ P.chart '' F.region := by
    intro z hz
    exact ⟨P.chart.symm z,hInv (subset_closure (hρU hz.2)),P.chart.apply_symm_apply z⟩
  obtain ⟨χ,hχ,hχc,hχF,hχEq⟩ := P.exists_modelWeight_of_compact d F.regionOpen hF
    (hK.inter_right (isClosed_tsupport ρ)) hKU (hβ.mul hρ.contDiffOn) (bodyWeight_active hβK)
  obtain ⟨C⟩ := F.nonempty_compactCutoff hχc hχF
  have hModelStrip : P.model ⊆ closedStrip := fun _ hq ↦ Ioo_subset_Icc_self (P.model_subset_openStrip hq)
  have hFStrip := hF.trans hModelStrip
  have hInverseModel (z : ℂ) (hz : z ∈ P.physical) : P.chart.symm z ∈ P.model := by
    change P.chart (P.chart.symm z) ∈ P.physical
    rwa [P.chart.apply_symm_apply]
  refine ⟨C.read,C.write,C.guard,C.read_contDiff hFStrip hχ,C.read_tsupport_subset.trans hF,
    ?_,C.write_contDiff hFStrip,C.write_tsupport_subset.trans hF,?_,
    C.guardSmooth,C.guardSupport.trans hF,fun q hq ↦ C.guard_one_near_read hq,?_,
    C.read_compactSupport,C.write_compactSupport,C.guardCompact⟩
  · intro q hq v
    simpa only [StripTransverseModel.principal] using C.read_intertwines (hModelStrip hq) v
  · intro z hz v
    simpa only [StripTransverseModel.principal,P.chart.apply_symm_apply] using
      C.write_intertwines (hModelStrip (hInverseModel z hz)) v
  · intro z hz v
    have hq := hInverseModel z hz
    rw [C.write_read (hModelStrip hq), hχEq hq, Function.comp_apply, P.chart.apply_symm_apply]

end JainFirst.NativeInterface.PolygonBodyLocalization
