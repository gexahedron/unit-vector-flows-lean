module

public import JainFirst.HamiltonianStripChartEnergy
public import JainFirst.StripFiniteEnergySliceAction
import all JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessEnergy
import all JainFirst.StripEndsc

/-! A finite-energy native strip confined to one simultaneous Darboux chart
has zero energy, with the original time-dependent Floer data. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (P : StripData form) (hω : form.IsSymplectic)
  {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- The original Floer energy vanishes in one compact simultaneous Darboux
chart. Only finite energy, compact confinement, and the actual transverse
trace planes are used to control the cuts. -/
theorem chordFlowStrip_energy_eq_zero_of_compactDarboux_image {n : ℕ}
    (u : Strip P input output)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    {Q₀ Q₁ : Submodule ℝ (BoundaryCoordinates n)} (hTrans : Disjoint Q₀ Q₁)
    (hQ₀ : (stripEndSymplecticForm n).IsIsotropic Q₀)
    (hQ₁ : (stripEndSymplecticForm n).IsIsotropic Q₁)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁)
    (hψ : ∀ y ∈ ψ.source, ∀ a b : TangentSpace I y,
      form.eval₂ y a b = stripEndSymplecticForm n
        (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y a) (mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ y b))
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKψ : K ⊆ ψ.target)
    (hImage : MapsTo (stripMap (chordFlowStraightenedStrip hω u).map) closedStrip ψ.source)
    (hValues : MapsTo (ψ ∘ stripMap (chordFlowStraightenedStrip hω u).map) closedStrip K) :
    u.energy = 0 := by
  let J₀ := boundaryStandardComplex n
  obtain ⟨γ,hGap⟩ := exists_isStripSpectralGap (J₀ := J₀) norm_boundaryStandardComplex hTrans
  obtain ⟨C,hC,hChart⟩ := exists_hamiltonianStrip_chart_energySq_le P hω ψ hK hKψ
  let v := stripMap (chordFlowStraightenedStrip hω u).map
  let w := ψ ∘ v
  have hS : S = closedStrip := by
    ext z
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨mem_univ _,h⟩⟩
  have hS₀ : Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1) = openStrip := by
    ext z
    exact ⟨fun h ↦ h.2,fun h ↦ ⟨mem_univ _,h⟩⟩
  have hμ : (volume : Measure (ℝ × ℝ)).restrict S = volume.restrict openStrip :=
    restrict_openStrip_eq_closedStrip.symm
  have hv : ContMDiffOn IR I ∞ v S := by
    rw [hS]
    exact (chordFlowStraightenedStrip hω u).smooth
  have hw : ContDiffOn ℝ 2 w S :=
    (ψ.contMDiffOn.comp hv (hImage.mono_left (le_of_eq hS))).contDiffOn.of_le (by simp)
  have hw₀ (s : ℝ) : w (s,0) ∈ Q₀ := by
    have hz : (s,(0 : ℝ)) ∈ closedStrip := ⟨le_rfl,zero_le_one⟩
    have ht : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
    have h := (chordFlowStraightenedStrip hω u).atLower (stripParameter s)
    exact (h₀.mapsTo ⟨hImage hz,by simpa only [v,stripMap,ht] using h⟩).2
  have hw₁ (s : ℝ) : w (s,1) ∈ Q₁ := by
    have hz : (s,(1 : ℝ)) ∈ closedStrip := ⟨zero_le_one,le_rfl⟩
    have ht : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
    have h := (chordFlowStraightenedStrip hω u).atUpper (stripParameter s)
    exact (h₁.mapsTo ⟨hImage hz,by simpa only [v,stripMap,ht] using h⟩).2
  have hdensity (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      stripAreaDensity (stripEndSymplecticForm n) w z = stripDensity P u.map z := by
    have hzS : z ∈ S := ⟨mem_univ _,Ioo_subset_Icc_self hz⟩
    have hn : S ∈ 𝓝 z := prod_mem_nhds univ_mem (Icc_mem_nhds hz.1 hz.2)
    have hv' := (hv.contMDiffAt hn).mdifferentiableAt (by simp)
    have hψ' := ψ.mdifferentiableAt (by simp) (hImage (hS ▸ hzS))
    have hcomp := mfderiv_comp z hψ' hv'
    rw [mfderiv_eq_fderiv] at hcomp
    have hw' (a : ℝ × ℝ) : fderiv ℝ w z a =
        mfderiv I 𝓘(ℝ, BoundaryCoordinates n) ψ (v z) (mfderiv IR I v z a) :=
      DFunLike.congr_fun hcomp a
    rw [stripAreaDensity,hw',hw']
    exact (hψ _ (hImage (hS ▸ hzS)) _ _).symm.trans (chordFlowStraightenedMap_density P hω u hz)
  have harea : IntegrableOn (stripAreaDensity (stripEndSymplecticForm n) w) openStrip :=
    u.finiteEnergy.congr (ae_restrict_of_forall_mem isOpen_openStrip.measurableSet
      (fun z hz ↦ (hdensity z hz).symm))
  have hFit : IntegrableOn (stripDensity P u.map) S := by
    rw [IntegrableOn,hμ]
    exact u.finiteEnergy
  have hNonneg : 0 ≤ᵐ[volume.restrict S] stripDensity P u.map := by
    rw [hμ]
    exact ae_restrict_of_forall_mem isOpen_openStrip.measurableSet (fun z hz ↦ u.density_nonneg hz)
  have hBound (a b : ℝ) (_hab : a < b) :
      (∫ z in Icc a b ×ˢ T, ‖fderivWithin ℝ w (Icc a b ×ˢ T) z‖ ^ 2) ≤ C * u.energy := by
    have hSub : Icc a b ×ˢ T ⊆ closedStrip := fun _ hz ↦ hz.2
    have hArea : (∫ z in Icc a b ×ˢ T, stripDensity P u.map z) ≤ u.energy := by
      change _ ≤ ∫ z in openStrip, stripDensity P u.map z
      rw [← hμ]
      exact setIntegral_mono_set hFit hNonneg (Eventually.of_forall fun _ hz ↦ ⟨mem_univ _,hz.2⟩)
    exact ((hChart u a b (hImage.mono_left hSub) (hValues.mono_left hSub)).2).trans
      (mul_le_mul_of_nonneg_left hArea hC.le)
  have hzero := integral_stripAreaDensity_eq_zero_of_finite_chart_jet
    (J₀ := J₀) norm_boundaryStandardComplex stripEndSymplecticForm_eq_neg_inner hGap
    hw hQ₀ hQ₁ hw₀ hw₁ (hS₀.symm ▸ harea)
    (fun z hz ↦ by rw [hdensity z (hS₀ ▸ hz)]; exact u.density_nonneg (hS₀ ▸ hz)) hBound
  rw [hS₀] at hzero
  change (∫ z in openStrip, stripDensity P u.map z) = 0
  rw [← hzero]
  exact setIntegral_congr_fun isOpen_openStrip.measurableSet (fun z hz ↦ (hdensity z hz).symm)

end JainFirst.Floer.V4
