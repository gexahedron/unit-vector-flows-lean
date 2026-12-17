module

public import JainFirst.StripTwoEndLocalAction
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all JainFirst.Floer.Strip
import all JainFirst.StripEndEnergy

/-! A Hamiltonian strip confined to one exact corner chart has zero energy. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} (hform : form.IsSymplectic)
  {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
  (u : Strip P input output)

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "Hᵥ" => 𝓘(ℝ, V)
local notation "v" => stripMap (chordFlowStraightenedMap hform.isNondegenerate u)

/-- If the actual straightened image lies in one simultaneous Darboux chart,
vanishing of the two end jets in that chart forces zero original Floer energy.
The compatible structure may vary outside the images of the two tails. -/
theorem chordFlowStrip_energy_eq_zero_of_closedDarboux_image
    (ψ : PartialDiffeomorph I Hᵥ M V ∞) (σ : SymplecticForm V)
    (Q₀ Q₁ : Submodule ℝ V)
    (himage : MapsTo v S ψ.source)
    (h₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (h₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) Q₁)
    (hQ₀ : σ.IsIsotropic Q₀) (hQ₁ : σ.IsIsotropic Q₁)
    (hψ : ∀ y ∈ ψ.source, ∀ a b : TangentSpace I y,
      form.eval₂ y a b = σ (mfderiv I Hᵥ ψ y a) (mfderiv I Hᵥ ψ y b))
    (hends : ∀ (out : Bool) (ε : ℝ), 0 < ε →
      ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
        ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ < ε) :
    u.energy = 0 := by
  let w := ψ ∘ v
  have hS : S = closedStrip := by
    ext z
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hv : ContMDiffOn Hₛ I ∞ v S := by
    rw [hS]
    exact chordFlowStraightenedMap_smooth hform.isNondegenerate u
  have hw : ContDiffOn ℝ 2 w S :=
    (contMDiffOn_iff_contDiffOn.1 (ψ.contMDiffOn.comp hv himage)).of_le (by simp)
  have hw₀ (s : ℝ) : w (s, 0) ∈ Q₀ := by
    have hz : (s, (0 : ℝ)) ∈ S := ⟨mem_univ _, left_mem_Icc.mpr zero_le_one⟩
    have hq := chordFlowStraightenedMap_atLower hform.isNondegenerate u (stripParameter s)
    have htime : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
    exact (h₀.mapsTo ⟨himage hz, by simpa only [stripMap, htime] using hq⟩).2
  have hw₁ (s : ℝ) : w (s, 1) ∈ Q₁ := by
    have hz : (s, (1 : ℝ)) ∈ S := ⟨mem_univ _, right_mem_Icc.mpr zero_le_one⟩
    have hq := chordFlowStraightenedMap_atUpper hform.isNondegenerate u (stripParameter s)
    have htime : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
    exact (h₁.mapsTo ⟨himage hz, by simpa only [stripMap, htime] using hq⟩).2
  have hdensity (z : ℝ × ℝ) (hz : z ∈ openStrip) :
      stripAreaDensity σ w z = stripDensity P u.map z := by
    have hzS : z ∈ S := ⟨mem_univ _, Ioo_subset_Icc_self hz⟩
    have hn : S ∈ 𝓝 z := prod_mem_nhds univ_mem (Icc_mem_nhds hz.1 hz.2)
    have hv' := (hv.contMDiffAt hn).mdifferentiableAt (by simp)
    have hψ' := ψ.mdifferentiableAt (by simp) (himage hzS)
    have hcomp := mfderiv_comp z hψ' hv'
    rw [mfderiv_eq_fderiv] at hcomp
    have hw' (a : ℝ × ℝ) : fderiv ℝ w z a =
        mfderiv I Hᵥ ψ (v z) (mfderiv Hₛ I v z a) :=
      DFunLike.congr_fun hcomp a
    rw [stripAreaDensity, hw', hw']
    exact (hψ _ (himage hzS) _ _).symm.trans (chordFlowStraightenedMap_density P hform u hz)
  have harea : IntegrableOn (stripAreaDensity σ w) openStrip := by
    apply u.finiteEnergy.congr
    exact ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      (fun z hz ↦ (hdensity z hz).symm)
  have hs₀ : S₀ = openStrip := by
    ext z
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hzero := StripCompactness.integral_stripAreaDensity_eq_zero_of_twoEndJets hw hQ₀ hQ₁
    hw₀ hw₁ (hs₀.symm ▸ harea) hends
  rw [hs₀] at hzero
  change (∫ z in openStrip, stripDensity P u.map z) = 0
  rw [← hzero]
  exact setIntegral_congr_fun (isOpen_Ioo.preimage continuous_snd).measurableSet
    (fun z hz ↦ (hdensity z hz).symm)

end JainFirst.Floer.V4
