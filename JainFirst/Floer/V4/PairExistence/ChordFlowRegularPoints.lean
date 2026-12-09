module

public import JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
public import JainFirst.StripCompactnessHamiltonianEnergy
import all JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Floer.Strip
import all TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Actual free regular points on Hamiltonian strips in the product of spheres. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (D : Type) [Fintype D]

local notation "M" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "e₁" => ((1, 0) : ℝ × ℝ)
local notation "e₂" => ((0, 1) : ℝ × ℝ)

variable {P : StripData (I := sphereProductModel D) (sphereProductForm D)}
  {L₀ L₁ : Set (D → UnitSphere)} {input output : HamiltonianChord P L₀ L₁}
  (u : Strip P input output)

local notation "v" => stripMap (chordFlowStraightenedMap
  (SmoothTwoForm.IsSymplectic.isNondegenerate hσ) u)
local notation "Reg" => intrinsicStripRegularPoints (I := Iₛ) v
  (output.val chordStart) (input.val chordStart)

private theorem chordFlowStraightened_horizontal_ne_zero (hu : u.Nonstationary) :
    ∃ z ∈ openStrip, mfderiv Hₛ Iₛ v z e₁ ≠ 0 := by
  by_contra! h
  apply u.not_nonstationary_of_energy_eq_zero _ hu
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  have hd := (chordFlowStraightenedMap_derivatives (hσ).isNondegenerate u hz).1
  rw [h z hz, map_zero] at hd
  rw [u.density_eq_tame_square hz, ← hd]
  exact SmoothBundleForm.eval₂_zero_left _ _ _

/-- The zero-Hamiltonian equation of the exact moving frame has an open dense
regular set for every actual nonstationary Hamiltonian strip. -/
theorem chordFlowStraightened_regularPoints_open_dense (hu : u.Nonstationary) :
    IsOpen Reg ∧ openStrip ⊆ closure Reg := by
  let i := sphereProductInclusion D
  let r := sphereProductNormalize D
  let A := D → Vec3
  let H := PiLp 2 (fun _ : D ↦ Vec3)
  let e : H ≃ₗ[ℝ] A := WithLp.linearEquiv 2 ℝ A
  let auxForm : SymplecticForm (A × A) := (stdSymplecticForm (V := H)).transport (e.prodCongr e)
  let J := chordFlowPulledFamily P (hσ).isNondegenerate
  have hh : ContMDiffOn Hₛ Iₛ 2 v S₀ :=
    ((chordFlowStraightenedMap_smooth (hσ).isNondegenerate u).mono
      (show S₀ ⊆ closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz.2)).of_le (by simp)
  have hlim₀ := chordFlowStraightened_tendsto_end hσ u true
  have hlim₁ := chordFlowStraightened_tendsto_end hσ u false
  have hCR (z : ℝ × ℝ) (hz : z ∈ S₀) :
      mfderiv Hₛ Iₛ v z e₁ + J.tangentEndomorphism (z.2, v z) (mfderiv Hₛ Iₛ v z e₂) = 0 := by
    rw [chordFlowPulledFamily_apply]
    exact chordFlowStraightenedMap_equation (hσ).isNondegenerate u hz.2
  have hreg := intrinsicStripRegularPoints_open_dense i r J auxForm (sphereProductAmbientOpen D).isOpen
    (sphereProductInclusion_contMDiff D) (contMDiffOn_sphereProductNormalize D)
    (fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x)
    (sphereProductNormalize_inclusion D) hh hlim₀ hlim₁ hCR
    (by
      obtain ⟨z, hz, hne⟩ := chordFlowStraightened_horizontal_ne_zero D u hu
      exact ⟨z, ⟨mem_univ _, hz⟩, hne⟩)
  exact ⟨hreg.1, fun z hz ↦ hreg.2 ⟨mem_univ z.1, hz⟩⟩

/-- An actual nonstationary strip that leaves a frozen closed set has a
nonempty open free region. At every point, compatible variations see a
nonzero true transverse derivative and have a localized time-target preimage. -/
theorem exists_chordFlowStraightened_freeRegularRegion (hu : u.Nonstationary)
    {U : Set M} (hU : IsClosed U) (hescape : ∃ z ∈ openStrip, v z ∉ U) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧
      ∀ z ∈ W, z ∈ openStrip ∧ v z ∉ U ∧ mfderiv Hₛ Iₛ v z e₂ ≠ 0 ∧
        (𝓝 (z.2, v z)).comap (fun w ↦ (w.2, v w)) ≤ 𝓝 z := by
  obtain ⟨hReg, hDense⟩ := chordFlowStraightened_regularPoints_open_dense D u hu
  let O := openStrip ∩ v ⁻¹' Uᶜ
  have hv : ContinuousOn v openStrip :=
    ((chordFlowStraightenedMap_smooth (hσ).isNondegenerate u).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)).continuousOn
  have hO : IsOpen O := hv.isOpen_inter_preimage (isOpen_Ioo.preimage continuous_snd)
    hU.isOpen_compl
  have hW : IsOpen (O ∩ Reg) := hO.inter hReg
  obtain ⟨z, hz, hzu⟩ := hescape
  obtain ⟨w, hw₀, hw₁⟩ := mem_closure_iff.1 (hDense hz) O hO ⟨hz, hzu⟩
  refine ⟨O ∩ Reg, hW, ⟨w, hw₀, hw₁⟩, ?_⟩
  intro z hz
  refine ⟨hz.1.1, hz.1.2, ?_, ?_⟩
  · intro hzero
    have h := chordFlowStraightenedMap_equation (hσ).isNondegenerate u hz.1.1
    dsimp only at h
    rw [hzero, map_zero] at h
    change mfderiv Hₛ Iₛ v z e₁ + (0 : TangentSpace Iₛ (v z)) = 0 at h
    have hreg := hz.2
    change z ∈ S₀ ∧ mfderiv Hₛ Iₛ v z e₁ ≠ 0 ∧ v z ≠ output.val chordStart ∧
      v z ≠ input.val chordStart ∧ ∀ s, v (s, z.2) = v z → s = z.1 at hreg
    exact hreg.2.1 ((add_zero _).symm.trans h)
  · exact comap_nhds_intrinsicStripRegularPoints
      (hv.mono (show S₀ ⊆ openStrip from fun _ h ↦ h.2))
      (chordFlowStraightened_tendsto_end hσ u true)
      (chordFlowStraightened_tendsto_end hσ u false) hz.2

end JainFirst.Floer.V4
