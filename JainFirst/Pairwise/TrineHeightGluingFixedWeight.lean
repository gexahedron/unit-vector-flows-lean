module

public import JainFirst.Pairwise.TrineSpatialGluingFixedWeight
public import JainFirst.Pairwise.TrineHeightGluingIsolatedPair
import all JainFirst.NativeInterface.V2.Application

/-!
# Fixed-weight component inverses for the original isolated pair

The original quotient representatives, energies, physical component
charts, phases, and splice tubes are retained. The directional radius is
the original regularity weight on both components. The only restriction
on that weight is a single interval chosen before the compatible datum.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "Target" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The original isolated pair admits physical splice data whose two
directional inverse families extend to the original accepted weight.
The regularity weight is never decreased after either representative,
transport, chart, phase, or physical splice has been chosen. -/
theorem exists_trineHeight_family_uniform_isolatedPairSplice_fixedWeight
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set Target, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input middle output : HamiltonianChord D globalTrine globalEquators)
        (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
        ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ),
          L.directional_radius = δ ∧ R.directional_radius = δ ∧
          Nonempty (TrineHeightIsolatedPairSplice L R) := by
  obtain ⟨κ₀, hκ₀, hPair⟩ := exists_trineHeight_family_uniform_isolatedPairSplice ε hε hπ
  obtain ⟨κ₁, hκ₁, hFixed⟩ :=
    exists_trineSpatial_heightFamily_fixedWeight_directional_rightInverse ε hε hπ
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁,
    fun D hH hRound δ hδ hδκ hReg input middle output q₀ q₁ ↦ ?_⟩
  have hδκ₀ : δ < κ₀ := hδκ.trans_le (min_le_left _ _)
  have hδκ₁ : δ < κ₁ := hδκ.trans_le (min_le_right _ _)
  obtain ⟨L, R, ⟨S⟩⟩ :=
    hPair D hH hRound δ hδ hδκ₀ hReg input middle output q₀ q₁
  obtain ⟨rL⟩ := hReg middle output L.representative L.nonstationary
  obtain ⟨rR⟩ := hReg input middle R.representative R.nonstationary
  have hRegL := rL.regularity_of_nativeIndex L.transport hδ.le L.index_one
  have hRegR := rR.regularity_of_nativeIndex R.transport hδ.le R.index_one
  obtain ⟨ML, hML, hFL, hIL⟩ := hFixed D hH hRound middle output
    L.representative L.transport L.certified
  obtain ⟨MR, hMR, hFR, hIR⟩ := hFixed D hH hRound input middle
    R.representative R.transport R.certified
  have hML_eq : ML = L.coefficient := by
    apply Lp.ext
    filter_upwards [hML, L.coefficient_literal] with z hNew hOld
    apply ContinuousLinearMap.ext
    intro q
    exact (hNew q).trans (hOld q).symm
  have hMR_eq : MR = R.coefficient := by
    apply Lp.ext
    filter_upwards [hMR, R.coefficient_literal] with z hNew hOld
    apply ContinuousLinearMap.ext
    intro q
    exact (hNew q).trans (hOld q).symm
  rw [hML_eq] at hFL hIL
  rw [hMR_eq] at hFR hIR
  let L' : TrineHeightIsolatedGluingData q₀ δ := {
    L with
    directional_radius := δ
    directional_radius_pos := hδ
    directional_radius_le := le_rfl
    directional_inverse := fun a ha ↦
      ⟨hFL a (ha.trans_lt hδκ₁), hIL δ hδ hδκ₁ hRegL a ha⟩ }
  let R' : TrineHeightIsolatedGluingData q₁ δ := {
    R with
    directional_radius := δ
    directional_radius_pos := hδ
    directional_radius_le := le_rfl
    directional_inverse := fun a ha ↦
      ⟨hFR a (ha.trans_lt hδκ₁), hIR δ hδ hδκ₁ hRegR a ha⟩ }
  refine ⟨L', R', rfl, rfl, ⟨?_⟩⟩
  exact {
    chart := S.chart
    center_mem := S.center_mem
    centered := S.centered
    normalized := S.normalized
    planes := S.planes
    lower := S.lower
    upper := S.upper
    left_alignment := S.left_alignment
    right_alignment := S.right_alignment
    radius := S.radius
    radius_pos := S.radius_pos
    left_radius := S.left_radius
    right_radius := S.right_radius
    eventual_tube := S.eventual_tube }

end JainFirst.Pairwise.TrineAmbient
