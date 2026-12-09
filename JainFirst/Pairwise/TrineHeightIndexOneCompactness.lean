module

public import JainFirst.Pairwise.TrineHeightIndexOneConcentration
public import JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Unrestricted compactness of actual index-one trine strips

The original full-index-one sequence has constant energy, no concentration
and one selected level. The actual compactified maps converge after
translation, and their original translation classes converge to the same
nonstationary index-one strip. No energy cutoff or index-additivity premise
is imposed.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- At one weight interval before the compatible datum, every sequence of
original full-index-one nonstationary strips with fixed ends has a
translated subsequence converging in the original strip topology. Its
unshifted quotient classes converge to an actual full-index-one strip, and
its complete original energy is retained. No energy bound is an input. -/
theorem exists_trineHeight_family_uniform_indexOne_native_compactness
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output),
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 1) →
        ∀ hu : ∀ n, (u n).Nonstationary,
        ∃ (σ : ℕ → ℕ) (c : ℕ → ℝ) (v : Strip D input output) (hv : v.Nonstationary)
          (T : StripProductTransport (trineSpatialIndexedMap v.map)),
          StrictMono σ ∧ v.energy = (u 0).energy ∧
          Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c n)) atTop (𝓝 v) ∧
          Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hu (σ n)⟩)
            atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) ∧
          Tendsto (fun n ↦ (u (σ n)).energy) atTop (𝓝 v.energy) ∧
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex v T δ 1 := by
  obtain ⟨κS, hκS, hSingle⟩ :=
    exists_trineHeight_family_uniform_indexOne_single_selected ε hε hπ
  obtain ⟨κP, hκP, hPhase⟩ := exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  obtain ⟨κR, hκR, hRelative⟩ := exists_trineHeight_family_uniform_relativeChain_energy_index ε hε hπ
  refine ⟨min κS (min κP κR), lt_min hκS (lt_min hκP hκR), ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u hOne hu
  have hδS := hδκ.trans_le (min_le_left _ _)
  have hδRest := hδκ.trans_le (min_le_right _ _)
  have hδP := hδRest.trans_le (min_le_left _ _)
  have hδR := hδRest.trans_le (min_le_right _ _)
  obtain ⟨χ, _, hExtract⟩ := hSingle D hH hRound δ hδ hδS hSelected
  obtain ⟨σ, c, p, hσ, hConstant, hZ, _, _, hE, hSmall⟩ := hExtract u hOne hu
  obtain ⟨τ, v, hv, hτ, hMap, hStrip, hQuotient⟩ :=
    exists_prescribedHeight_singleSelected_tendsto_quotient ε D hH hε hπ p
      (fun n ↦ (hConstant (σ n)).le) (fun n ↦ hu (σ n)) hZ hSmall
  have hEv : v.energy = (u 0).energy := by
    have he : v.energy = p.strip.energy := by simp only [Strip.energy, hMap]
    exact he.trans hE
  obtain ⟨T, hCert, _, index, hIndex, _⟩ := hPhase D hH hRound δ hδ hδP input output v
  obtain ⟨T₀, hCert₀, hIndex₀⟩ := hOne 0
  have hRel := hRelative D hH hRound δ hδ hδR input output (u 0) T₀ 1 hCert₀ hIndex₀
    0 (fun _ ↦ input) (fun _ ↦ output) (fun _ ↦ v) (fun _ ↦ T) (fun _ ↦ index)
    (fun _ ↦ hCert) (fun _ ↦ hIndex) rfl (fun i ↦ i.elim0) rfl
  have hMul : Real.pi * ((1 - index : ℤ) : ℝ) = 0 := by
    simpa [hEv] using hRel.symm
  have hCast : ((1 - index : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hMul).resolve_left Real.pi_ne_zero
  have hOneV : index = 1 := by
    have he : 1 - index = 0 := by exact_mod_cast hCast
    omega
  refine ⟨σ ∘ τ, c ∘ τ, v, hv, T, hσ.comp hτ, hEv, hStrip, hQuotient, ?_,
    hCert, hOneV ▸ hIndex⟩
  rw [hEv]
  simpa only [hConstant] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy))

end JainFirst.Pairwise.TrineAmbient
