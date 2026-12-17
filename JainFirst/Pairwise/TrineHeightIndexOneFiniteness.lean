module

public import JainFirst.Pairwise.TrineHeightIndexOneConvergence
public import JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Original isolated-fibre finiteness below the disc threshold

Actual finite-chain index additivity excludes breaking of index-one
sequences. Together with the original native quotient convergence and
index-one isolation, it makes the original isolated energy sublevels
finite for every bound below `2π`. No cutoff involving a chosen energy
gap occurs. Geometric index additivity remains an explicit hypothesis.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Point" => ℝ × ℝ
local notation "J₀" => triangleProductStructure

/-- At one family interval, actual off-center regularity and the genuine
finite-chain index identity imply finiteness of every original isolated
energy sublevel below the disc threshold. Neither a compactness nor a
finiteness premise is supplied. The index-additivity premise is explicit
and still requires its separate geometric proof. -/
theorem exists_trineHeight_family_uniform_subdisc_isolated_finite_of_index_additivity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κδ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κδ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators) (A : ℝ),
          A < 2 * Real.pi →
            {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  classical
  obtain ⟨κL, hκL, hLocal⟩ :=
    exists_trineHeight_family_uniform_isolated_of_actualIndex_one ε hε hπ
  obtain ⟨κF, hκF, hForward⟩ :=
    exists_prescribedHeight_family_uniform_spatialIndex_one_of_isolated ε hε hπ
  obtain ⟨κI, hκI, hRelative⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  obtain ⟨κC, hκC, hConstant⟩ :=
    exists_prescribedHeight_family_uniform_isolated_energy_eq ε hε hπ
  obtain ⟨κR, hκR, hRegular⟩ :=
    exists_prescribedHeight_family_uniform_isolatedRegularity_of_offCenter ε hε hπ
  obtain ⟨κK, hκK, hConvergence⟩ :=
    exists_trineHeight_family_uniform_indexOne_native_convergence_of_index_additivity ε hε hπ
  refine ⟨min (min κL (min κF (min κI (min κC κR)))) κK,
    lt_min (lt_min hκL (lt_min hκF (lt_min hκI (lt_min hκC hκR)))) hκK,
    fun D hH hRound δ hδ hδAll hSelected hAdd input output A hDisc ↦ ?_⟩
  have hδκ := hδAll.trans_le (min_le_left _ _)
  have hδK : δ < κK := hδAll.trans_le (min_le_right _ _)
  have hδL : δ < κL := hδκ.trans_le (min_le_left _ _)
  have hδRest := hδκ.trans_le (min_le_right _ _)
  have hδF : δ < κF := hδRest.trans_le (min_le_left _ _)
  have hδRest' := hδRest.trans_le (min_le_right _ _)
  have hδI : δ < κI := hδRest'.trans_le (min_le_left _ _)
  have hδRest'' := hδRest'.trans_le (min_le_right _ _)
  have hδC : δ < κC := hδRest''.trans_le (min_le_left _ _)
  have hδR : δ < κR := hδRest''.trans_le (min_le_right _ _)
  have hIsoRegular := hRegular D hH hRound δ hδ hδR
    (fun input output u hu _ ↦ hSelected input output u hu)
  have hEqual := hConstant D hH hRound δ hδ hδC hIsoRegular
  by_contra hInfinite
  let carrier : Set (IsolatedStrip input output) := {q | q.val.energy ≤ A}
  have hInfinite' : carrier.Infinite := hInfinite
  let f : ℕ ↪ carrier := Set.Infinite.natEmbedding carrier hInfinite'
  let rep (n : ℕ) : {u : Strip D input output // u.Nonstationary} :=
    Quotient.out (f n).val.val
  let u (n : ℕ) : Strip D input output := (rep n).val
  have hu (n : ℕ) : (u n).Nonstationary := (rep n).property
  have hPoint (n : ℕ) : stripPoint D input output ⟨u n, hu n⟩ = (f n).val.val :=
    Quotient.out_eq _
  have hEnergy (n : ℕ) : (u n).energy = (f n).val.val.energy := by
    change Floer.StripModuli.energy
      (Quotient.mk (stripTranslation input output) (rep n)) = (f n).val.val.energy
    exact congrArg Floer.StripModuli.energy (hPoint n)
  have hBound (n : ℕ) : (u n).energy ≤ A := by
    rw [hEnergy]
    exact (f n).property
  have hIsolated (n : ℕ) :
      IsOpen ({stripPoint D input output ⟨u n, hu n⟩} :
        Set (Floer.StripModuli input output)) := by
    rw [hPoint]
    exact (f n).val.property
  have hOne (n : ℕ) :
      ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
        TrineSpatialSectionHasIndex (u n) T δ 1 := by
    obtain ⟨T, hCert, hReg⟩ := hIsoRegular input output (u n) (hu n) (hIsolated n)
    obtain ⟨m, _, hm, _, _, _⟩ :=
      hRelative D hH hRound δ hδ hδI input output (u n) (u n) T T hCert hCert
    have hmOne := hForward D hH hRound δ hδ hδF input output (u n) (hu n)
      T hCert m hm hReg (hIsolated n)
    exact ⟨T, hCert, hmOne ▸ hm⟩
  obtain ⟨σ, _, v, hv, hσ, _, _, hQuotient, hConserved⟩ :=
    hConvergence D hH hRound δ hδ hδK hSelected hAdd u hBound hDisc hOne hu
  have hConstantEnergy (n : ℕ) : (u n).energy = (u 0).energy :=
    hEqual input output (u n) (u 0) (hu n) (hu 0) (hIsolated n) (hIsolated 0)
  have hEnergyLimit : v.energy = (u 0).energy :=
    tendsto_nhds_unique hConserved (by
      simpa only [hConstantEnergy] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (u 0).energy) atTop (𝓝 (u 0).energy)))
  have hSmoothU : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap (u 0).map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn (u 0).smooth
  have hSmoothV : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap v.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn v.smooth
  obtain ⟨T, hCertT⟩ :=
    exists_stripProductTransport_certified (trineSpatialIndexedMap (u 0).map) hSmoothU
  obtain ⟨S, hCertS⟩ :=
    exists_stripProductTransport_certified (trineSpatialIndexedMap v.map) hSmoothV
  obtain ⟨m, n, hm, hn, _, hRelativeEnergy⟩ :=
    hRelative D hH hRound δ hδ hδI input output (u 0) v T S hCertT hCertS
  obtain ⟨rU⟩ := hSelected input output (u 0) (hu 0)
  obtain ⟨rV⟩ := hSelected input output v hv
  have hmOne : m = 1 := hForward D hH hRound δ hδ hδF input output (u 0) (hu 0)
    T hCertT m hm (rU.regularity_of_nativeIndex T hδ.le hm) (hIsolated 0)
  have hmn : m = n := by
    have hMul : Real.pi * ((m - n : ℤ) : ℝ) = 0 := by
      simpa only [hEnergyLimit, sub_self] using hRelativeEnergy.symm
    have hCast : ((m - n : ℤ) : ℝ) = 0 :=
      (mul_eq_zero.mp hMul).resolve_left Real.pi_ne_zero
    have hDiff : m - n = 0 := by exact_mod_cast hCast
    exact sub_eq_zero.mp hDiff
  have hnOne : n = 1 := hmn.symm.trans hmOne
  have hIndexV : TrineSpatialSectionHasIndex v S δ 1 := by
    simpa only [hnOne] using hn
  have hIsolatedV := hLocal D hH hRound δ hδ hδL input output v hv S hCertS hIndexV rV
  have hEventually : ∀ᶠ n in atTop,
      (f (σ n)).val.val = stripPoint D input output ⟨v, hv⟩ := by
    filter_upwards [hQuotient.eventually (hIsolatedV.mem_nhds (mem_singleton _))] with n hn
    have hn' : stripPoint D input output ⟨u (σ n), hu (σ n)⟩ =
        stripPoint D input output ⟨v, hv⟩ := mem_singleton_iff.mp hn
    exact (hPoint (σ n)).symm.trans hn'
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  have he : f (σ N) = f (σ (N + 1)) :=
    Subtype.ext (Subtype.ext ((hN N le_rfl).trans (hN (N + 1) (Nat.le_succ N)).symm))
  exact (Nat.ne_of_lt (hσ (Nat.lt_succ_self N))) (f.injective he)

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- The subdisc finiteness conclusion holds on the unchanged native
count carrier, with its original energy, under the same explicit actual
finite-chain index-additivity condition. -/
theorem exists_nativeHeight_family_uniform_subdisc_isolated_finite_of_index_additivity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κδ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κδ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
        ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (A : ℝ),
          A < 2 * Real.pi →
            {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  obtain ⟨κδ, hκδ, hFinite⟩ :=
    exists_trineHeight_family_uniform_subdisc_isolated_finite_of_index_additivity ε hε hπ
  refine ⟨κδ, hκδ, fun D hH hRound δ hδ hδκ hSelected hAdd input output A hDisc ↦ ?_⟩
  apply nativeHeightIsolated_energy_sublevel_finite_of_global (A := A) _ input output
  exact fun x y ↦ hFinite D hH hRound δ hδ hδκ hSelected hAdd x y A hDisc

end JainFirst.Pairwise.NativeTorusWeights
