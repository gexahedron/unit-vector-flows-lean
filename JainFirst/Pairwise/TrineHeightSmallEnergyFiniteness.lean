module

public import JainFirst.Pairwise.TrineHeightIndexOneIsolation
public import JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy
public import JainFirst.Pairwise.TrineHeightLowEnergyConvergence
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Finite isolated fibres in the actual small-energy window

For one family interval of weights, regularity of all actual
nonstationary strips makes each isolated fibre finite below the disc
cost and twice any supplied positive strip-energy gap. The proof
uses the original quotient convergence and full energy conservation.
The limit has index one by the same-ended relative comparison, so its
original quotient singleton is open. No finiteness of the entire fibre
or bound on all index-one energies is asserted here.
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

/-- Choose the weight interval before the compatible datum. For every
supplied positive lower bound on all actual nonstationary strip energies,
the original isolated translation classes of energy at most `A` form a
finite set below `2π` and twice that same supplied bound. The energy gap
is universally quantified, so it cannot be shrunk in the conclusion. -/
theorem exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap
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
      ∀ κE > (0 : ℝ),
        (∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output), u.Nonstationary → κE ≤ u.energy) →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators) (A : ℝ),
          A < 2 * Real.pi → A < 2 * κE →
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
  refine ⟨min κL (min κF (min κI (min κC κR))),
    lt_min hκL (lt_min hκF (lt_min hκI (lt_min hκC hκR))),
    fun D hH hRound δ hδ hδκ hSelected κE hκE hGap input output A hDisc hTwice ↦ ?_⟩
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
  obtain ⟨σ, _, v, hv, hσ, _, _, hQuotient, hConserved⟩ :=
    prescribedHeight_smallEnergy_native_convergence_of_gap ε D hH hε hπ
      κE hκE hGap u hBound hDisc hTwice hu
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

/-- The unconditional positive gap supplies a fixed-datum instance of
the preceding theorem. The weight threshold still precedes the datum,
and the selected gap precedes all endpoints and energy bounds. -/
theorem exists_trineHeight_family_uniform_smallEnergy_isolated_finite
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
      ∃ κE > (0 : ℝ),
        (∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output), u.Nonstationary → κE ≤ u.energy) ∧
        ∀ (input output : HamiltonianChord D globalTrine globalEquators) (A : ℝ),
          A < 2 * Real.pi → A < 2 * κE →
            {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  obtain ⟨κδ, hκδ, hFinite⟩ :=
    exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap ε hε hπ
  refine ⟨κδ, hκδ, fun D hH hRound δ hδ hδκ hSelected ↦ ?_⟩
  obtain ⟨κE, hκE, hGap⟩ := exists_prescribedHeight_nonstationary_energy_gap ε D hH hε hπ
  exact ⟨κE, hκE, hGap, hFinite D hH hRound δ hδ hδκ hSelected κE hκE hGap⟩

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- The existing boundary relabelling takes the whole original energy
sublevel of the isolated carrier to the native count carrier. -/
theorem nativeHeightIsolated_energy_sublevel_finite_of_global
    {D : StripData trineProductForm} {A : ℝ}
    (hFinite : ∀ (input output : HamiltonianChord D globalTrine globalEquators),
      {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite)
    (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  obtain ⟨x, rfl⟩ := nativeLabelChordEquiv.surjective input
  obtain ⟨y, rfl⟩ := nativeLabelChordEquiv.surjective output
  let e := nativeLabelIsolatedHomeomorph (x := x) (y := y)
  have hImage : e '' {q : IsolatedStrip x y | q.val.energy ≤ A} =
      {q : IsolatedStrip (nativeLabelChord x) (nativeLabelChord y) | q.val.energy ≤ A} := by
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩
      change (nativeLabelModuli q'.val).energy ≤ A
      rwa [nativeLabelModuli_energy]
    · intro hq
      obtain ⟨q', rfl⟩ := e.surjective q
      refine ⟨q', ?_, rfl⟩
      change (nativeLabelModuli q'.val).energy ≤ A at hq
      rwa [nativeLabelModuli_energy] at hq
  have hFiniteImage := (hFinite x y).image e
  rw [hImage] at hFiniteImage
  exact hFiniteImage

/-- The same family interval gives finiteness of the original native
count carrier for every supplied positive native strip-energy gap.
The energy cutoff uses exactly that gap, with no shrinking. -/
theorem exists_nativeHeight_family_uniform_smallEnergy_isolated_finite_of_gap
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
      ∀ κE > (0 : ℝ),
        (∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true))
          (u : Strip D input output), u.Nonstationary → κE ≤ u.energy) →
        ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)) (A : ℝ),
          A < 2 * Real.pi → A < 2 * κE →
            {q : IsolatedStrip input output | q.val.energy ≤ A}.Finite := by
  obtain ⟨κδ, hκδ, hFinite⟩ :=
    exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap ε hε hπ
  refine ⟨κδ, hκδ, fun D hH hRound δ hδ hδκ hSelected κE hκE hGap input output A hDisc hTwice ↦ ?_⟩
  have hGapGlobal (x y : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D x y) (hu : u.Nonstationary) : κE ≤ u.energy :=
    hGap (nativeLabelChord x) (nativeLabelChord y) (nativeLabelStrip u) hu
  apply nativeHeightIsolated_energy_sublevel_finite_of_global (A := A) _ input output
  exact fun x y ↦ hFinite D hH hRound δ hδ hδκ hSelected κE hκE hGapGlobal
    x y A hDisc hTwice

end JainFirst.Pairwise.NativeTorusWeights
