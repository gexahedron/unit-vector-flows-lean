module

public import JainFirst.Pairwise.TrineHeightCrossCircleSymmetry
public import JainFirst.Pairwise.TrineHeightClosedChainIndex
public import JainFirst.Pairwise.TrineHeightSubdiscCompactness
public import JainFirst.Pairwise.NativeHeightFiniteVertex
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Whole isolated fibres between the two clean circles

The actual factor swap gives a reverse-end isolated strip with the same
energy. Their two original index-one representatives form a closed chain.
The constructed closed-chain index formula therefore fixes both energies
at `π`. Original subdisc compactness then gives finiteness of the entire
cross-circle isolated fibre, without a supplied energy bound.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- At one family-uniform weight, every original isolated cross-circle
strip has energy `π`, and every entire cross-circle isolated fibre is
finite. Actual all-nonstationary off-center regularity is the only
regularity hypothesis; the index and energy comparisons are constructed. -/
theorem exists_trineHeight_family_uniform_crossCircle_energy_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (_hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
        D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
          (mfderiv I₃ I₃ ambientAntipode p v) =
            -mfderiv I₃ I₃ ambientAntipode p
              (D.complexStructure.tangentEndomorphism (t, p) v))
      (_hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
        D.complexStructure.tangentEndomorphism (t, swapLast p)
          (mfderiv I₃ I₃ swapLast p v) =
            mfderiv I₃ I₃ swapLast p
              (D.complexStructure.tangentEndomorphism (t, p) v))
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      (∀ (other bit : Bool)
        (q : IsolatedStrip (prescribedHeightChord D ε hH other bit)
          (prescribedHeightChord D ε hH (!other) bit)), q.val.energy = Real.pi) ∧
      (∀ (other b c : Bool),
        Finite (IsolatedStrip (prescribedHeightChord D ε hH other b)
          (prescribedHeightChord D ε hH (!other) c))) := by
  classical
  obtain ⟨κE, hκE, hClosed⟩ :=
    exists_trineHeight_family_uniform_closedChain_energy_index ε hε hπ
  obtain ⟨κR, hκR, hRep⟩ :=
    exists_trineHeight_family_uniform_isolated_indexOne_representative ε hε hπ
  obtain ⟨κP, hκP, hParity⟩ :=
    exists_prescribedHeight_family_uniform_isolated_parity ε hε hπ
  obtain ⟨κO, hκO, hRegular⟩ :=
    exists_prescribedHeight_family_uniform_isolatedRegularity_of_offCenter ε hε hπ
  obtain ⟨κF, hκF, hFinite⟩ :=
    exists_trineHeight_family_uniform_subdisc_isolated_finite ε hε hπ
  refine ⟨min κE (min κR (min κP (min κO κF))),
    lt_min hκE (lt_min hκR (lt_min hκP (lt_min hκO hκF))),
    fun D hH hRound hρ hP δ hδ hδκ hSelected ↦ ?_⟩
  have hδE := hδκ.trans_le (min_le_left _ _)
  have hδRest := hδκ.trans_le (min_le_right _ _)
  have hδR := hδRest.trans_le (min_le_left _ _)
  have hδRest' := hδRest.trans_le (min_le_right _ _)
  have hδP := hδRest'.trans_le (min_le_left _ _)
  have hδRest'' := hδRest'.trans_le (min_le_right _ _)
  have hδO := hδRest''.trans_le (min_le_left _ _)
  have hδF := hδRest''.trans_le (min_le_right _ _)
  have hIsoRegular := hRegular D hH hRound δ hδ hδO
    (fun input output u hu _ ↦ hSelected input output u hu)
  have hOne := hRep D hH hRound δ hδ hδR hIsoRegular
  have hPar := hParity D hH hRound δ hδ hδP hIsoRegular
  have hSublevel := hFinite D hH hRound δ hδ hδF hSelected
  have hEnergy (other bit : Bool)
      (q : IsolatedStrip (prescribedHeightChord D ε hH other bit)
        (prescribedHeightChord D ε hH (!other) bit)) : q.val.energy = Real.pi := by
    let input := prescribedHeightChord D ε hH other bit
    let output := prescribedHeightChord D ε hH (!other) bit
    obtain ⟨r, hr⟩ := exists_trineHeight_crossCircle_reverse_isolated ε D hH hρ hP other bit q
    obtain ⟨u, hu, T, _, hEu, hTu, hIu⟩ := hOne input output q
    obtain ⟨v, hv, S, _, hEv, hSv, hIv⟩ := hOne output input r
    let inputs : Fin 2 → HamiltonianChord D globalTrine globalEquators :=
      Fin.cases input (fun _ ↦ output)
    let outputs : Fin 2 → HamiltonianChord D globalTrine globalEquators :=
      Fin.cases output (fun _ ↦ input)
    let energies : Fin 2 → ℝ := Fin.cases u.energy (fun _ ↦ v.energy)
    have hWitness (i : Fin 2) :
        ∃ (w : Strip D (inputs i) (outputs i))
          (T : StripProductTransport (trineSpatialIndexedMap w.map)),
          w.energy = energies i ∧
          (∀ j, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap w.map) j) (T.coords j).matrix) ∧
          TrineSpatialSectionHasIndex w T δ 1 := by
      fin_cases i
      · exact ⟨u, T, rfl, hTu, hIu⟩
      · exact ⟨v, S, rfl, hSv, hIv⟩
    choose w R hE hCert hIndex using hWitness
    have hSum := hClosed D hH hRound δ hδ hδE 1 inputs outputs w R (fun _ ↦ 1)
      hCert hIndex (by intro i; fin_cases i; rfl) rfl
    simp_rw [hE] at hSum
    rw [Fin.sum_univ_two] at hSum
    norm_num [energies] at hSum
    rw [hEu, hEv, hr] at hSum
    change q.val.energy + q.val.energy = Real.pi * 2 at hSum
    linarith
  refine ⟨hEnergy, fun other b c ↦ ?_⟩
  by_cases hbc : b = c
  · subst c
    have hFin := hSublevel (prescribedHeightChord D ε hH other b)
      (prescribedHeightChord D ε hH (!other) b) Real.pi (by linarith [Real.pi_pos])
    have hAll : {q : IsolatedStrip (prescribedHeightChord D ε hH other b)
        (prescribedHeightChord D ε hH (!other) b) | q.val.energy ≤ Real.pi} = Set.univ := by
      ext q
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact (hEnergy other b q).le
    rw [hAll] at hFin
    exact Set.finite_univ_iff.mp hFin
  · let : IsEmpty (IsolatedStrip (prescribedHeightChord D ε hH other b)
        (prescribedHeightChord D ε hH (!other) c)) :=
      ⟨fun q ↦ hbc (trineHeight_crossCircle_bits_eq_of_parity ε D hH hε hπ other b c
        (hPar _ _ q))⟩
    infer_instance

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- Exact energy and whole-fibre finiteness on the unchanged native count
carrier between different clean circles. -/
theorem exists_nativeHeight_family_uniform_crossCircle_energy_finite
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (_hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
        D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
          (mfderiv I₃ I₃ ambientAntipode p v) =
            -mfderiv I₃ I₃ ambientAntipode p
              (D.complexStructure.tangentEndomorphism (t, p) v))
      (_hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
        D.complexStructure.tangentEndomorphism (t, swapLast p)
          (mfderiv I₃ I₃ swapLast p v) =
            mfderiv I₃ I₃ swapLast p
              (D.complexStructure.tangentEndomorphism (t, p) v))
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      (∀ (other bit : Bool)
        (q : IsolatedStrip (nativeHeightFourChord ε D hH (other, bit))
          (nativeHeightFourChord ε D hH (!other, bit))), q.val.energy = Real.pi) ∧
      (∀ (other b c : Bool),
        Finite (IsolatedStrip (nativeHeightFourChord ε D hH (other, b))
          (nativeHeightFourChord ε D hH (!other, c)))) := by
  obtain ⟨κ, hκ, hAll⟩ :=
    exists_trineHeight_family_uniform_crossCircle_energy_finite ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound hρ hP δ hδ hδκ hSelected ↦ ?_⟩
  obtain ⟨hEnergy, hFinite⟩ := hAll D hH hRound hρ hP δ hδ hδκ hSelected
  constructor
  · intro other bit q
    let e := nativeLabelIsolatedHomeomorph
      (x := prescribedHeightChord D ε hH other bit)
      (y := prescribedHeightChord D ε hH (!other) bit)
    obtain ⟨r, hr⟩ := e.surjective q
    rw [← hr]
    change (nativeLabelModuli r.val).energy = Real.pi
    rw [nativeLabelModuli_energy]
    exact hEnergy other bit r
  · intro other b c
    let := hFinite other b c
    exact Finite.of_equiv
      (IsolatedStrip (prescribedHeightChord D ε hH other b)
        (prescribedHeightChord D ε hH (!other) c))
      (nativeLabelIsolatedHomeomorph
        (x := prescribedHeightChord D ε hH other b)
        (y := prescribedHeightChord D ε hH (!other) c)).toEquiv

end JainFirst.Pairwise.NativeTorusWeights
