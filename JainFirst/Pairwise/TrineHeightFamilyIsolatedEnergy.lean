module

public import JainFirst.Pairwise.TrineSpatialHeightFamilyIndex
public import JainFirst.Pairwise.TrineHeightOffCenterEnergy
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.Strip

/-!
# One weight for isolated energy throughout the compatible family

The four fixed end models and the uniform physical translation phase
choose all index and isolation thresholds before the complex structure.
Regularity selected at one sufficiently small weight therefore gives
one energy and one degree on every entire isolated endpoint fibre.
No change of weight after selecting the parameter is needed.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => triangleProductStructure

/-- Equal-ended isolated regular strips have one energy, uniformly before the datum. -/
theorem exists_prescribedHeight_family_uniform_isolated_energy_eq
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
    ∀ δ : ℝ, 0 < δ → δ < κ →
      TrineHeightIsolatedRegularity (D := D) δ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u v : Strip D input output) (hu : u.Nonstationary) (hv : v.Nonstationary),
        IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
        IsOpen ({stripPoint D input output ⟨v, hv⟩} : Set (Floer.StripModuli input output)) →
        u.energy = v.energy := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  obtain ⟨κ', hκ', hOne⟩ :=
    exists_prescribedHeight_family_uniform_spatialIndex_one_of_isolated ε hε hπ
  refine ⟨min κ κ', lt_min hκ hκ', fun D hH hRound δ hδ hδmin hRegular input output u v hu hv hisoU hisoV ↦ ?_⟩
  have hδκ : δ < κ := hδmin.trans_le (min_le_left _ _)
  have hδκ' : δ < κ' := hδmin.trans_le (min_le_right _ _)
  obtain ⟨T, hT, hRegU⟩ := hRegular input output u hu hisoU
  obtain ⟨S, hS, hRegV⟩ := hRegular input output v hv hisoV
  obtain ⟨m, n, hm, hn, _, hEnergy⟩ := hRelative D hH hRound δ hδ hδκ input output u v T S hT hS
  have hmOne := hOne D hH hRound δ hδ hδκ' input output u hu T hT m hm hRegU hisoU
  have hnOne := hOne D hH hRound δ hδ hδκ' input output v hv S hS n hn hRegV hisoV
  rw [hmOne, hnOne, sub_self, Int.cast_zero, mul_zero] at hEnergy
  exact sub_eq_zero.mp hEnergy

/-- Actual selected off-center regularity gives the centered regularity on this same weight. -/
theorem exists_prescribedHeight_family_uniform_isolatedRegularity_of_offCenter
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace Iₛ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
    ∀ δ : ℝ, 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output) (hu : u.Nonstationary),
        IsOpen ({stripPoint D input output ⟨u, hu⟩} : Set (Floer.StripModuli input output)) →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      TrineHeightIsolatedRegularity (D := D) δ := by
  obtain ⟨κ, hκ, hRelative⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hSelected input output u hu hIso ↦ ?_⟩
  obtain ⟨r⟩ := hSelected input output u hu hIso
  have hSmooth : ContMDiffOn 𝓘(ℝ, Point) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨m, _, hm, _, _, _⟩ := hRelative D hH hRound δ hδ hδκ input output u u T T hCert hCert
  exact ⟨T, hCert, r.regularity_of_nativeIndex T hδ.le hm⟩

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- On one family interval, bounded-energy finiteness suffices for the whole native fibre. -/
theorem exists_prescribedHeight_family_uniform_nativeIsolated_degree_and_finiteness
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
    ∀ δ : ℝ, 0 < δ → δ < κ →
      TrineHeightIsolatedRegularity (D := D) δ →
      ∀ (input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)),
        (∀ q r : IsolatedStrip input output,
          q.val.energy = r.val.energy ∧ nativeIsolatedDegree q = nativeIsolatedDegree r) ∧
        ((∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) →
          Finite (IsolatedStrip input output)) := by
  obtain ⟨κ, hκ, hEnergy⟩ :=
    exists_prescribedHeight_family_uniform_isolated_energy_eq ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hRegular input output ↦ ?_⟩
  have hGlobal (x y : HamiltonianChord D globalTrine globalEquators)
      (q r : IsolatedStrip x y) : q.val.energy = r.val.energy :=
    trineHeight_isolated_moduli_energy_eq_of_strip_energy_eq
      (hEnergy D hH hRound δ hδ hδκ hRegular) q r
  have hNative (q r : IsolatedStrip input output) : q.val.energy = r.val.energy :=
    nativeHeightIsolated_energy_eq_of_global hGlobal q r
  exact ⟨fun q r ↦ ⟨hNative q r,
      nativeHeightIsolated_degree_eq_of_energy_eq ε hε hπ hH q r (hNative q r)⟩,
    nativeHeightIsolated_finite_of_constant_energy hNative⟩

end JainFirst.Pairwise.NativeTorusWeights
