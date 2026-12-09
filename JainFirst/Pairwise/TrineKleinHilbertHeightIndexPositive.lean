module

public import JainFirst.Pairwise.TrineHeightRegularIndexPositive
public import JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance
public import JainFirst.Pairwise.TrineSpatialHeightFamilyIndex
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual positive index witnesses for the accepted symmetric datum

The common weight is chosen below the physical translation and relative
index intervals before the Hilbert parameter. Every nonstationary strip
then has a genuine positive Fredholm index witness. Every other actual
spatial realization of that strip has positive index as well.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane
local notation "Λ" => HilbertParameters
local instance trineSelectedPositiveIndex_factFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A family-uniform interval provides actual index witnesses as well as
positivity. The retained off-center regularity is the only regularity
input; no integer index or physical kernel is postulated. -/
theorem exists_trineHeight_family_uniform_actualPositiveIndex_of_regular
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
        TrineSpatialOffCenterRegularity u δ →
        (∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
          ∃ n : ℤ, TrineSpatialSectionHasIndex u T δ n ∧ 1 ≤ n) ∧
        ∀ (T : StripProductTransport (trineSpatialIndexedMap u.map)) (n : ℤ),
          TrineSpatialSectionHasIndex u T δ n → 1 ≤ n := by
  obtain ⟨κP, hκP, hPos⟩ :=
    exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter ε hε hπ
  obtain ⟨κI, hκI, hIndex⟩ :=
    exists_trineSpatial_heightFamily_uniform_nativeRelativeIndex ε hε hπ
  refine ⟨min κP κI, lt_min hκP hκI,
    fun D hH hRound δ hδ hδκ input output u hu r ↦ ?_⟩
  have hPositive := hPos D hH hRound δ hδ (hδκ.trans_le (min_le_left _ _))
    input output u hu r
  refine ⟨?_, hPositive⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ :=
    exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨n, _, hn, _, _, _⟩ := hIndex D hH hRound δ hδ
    (hδκ.trans_le (min_le_right _ _)) input output u u T T hCert hCert
  exact ⟨T, hCert, n, hn, hPositive T n hn⟩

/-- The accepted symmetric datum has a positive actual full index at
every nonstationary strip. The family, parameter and weight are supplied
without any analytic regularity or index premise, and the original
whole-fibre conclusions are retained on that same datum. -/
theorem exists_trineKleinHilbertHeight_pairAcceptance_with_positive_indices
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ δ > (0 : ℝ), δ < β ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : Λ),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (B false) (B true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (B false) (B true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a)
            (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true)),
            (∀ _q : IsolatedStrip input output,
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
            (∀ q r : IsolatedStrip input output,
              q.val.energy = r.val.energy ∧
                NativeTorusWeights.nativeIsolatedDegree q = NativeTorusWeights.nativeIsolatedDegree r) ∧
            ((∀ energyBound : ℝ,
                {q : IsolatedStrip input output | q.val.energy ≤ energyBound}.Finite) →
              Finite (IsolatedStrip input output))) ∧
          ∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output), u.Nonstationary →
            (∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
              (∀ i, SphereStripCertifiedTails
                (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
              ∃ n : ℤ, TrineSpatialSectionHasIndex u T δ n ∧ 1 ≤ n) ∧
            ∀ (T : StripProductTransport (trineSpatialIndexedMap u.map)) (n : ℤ),
              TrineSpatialSectionHasIndex u T δ n → 1 ≤ n := by
  obtain ⟨κ, hκ, hIndex⟩ :=
    exists_trineHeight_family_uniform_actualPositiveIndex_of_regular ε hε hπ
  obtain ⟨δ, hδ, hδSmall, F, a, gap, hPair, hParity, hRegular, hIsolated, hFibres⟩ :=
    exists_trineKleinHilbertHeight_pairRegularityAcceptance ε hε hπ (lt_min hβ hκ)
  refine ⟨δ, hδ, hδSmall.trans_le (min_le_left _ _), F, a, gap,
    hPair, hParity, hRegular, hIsolated, hFibres, ?_⟩
  intro input output u hu
  obtain ⟨r⟩ := hRegular input output u hu
  exact hIndex (F.data a) (F.height a) (F.roundEnds a) δ hδ
    (hδSmall.trans_le (min_le_right _ _)) input output u hu r

end JainFirst.Pairwise.TrineAmbient
