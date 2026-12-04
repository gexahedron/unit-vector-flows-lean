module

public import JainFirst.Pairwise.TrineHeightGluingIsolatedPair
public import JainFirst.Pairwise.TrineHeightChainIndex
public import JainFirst.Pairwise.TrineHeightChainEnergy
public import JainFirst.Pairwise.TrineHeightSelectedIndexPhase
public import JainFirst.Pairwise.TrineSpatialCenteredRegularity
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart

/-!
# The actual native index of a recovered two-level gluing

The signed class relation for two original isolated representatives forces
index two for every certified native index realization of their recovery.
The original Hamiltonian end integrals cancel, giving exact energy addition.
A common weight interval produces the certified transport and Fredholm
realization; the retained generic regularity applies to that same operator.
-/

public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}

/-- The actual native full derivative of a nonstationary strip has a
certified index-two realization and is surjective in every admissible
realization on that same transported weighted domain. -/
structure TrineSpatialGluingNativeIndexData
    (g : Strip D input output) (δ : ℝ) where
  nonstationary : g.Nonstationary
  transport : StripProductTransport (trineSpatialIndexedMap g.map)
  certified : ∀ i, SphereStripCertifiedTails
    (stripSphereCoordinate (trineSpatialIndexedMap g.map) i) (transport.coords i).matrix
  index_two : TrineSpatialSectionHasIndex g transport δ 2
  regular : TrineSpatialRegularity g transport δ

/-- The original signed two-component class and the existing actual
finite-chain index theorem determine the native full index. The two
component indices are the retained index-one proofs, not new premises. -/
theorem trineSpatial_actualIndex_two_of_original_pair_class
    (hAdd : TrineSpatialFiniteChainIndexAdditivity D δ)
    (L : TrineHeightIsolatedGluingData q₀ δ)
    (R : TrineHeightIsolatedGluingData q₁ δ)
    (g : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap g.map)) (n : ℤ)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap g.map) i) (T.coords i).matrix)
    (hIndex : TrineSpatialSectionHasIndex g T δ n)
    (hClass : g.polygonClass = L.representative.polygonClass + R.representative.polygonClass) :
    n = 2 := by
  let inputs : Fin 2 → HamiltonianChord D globalTrine globalEquators := ![middle, input]
  let outputs : Fin 2 → HamiltonianChord D globalTrine globalEquators := ![output, middle]
  let v : (i : Fin 2) → Strip D (inputs i) (outputs i) :=
    Fin.cases L.representative (Fin.cases R.representative (fun i ↦ Fin.elim0 i))
  let S : (i : Fin 2) → StripProductTransport (trineSpatialIndexedMap (v i).map) :=
    Fin.cases L.transport (Fin.cases R.transport (fun i ↦ Fin.elim0 i))
  have hC (i : Fin 2) (j : Fin 3) : SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix := by
    fin_cases i
    · exact L.certified j
    · exact R.certified j
  have hI (i : Fin 2) : TrineSpatialSectionHasIndex (v i) (S i) δ 1 := by
    fin_cases i
    · exact L.index_one
    · exact R.index_one
  have h := hAdd input output g T n hCert hIndex 1 inputs outputs v S (fun _ ↦ 1)
    hC hI rfl (fun i ↦ by fin_cases i; rfl) rfl (by
      simpa [Fin.sum_univ_succ, v] using hClass)
  simpa [Fin.sum_univ_succ] using h

/-- Class addition gives exact physical energy addition. The actual
Hamiltonian integrals at the matching chord cancel with their original
signs; no convergence or index-energy identity is assumed. -/
theorem trineHeight_energy_add_of_original_pair_class
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (L : TrineHeightIsolatedGluingData q₀ δ)
    (R : TrineHeightIsolatedGluingData q₁ δ)
    (g : Strip D input output)
    (hClass : g.polygonClass = L.representative.polygonClass + R.representative.polygonClass) :
    g.energy = L.representative.energy + R.representative.energy := by
  obtain ⟨oi, bi, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨om, bm, hm⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ middle
  obtain ⟨oo, bo, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  have hg := trineNativeClassArea_eq_energy_sub_hamiltonian g ho hi
  have hL := trineNativeClassArea_eq_energy_sub_hamiltonian L.representative ho hm
  have hR := trineNativeClassArea_eq_energy_sub_hamiltonian R.representative hm hi
  rw [hClass, map_add, hL, hR] at hg
  linarith

/-- The retained original quotient energies also add, independently of
which actual representatives produced the gluing family. -/
theorem trineHeight_energy_add_original_quotients_of_class
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (L : TrineHeightIsolatedGluingData q₀ δ)
    (R : TrineHeightIsolatedGluingData q₁ δ)
    (g : Strip D input output)
    (hClass : g.polygonClass = L.representative.polygonClass + R.representative.polygonClass) :
    g.energy = q₀.val.energy + q₁.val.energy := by
  rw [trineHeight_energy_add_of_original_pair_class ε hε hπ hH L R g hClass, L.energy, R.energy]

/-- A before-datum positive weight cap produces the actual native
Fredholm index-two witness from the original pair class, the strip's
nonstationarity and the selected datum's retained generic regularity.
No native Fredholm realization or index is supplied as a hypothesis. -/
theorem exists_trineHeight_family_uniform_gluingNativeIndex
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (a b : HamiltonianChord D globalTrine globalEquators) (g : Strip D a b),
        g.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity g δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
      ∀ {input middle output : HamiltonianChord D globalTrine globalEquators}
        {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
        (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
        (g : Strip D input output), g.Nonstationary →
        g.polygonClass = L.representative.polygonClass + R.representative.polygonClass →
        Nonempty (TrineSpatialGluingNativeIndexData g δ) := by
  obtain ⟨κ, hκ, hNative⟩ := exists_trineHeight_family_uniform_native_cappedPhase ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R g hg hClass ↦ ?_⟩
  obtain ⟨T, hCert, _, n, hIndex, _⟩ := hNative D hH hRound δ hδ hδκ input output g
  have hn := trineSpatial_actualIndex_two_of_original_pair_class hAdd L R g T n hCert hIndex hClass
  have hTwo : TrineSpatialSectionHasIndex g T δ 2 := hn ▸ hIndex
  obtain ⟨r⟩ := hRegular input output g hg
  exact ⟨⟨hg, T, hCert, hTwo, r.regularity_of_nativeIndex T hδ.le hTwo⟩⟩

/-- The actual full-state chart underlying the native index witness has
an onto Fredholm derivative with two-dimensional kernel. The chart keeps
the original geometric strip, weight, branes and full end paths. -/
theorem TrineSpatialGluingNativeIndexData.exists_fullRealization
    {g : Strip D input output} (A : TrineSpatialGluingNativeIndexData g δ) :
    ∃ c : StripSectionChart (I := I₃) (M := TrineProduct) D input output 4 δ,
      c.SectionRealized D input output (trineArcBrane false) (trineArcBrane true) ∧
      c.planes = trineSpatialPlanes g.map A.transport (trineSpatialStripEdges g) ∧
      c.map 0 = g.map ∧ 0 ∈ c.region ∧ c.sectionMap 0 = 0 ∧
      (∀ b t, c.map b (chordStart, t) = g.map (chordStart, t) ∧
        c.map b (chordFinish, t) = g.map (chordFinish, t)) ∧
      (fderiv ℝ c.sectionMap 0).IsFredholm ∧ Surjective (fderiv ℝ c.sectionMap 0) ∧
      (fderiv ℝ c.sectionMap 0).index = 2 ∧
      Module.finrank ℝ (fderiv ℝ c.sectionMap 0).ker = 2 := by
  obtain ⟨b, S, U, hU, hG, hF, hJet, hBg, _, hMap, hEnds, hReal, hDeriv, hFred, hIndex⟩ := A.index_two
  let c := S.spatialSectionChart b U hU
    (trineSpatialResidualPrincipal g.map D) (trineSpatialResidualZeroth g.map D) hG hF D input output
  have hSurj := A.regular b S U hU hG hF hJet hBg
  refine ⟨c, hReal, rfl, hMap, S.zero_mem_region,
    S.spatialSection_zero b U hU _ _ hG hF, hEnds, ?_⟩
  rw [hDeriv.fderiv]
  exact ⟨hFred, hSurj, hIndex,
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hSurj).2 hIndex⟩

end JainFirst.Pairwise.TrineAmbient
