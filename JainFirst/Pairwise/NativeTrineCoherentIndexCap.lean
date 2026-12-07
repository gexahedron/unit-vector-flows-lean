module

public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.TrineSpatialGluingNativeIndex
public import JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy

/-!
# A retained initial weight cap for coherent local-S indices

The original native index theorem supplies a positive cap before any
compatible height datum is selected. We name that cap and expose its
consequence for the full, actual native section. A single initial call of
the existing local selector can retain the cap inequality together with
its complete original packet. No cap inequality is inferred from an
arbitrary packet after its weight has been chosen.

The same signed class as two original isolated components implies their
exact energy sum and therefore nonstationarity. The native index theorem
then applies at the original weight, with the original packet's regularity
and finite-chain index-additivity fields. In particular there is no
independent index, regularity, energy or nonstationarity premise about the
recovered strip.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- This cap depends on the prescribed height before the datum, the weight,
the original packet or any correction family is selected. -/
def coherentNativeIndexCap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) : ℝ :=
  Classical.choose (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)

/-- The native index cap is strictly positive. -/
theorem coherentNativeIndexCap_pos (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    0 < coherentNativeIndexCap ε hε hπ :=
  (Classical.choose_spec
    (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)).1

/-- One initial selector call retains the entire original packet and the
native index inequality. The final weight is chosen once below both caps. -/
theorem originalLocalPacket_selector_withCoherentIndexCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) (β : ℝ) (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ),
      δ < β ∧ δ < coherentNativeIndexCap ε hε hπ ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        OriginalLocalPacket ε hε hπ rate δ F a := by
  obtain ⟨rate, hRate, δ, hδ, hSmall, F, a, hPacket⟩ :=
    originalLocalPacket_selector ε hε hπ
      (min β (coherentNativeIndexCap ε hε hπ))
      (lt_min hβ (coherentNativeIndexCap_pos ε hε hπ))
  exact ⟨rate, hRate, δ, hδ,
    hSmall.trans_le (min_le_left _ _), hSmall.trans_le (min_le_right _ _),
    F, a, hPacket⟩

/-- An actual full section at the unchanged datum, endpoints and weight.
Its zero is the specified physical strip, and the actual derivative is
Fredholm, onto, and has index and kernel dimension two. -/
def TrineNativeFullIndexTwo {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (g : Strip D input output) (δ : ℝ) : Prop :=
  ∃ c : StripSectionChart (I := I₃) (M := TrineProduct) D input output 4 δ,
    c.SectionRealized D input output (trineArcBrane false) (trineArcBrane true) ∧
    c.map 0 = g.map ∧ 0 ∈ c.region ∧ c.sectionMap 0 = 0 ∧
    (∀ b t, c.map b (chordStart, t) = g.map (chordStart, t) ∧
      c.map b (chordFinish, t) = g.map (chordFinish, t)) ∧
    (fderiv ℝ c.sectionMap 0).IsFredholm ∧
    Surjective (fderiv ℝ c.sectionMap 0) ∧
    (fderiv ℝ c.sectionMap 0).index = 2 ∧
    Module.finrank ℝ (fderiv ℝ c.sectionMap 0).ker = 2

/-- Read the actual section, with its complete end paths, from the native
index witness. This is an existence conclusion about the original section. -/
theorem nativeIndexData_fullIndexTwo
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {g : Strip D input output} {δ : ℝ}
    (A : TrineSpatialGluingNativeIndexData g δ) : TrineNativeFullIndexTwo g δ := by
  obtain ⟨c, hReal, _hPlanes, hMap, hMem, hZero, hEnds, hFred, hOnto, hIndex, hKer⟩ :=
    A.exists_fullRealization
  exact ⟨c, hReal, hMap, hMem, hZero, hEnds, hFred, hOnto, hIndex, hKer⟩

private theorem nonstationary_of_original_pair_class
    {D : StripData trineProductForm}
    {input middle output : HamiltonianChord D globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (L : TrineHeightIsolatedGluingData q₀ δ)
    (R : TrineHeightIsolatedGluingData q₁ δ)
    (g : Strip D input output)
    (hClass : g.polygonClass =
      L.representative.polygonClass + R.representative.polygonClass) :
    g.Nonstationary := by
  have hEnergy :=
    trineHeight_energy_add_of_original_pair_class ε hε hπ hH L R g hClass
  have hPos : 0 < L.representative.energy + R.representative.energy :=
    add_pos_of_pos_of_nonneg
      (L.representative.energy_pos_of_nonstationary_hamiltonian L.nonstationary)
      R.representative.energy_nonneg
  by_contra hn
  have hZero := trineStrip_energy_eq_zero_of_not_nonstationary g hn
  linarith

/-- Same original packet and retained cap: every actual strip having the
two original component classes has the genuine native index-two witness.
Nonstationarity is derived from the exact energy identity at that class. -/
theorem nativeIndex_of_originalLocalPacket_pairClass
    {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hCap : δ < coherentNativeIndexCap ε hε hπ)
    {input middle output : HamiltonianChord (F.data a) globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
    (L : TrineHeightIsolatedGluingData q₀ δ)
    (R : TrineHeightIsolatedGluingData q₁ δ)
    (g : Strip (F.data a) input output)
    (hClass : g.polygonClass =
      L.representative.polygonClass + R.representative.polygonClass) :
    Nonempty (TrineSpatialGluingNativeIndexData g δ) := by
  obtain ⟨gap, hPair, _hParity, hRegular, _hIsolated, hAdd, _⟩ := hPacket
  have hδ : 0 < δ := hPair.2.1
  have hNative := (Classical.choose_spec
    (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)).2
  exact hNative (F.data a) (F.height a) (F.roundEnds a) δ hδ hCap hRegular hAdd
    L R g (nonstationary_of_original_pair_class ε hε hπ (F.height a) L R g hClass) hClass

/-- Full realized section form of the same-packet index theorem. All
analytic fields are constructed, rather than supplied as new premises. -/
theorem nativeFullIndexTwo_of_originalLocalPacket_pairClass
    {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hCap : δ < coherentNativeIndexCap ε hε hπ)
    {input middle output : HamiltonianChord (F.data a) globalTrine globalEquators}
    {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
    (L : TrineHeightIsolatedGluingData q₀ δ)
    (R : TrineHeightIsolatedGluingData q₁ δ)
    (g : Strip (F.data a) input output)
    (hClass : g.polygonClass =
      L.representative.polygonClass + R.representative.polygonClass) :
    TrineNativeFullIndexTwo g δ := by
  obtain ⟨Q⟩ := nativeIndex_of_originalLocalPacket_pairClass F a hPacket hCap L R g hClass
  exact nativeIndexData_fullIndexTwo Q

end JainFirst.Unconditional.TrineCoherentCorrections
