module

public import JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
public import JainFirst.Pairwise.TrineHeightFamilyIsolatedEnergy
public import JainFirst.Pairwise.TrineHeightParityAcceptance
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineHeightParityAcceptance
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.Strip

/-!
# Opposite endpoint degrees on the actual isolated carrier

The uniform end models give the absolute parity of the same native index
witness to which the isolated-index-one theorem applies. Thus every
isolated regular orbit joins opposite height-chord degrees. Relabelling
preserves the full quotient and its isolated points, so the conclusion
applies directly to the native coefficient carriers.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2
open Native.StripAnalysis TrineReindex JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- One interval precedes the compatible datum. Every isolated orbit
regular at a weight in this interval joins opposite chord degrees. -/
theorem exists_prescribedHeight_family_uniform_isolated_parity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
    ∀ δ : ℝ, 0 < δ → δ < κ →
      TrineHeightIsolatedRegularity (D := D) δ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators),
        IsolatedStrip input output →
          trineHeightChordDegree ε hε hπ _hH input =
            trineHeightChordDegree ε hε hπ _hH output + 1 := by
  obtain ⟨κ₀, hκ₀, hInv⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  obtain ⟨κ₁, hκ₁, hOne⟩ :=
    exists_prescribedHeight_family_uniform_spatialIndex_one_of_isolated ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁, fun D hH hRound δ hδ hδκ hRegular input output q ↦ ?_⟩
  have hδκ₀ : δ < κ₀ := hδκ.trans_le (min_le_left _ _)
  have hδκ₁ : δ < κ₁ := hδκ.trans_le (min_le_right _ _)
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  have hIso : IsOpen ({stripPoint D input output u} : Set (Floer.StripModuli input output)) := by
    change IsOpen ({(Quotient.mk _ u : Floer.StripModuli input output)} : Set _)
    rw [hu]
    exact q.property
  obtain ⟨T, hCert, hOnto⟩ := hRegular input output u.val u.property hIso
  have hDecayU := hDecay D hH hRound input output u.val _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u.val T ε hH k ha hRound hCert hg hDecayU
  obtain ⟨hTrans, hEndInv⟩ := hInv D hH input output u.val T k ha R
  obtain ⟨index, hIndex, hBoundary⟩ := R.actualSection_boundaryIndex ε hH hCert hg hDecayU
    ha hRound hδ hδκ₀ hTrans hEndInv
  have hIndexOne := hOne D hH hRound δ hδ hδκ₁ input output u.val u.property
    T hCert index hIndex hOnto hIso
  have hParity := hBoundary.absoluteParity R ε hε hπ hH ha
  have hDiff : trineHeightChordDegree ε hε hπ hH input -
      trineHeightChordDegree ε hε hπ hH output = 1 := by
    simpa only [hIndexOne, Int.cast_one, trineHeightChordDegree, k,
      trineHeightEndLabels, Bool.false_eq_true, ↓reduceIte] using hParity.symm
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hDiff)

/-- Opposite endpoint degrees pass through the literal native label
homeomorphism, with no change to the orbit carrier. -/
theorem nativeHeightIsolated_parity_of_global
    {D : StripData trineProductForm}
    (degree : HamiltonianChord D globalTrine globalEquators → ZMod 2)
    (hParity : ∀ (input output : HamiltonianChord D globalTrine globalEquators),
      IsolatedStrip input output → degree input = degree output + 1)
    (input output : HamiltonianChord D
      (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true))
    (q : IsolatedStrip input output) :
    degree (nativeLabelChordEquiv.symm input) = degree (nativeLabelChordEquiv.symm output) + 1 := by
  obtain ⟨x, rfl⟩ := nativeLabelChordEquiv.surjective input
  obtain ⟨y, rfl⟩ := nativeLabelChordEquiv.surjective output
  let e := nativeLabelIsolatedHomeomorph (x := x) (y := y)
  obtain ⟨q', rfl⟩ := e.surjective q
  simpa only [Equiv.symm_apply_apply] using hParity x y q'

/-- Equal-degree native endpoints have an empty isolated fibre whenever
every actual isolated orbit joins opposite degrees. -/
theorem nativeHeightIsolated_isEmpty_of_same_degree
    {D : StripData trineProductForm}
    (degree : HamiltonianChord D globalTrine globalEquators → ZMod 2)
    (input output : HamiltonianChord D
      (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true))
    (hParity : ∀ _q : IsolatedStrip input output,
      degree (nativeLabelChordEquiv.symm input) = degree (nativeLabelChordEquiv.symm output) + 1)
    (hSame : degree (nativeLabelChordEquiv.symm input) = degree (nativeLabelChordEquiv.symm output)) :
    IsEmpty (IsolatedStrip input output) := by
  refine ⟨fun q ↦ ?_⟩
  have h := hParity q
  rw [hSame] at h
  exact one_ne_zero (add_left_cancel (h.symm.trans (add_zero _).symm))

end JainFirst.Pairwise.TrineAmbient
