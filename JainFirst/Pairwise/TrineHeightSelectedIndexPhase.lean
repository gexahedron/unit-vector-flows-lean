module

public import JainFirst.Pairwise.TrineSpatialCappedPhaseIndex
public import JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
import all JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
import all JainFirst.Pairwise.TrineSpatialCappedPhaseIndex

/-!
# One family interval for the actual capped determinant integer

The interval is chosen from the four fixed physical end models before the
compatible datum. At every weight in that interval, each actual strip has
a certified transport, a realized native full derivative, and the exact
integer formula obtained from its physical boundary determinant. This
includes stationary strips and all sixteen ordered chord strata.

The conclusion retains both the actual signed-index witness and the
literal capped-phase data. A comparison with conserved polygon classes is
not asserted here.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local instance trineSelectedIndexPhaseFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Every actual full index at a supplied certified transport has the
constructed physical capped-phase realization. The same positive interval
works before choosing the datum, the strip or the transport. -/
theorem exists_trineHeight_family_uniform_actualIndex_cappedPhase
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
      ∀ δ : ℝ, 0 < δ → δ < κ →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output)
          (T : StripProductTransport (trineSpatialIndexedMap u.map)),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
          ∃ R : TrineSpatialHeightModelReadout u T
              (trineHeightEndLabels ε hε hπ hH input output),
            (∃ index : ℤ, TrineSpatialSectionHasIndex u T δ index ∧
              TrineSpatialCappedPhaseIndexRealization R δ index) ∧
            ∀ index : ℤ, TrineSpatialSectionHasIndex u T δ index →
              TrineSpatialCappedPhaseIndexRealization R δ index := by
  obtain ⟨κ, hκ, hInv⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := half_pos hγ
  have hg' : γ / 2 < γ := half_lt_self hγ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u T hCert ↦ ?_⟩
  have hDecayU := hDecay D hH hRound input output u _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u T ε hH k ha hRound hCert hg hDecayU
  obtain ⟨hTrans, hEndInv⟩ := hInv D hH input output u T k ha R
  obtain ⟨index, hIndex, hPhase⟩ :=
    R.actualSection_cappedPhaseIndex ε hH hCert hg hDecayU ha hRound hδ hδκ hTrans hEndInv
  refine ⟨R, ⟨index, hIndex, hPhase⟩, fun m hm ↦ ?_⟩
  have hEq : index = m := TrineSpatialSectionHasIndex.unique u T hIndex hm
  exact hEq ▸ hPhase

/-- The native transport, full nonlinear-section index and physical
capped-phase realization all exist for every actual strip. No regularity,
Fredholm, phase, cap or index realization is supplied as a hypothesis. -/
theorem exists_trineHeight_family_uniform_native_cappedPhase
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
      ∀ δ : ℝ, 0 < δ → δ < κ →
        ∀ (input output : HamiltonianChord D globalTrine globalEquators)
          (u : Strip D input output),
          ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
            (∀ i, SphereStripCertifiedTails
              (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) ∧
            ∃ (R : TrineSpatialHeightModelReadout u T
                (trineHeightEndLabels ε hε hπ hH input output)) (index : ℤ),
              TrineSpatialSectionHasIndex u T δ index ∧
              TrineSpatialCappedPhaseIndexRealization R δ index := by
  obtain ⟨κ, hκ, h⟩ := exists_trineHeight_family_uniform_actualIndex_cappedPhase ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u ↦ ?_⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ :=
    exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  obtain ⟨R, ⟨index, hIndex, hPhase⟩, _⟩ :=
    h D hH hRound δ hδ hδκ input output u T hCert
  exact ⟨T, hCert, R, index, hIndex, hPhase⟩

end JainFirst.Pairwise.TrineAmbient
