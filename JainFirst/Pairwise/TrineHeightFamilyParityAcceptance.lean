module

public import JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
public import JainFirst.Pairwise.TrineHeightParityAcceptance
import all JainFirst.Pairwise.TrineHeightParityAcceptance
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips

/-!
# Full native index parity before choosing the compatible datum

The four fixed end models choose an interval before the compatible
first-height datum. At every weight in that interval, each actual strip,
including each stationary strip, has a realized full-state section whose
Fredholm index has the prescribed chord parity. The statement uses the
original `PairIndexParityAcceptance` contract.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.Slice.Block
open Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Full actual index parity at every strip, with a weight interval chosen
before the compatible datum and all its strips. Fredholmness and the
nonlinear section are constructed, rather than supplied as hypotheses. -/
theorem exists_prescribedHeight_family_uniform_absoluteParity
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
          ∃ c : StripSectionChart D input output 4 δ,
            c.SectionRealized D input output (B false) (B true) ∧
            0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
            HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
            (fderiv ℝ c.sectionMap 0).IsFredholm ∧
            ((fderiv ℝ c.sectionMap 0).index : ZMod 2) =
              trineHeightChordDegree ε hε hπ hH input -
                trineHeightChordDegree ε hε hπ hH output := by
  obtain ⟨κ, hκ, hInv⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := half_pos hγ
  have hg' : γ / 2 < γ := half_lt_self hγ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u ↦ ?_⟩
  have hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap u.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn u.smooth
  obtain ⟨T, hCert⟩ :=
    exists_stripProductTransport_certified (trineSpatialIndexedMap u.map) hSmooth
  have hDecayU := hDecay D hH hRound input output u _ hg hg'
  let k := trineHeightEndLabels ε hε hπ hH input output
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  obtain ⟨R⟩ := exists_trineSpatial_heightReadout u T ε hH k ha hRound hCert hg hDecayU
  obtain ⟨hTrans, hEndInv⟩ := hInv D hH input output u T k ha R
  obtain ⟨index, hIndex, hBoundary⟩ :=
    R.actualSection_boundaryIndex ε hH hCert hg hDecayU ha hRound hδ hδκ hTrans hEndInv
  have hParity := hBoundary.absoluteParity R ε hε hπ hH ha
  obtain ⟨background, S, U, hU, hG, hF, _, _, _, hMap, _, hReal, hDer, hFred, hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  refine ⟨c, hReal, S.zero_mem_core, hMap,
    S.spatialSection_zero background U hU g f hG hF,
    hDer.differentiableAt.hasFDerivAt, ?_, ?_⟩
  · rwa [hDer.fderiv]
  · rw [hDer.fderiv, hI]
    simpa only [trineHeightChordDegree, k, trineHeightEndLabels,
      Bool.false_eq_true, ↓reduceIte] using hParity

/-- The original full parity acceptance predicate holds for every datum
in the prescribed-height family at all sufficiently small common weights. -/
theorem exists_prescribedHeight_family_uniform_indexParityAcceptance
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w),
      ∀ δ : ℝ, 0 < δ → δ < κ →
        PairIndexParityAcceptance D (B false) (B true) 4 δ
          (trineHeightChordDegree ε hε hπ hH) := by
  obtain ⟨κ, hκ, h⟩ := exists_prescribedHeight_family_uniform_absoluteParity ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u ↦ ?_⟩
  obtain ⟨c, hReal, hCore, hMap, hZero, _, _, hIndex⟩ :=
    h D hH hRound δ hδ hδκ input output u
  exact ⟨c, hReal, 0, hCore, hMap, hZero, hIndex⟩

end JainFirst.Pairwise.TrineAmbient
