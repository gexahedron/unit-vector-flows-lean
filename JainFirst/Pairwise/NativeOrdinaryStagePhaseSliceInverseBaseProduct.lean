module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseStationaryFactor
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseFactorTrace
public import JainFirst.Pairwise.NativeBaseStageOriginalPacketIsolatedIndex
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart

/-! The exact original base comparison chart is constructed from one
actual isolated moving local strip and the actual stationary local
strips. This choice is used only to detect modes of the original
exterior derivative, not to change that derivative. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 Floer.SplitProduct TrineAmbient TrineReindex NativeInterface.V2 GraphCoefficients OrdinaryStageBase
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open NativeBaseStage

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Z" => TrineArcFibre

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))
local notation "localChord" v:max i:max => localBaseChord G φ F aL P v i
local notation "locals" v:max u:max => localBaseStrip G φ F aL P v u

/-- One built comparison chart: the local maps and the graph chart are
the actual original weighted sections with their original base datum
and end chords. Its one moving factor is index one and the stationary
factors have their actual constant symbol. -/
structure BaseIsolatedProductModel {δ : ℝ} {i o : Chord}
    (u : Strip (P.data ∅) i o) where
  moving : V
  c : ∀ v, StripSectionChart D (localChord v i) (localChord v o) 4 δ
  b : ∀ v, StripW1p δ (c v).planes 4
  radius : V → ℝ
  radius_pos : ∀ v, 0 < radius v
  smoothSpans : ∀ v, HasSmoothTraceSpans (c v).planes
  movingFredholm : (fderiv ℝ (c moving).sectionMap (b moving)).IsFredholm
  movingOnto : Surjective (fderiv ℝ (c moving).sectionMap (b moving))
  movingIndex : (fderiv ℝ (c moving).sectionMap (b moving)).index = 1
  inactive : ∀ v, v ≠ moving → ∃ (Q : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z),
    (c v).planes = (fun side _ ↦ Q side) ∧
    HEq (fderiv ℝ (c v).sectionMap (b v)) (stripConstantPrincipal J δ (fun side _ ↦ Q side) 4) ∧
    (stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4).IsInvertible
  realized : (baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
    (fun v ↦ localChord v i) (fun v ↦ localChord v o) c radius radius_pos
    (P.data ∅) i o).SectionRealized
      (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅)
  centreCore :
    (baseStripNormalizedSource G φ radius radius_pos δ (fun v ↦ (c v).planes) 4).symm b ∈
      (baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
        (fun v ↦ localChord v i) (fun v ↦ localChord v o) c radius radius_pos (P.data ∅) i o).core
  centreMap :
    (baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
      (fun v ↦ localChord v i) (fun v ↦ localChord v o) c radius radius_pos (P.data ∅) i o).map
      ((baseStripNormalizedSource G φ radius radius_pos δ (fun v ↦ (c v).planes) 4).symm b) = u.map
  fieldDerivative : ∀ v, HasFDerivAt (c v).sectionMap (fderiv ℝ (c v).sectionMap (b v)) (b v)

theorem nonempty_baseIsolatedProductModel
    {rate δ : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    {i o : Chord} (u : Strip (P.data ∅) i o) (hu : u.Nonstationary)
    (hIso : IsOpen (Set.singleton (stripPoint (P.data ∅) i o ⟨u,hu⟩) : Set (StripModuli i o))) :
    Nonempty (BaseIsolatedProductModel G φ F aL P (δ := δ) u) := by
  classical
  obtain ⟨_,hAcc,hOff⟩ :=
    originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  obtain ⟨a,ha,hAiso,hInactive⟩ := exists_isolated_localBaseStrip_factor G φ F aL P ⟨u,hu⟩ hIso
  have hex (v : V) :
      ∃ (c : StripSectionChart D (localChord v i) (localChord v o) 4 δ) (b : StripW1p δ c.planes 4),
        c.SectionRealized D _ _ (trineArcBrane false) (trineArcBrane true) ∧
          b ∈ c.core ∧ c.map b = (locals v u).map ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
          HasSmoothTraceSpans c.planes ∧
          (v = a → (fderiv ℝ c.sectionMap b).IsFredholm ∧
            Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 1) ∧
          (v ≠ a → ∃ (Q : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z),
            c.planes = (fun side _ ↦ Q side) ∧
            HEq (fderiv ℝ c.sectionMap b) (stripConstantPrincipal J δ (fun side _ ↦ Q side) 4) ∧
            (stripConstantPrincipal J 0 (fun side _ ↦ Q side) 4).IsInvertible) := by
    by_cases h : v = a
    · subst v
      obtain ⟨c,hC,b,hb,hMap,_,hD,hOnto,hModel⟩ :=
        exists_local_exactCentre_regularSection_with_model P.local_pos P.local_lt_pi
          F aL hAcc hOff (localChord a i) (localChord a o) (locals a u)
      obtain ⟨off⟩ := hOff _ _ (locals a u) ha
      have hF := localSectionInitialModel_index_one_of_pairAcceptance P.local_pos P.local_lt_pi
        F aL hAcc (locals a u) ha off c b hModel hAiso
      refine ⟨c,b,hC,hb,hMap,hD,canonicalSection_hasSmoothTraceSpans _ c b (hModel.1 ha),
        fun _ ↦ ⟨hF.1,hOnto,hF.2⟩,fun h ↦ False.elim (h rfl)⟩
    · have hNon : ¬ (locals v u).Nonstationary :=
        (stationaryStrip_iff_not_nonstationary D _).1 (hInactive v h).1
      obtain ⟨c,Q₀,Q₁,hP,hC,hb,hMap,_,hDer,hInv⟩ :=
        exists_stationary_factor_constant_model D ε P.local_pos P.local_lt_pi (F.height aL)
          (F.roundEnds aL) hAcc.2.1 (locals v u) hNon
      have hD : HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 :=
        (((sr_smooth hC).contDiffAt ((sr_isOpen hC).mem_nhds (sr_core_subset hC hb))).differentiableAt
          (by simp)).hasFDerivAt
      have hSp : HasSmoothTraceSpans c.planes := by
        rw [hP]
        exact constantPlanes_hasSmoothTraceSpans (fun side ↦ if side then Q₁ else Q₀)
      exact ⟨c,0,hC,hb,hMap,hD,hSp,fun hn ↦ False.elim (h hn),
        fun _ ↦ ⟨fun side ↦ if side then Q₁ else Q₀,_,hP,hDer,hInv⟩⟩
  choose c b hC hb hMap hD hSp hActive hInact using hex
  obtain ⟨r,hr,hReal⟩ := exists_baseProductSectionChartOnDatum_realized G φ δ hAcc.2.1
    (fun _ : V ↦ D) (fun v ↦ localChord v i) (fun v ↦ localChord v o) c hC b hb
    (P.data ∅) P.base i o
  have hA := hActive a rfl
  refine ⟨⟨a,c,b,r,hr,hSp,hA.1,hA.2.1,hA.2.2,hInact,hReal,?_,?_,hD⟩⟩
  · let S := baseStripNormalizedSource G φ r hr δ (fun v ↦ (c v).planes) 4
    change S (S.symm b) ∈ Set.pi univ (fun v ↦ (c v).core)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact fun v _ ↦ hb v
  · let S := baseStripNormalizedSource G φ r hr δ (fun v ↦ (c v).planes) 4
    change assembleMapC (vertexDartEquiv G φ)
      (fun v ↦ piMap ((c v).map (S (S.symm b) v))) = u.map
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hm (v : V) : (c v).map (b v) = tupleMap (blockMapC (vertexDartEquiv G φ) v u.map) :=
      (hMap v).trans (localBaseStrip_map G φ F aL P v u)
    simp_rw [hm,piMap_tupleMap]
    exact assembleMapC_block (vertexDartEquiv G φ) u.map

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.nonempty_baseIsolatedProductModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.nonempty_baseIsolatedProductModel
