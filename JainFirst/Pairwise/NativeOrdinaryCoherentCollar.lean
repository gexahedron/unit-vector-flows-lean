module

public import JainFirst.Pairwise.NativeCoherentBrokenCollar
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessAllStages
public import JainFirst.Unconditional.StageGluing.Recovery.GeneralInvariants
import all JainFirst.Floer.StripTopologyCore

/-!
# Punctured collars of the same ordinary correction family

The original packet makes the complete broken carrier finite. The same
correction family therefore has one common invariant neck, at which its
literal native recoveries are nonstationary and have the original summed
classes and energies. We enlarge that neck once to include the supplied
injectivity and retained-index tails, and use the actual native local
fullness theorem at every stage, including the empty stage.

The collar parameter is `t = 1 / R`. Its chart takes values in the original
native translation quotient and is represented by the same correction at
`R = 1 / t`. No correction, frame, packet, base product, or weight is chosen
again. The result is a punctured collar; sequence coverage, compactification,
the full native convergence relation, and Sobolev realization are separate.

The input is the general-family projection of the coherent producer. This
file does not assert that every arbitrary pointwise family is continuous
or injective. Those are the precise remaining upstream hypotheses below.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentCollar

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Pairwise.TrineAmbient NativeBaseStage NativeBaseStageRetained
open JainFirst.Pairwise.NativeCoherentGluingLocalFullness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local instance ordinaryCoherentCollarExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance ordinaryCoherentCollarManifold :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ}

/-- One positive neck for the complete original carrier, with collars in
its original quotients. The range is that of the literal recovery ray;
the chart is tied to that ray, so it cannot hide a replacement recovery. -/
structure CollarFamily (C : StageCorrectionFamily P hw) where
  neck : ℝ
  neck_pos : 0 < neck
  threshold_le : C.threshold ≤ neck
  nonstationary : ∀ (b : AllStageBrokenConfigurations G φ P) (r : Ioi neck),
    (C.nativeStrip b r.val (threshold_le.trans r.property.le)).Nonstationary
  open_image : ∀ b : AllStageBrokenConfigurations G φ P,
    IsOpen (range (stageNativeQuotientRay C b neck threshold_le (nonstationary b)))
  chart : ∀ b : AllStageBrokenConfigurations G φ P,
    Ioo (0 : ℝ) (1 / neck) ≃ₜ
      range (stageNativeQuotientRay C b neck threshold_le (nonstationary b))
  chart_eq : ∀ (b : AllStageBrokenConfigurations G φ P) (t : Ioo (0 : ℝ) (1 / neck)),
    (chart b t).val = stageNativeQuotientRay C b neck threshold_le (nonstationary b)
      (reciprocalNeckHomeomorph neck_pos t)
  class_add : ∀ (b : AllStageBrokenConfigurations G φ P) (r : Ioi neck),
    (C.nativeStrip b r.val (threshold_le.trans r.property.le)).polygonClass =
      b.left.val.polygonClass + b.right.val.polygonClass
  energy_add : ∀ (b : AllStageBrokenConfigurations G φ P) (r : Ioi neck),
    (C.nativeStrip b r.val (threshold_le.trans r.property.le)).energy =
      b.left.val.energy + b.right.val.energy

namespace CollarFamily

variable {C : StageCorrectionFamily P hw} (K : CollarFamily C)

/-- The native representative on the punctured collar is the original
recovery at the reciprocal neck. -/
def nativeStrip (b : AllStageBrokenConfigurations G φ P)
    (t : Ioo (0 : ℝ) (1 / K.neck)) : Strip (P.data b.stage) b.input b.output :=
  C.nativeStrip b (reciprocalNeckHomeomorph K.neck_pos t).val
    (K.threshold_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)

/-- Literal equality with the original restored-offset tube map. -/
theorem nativeStrip_map (b : AllStageBrokenConfigurations G φ P)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.nativeStrip b t).map =
      (C.preglue b (reciprocalNeckHomeomorph K.neck_pos t).val
        (K.threshold_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)).nativeChart.map
        (C.correction b (reciprocalNeckHomeomorph K.neck_pos t).val
          (K.threshold_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)) := rfl

/-- The chart's original translation class is represented by exactly the
native strip just defined. -/
theorem chart_eq_stripPoint (b : AllStageBrokenConfigurations G φ P)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.chart b t).val = stripPoint (P.data b.stage) b.input b.output
      ⟨K.nativeStrip b t, K.nonstationary b (reciprocalNeckHomeomorph K.neck_pos t)⟩ :=
  K.chart_eq b t

/-- All coefficient characters consequently read the same original
relative class: the collar has the unchanged signed component sum. -/
theorem nativeStrip_class (b : AllStageBrokenConfigurations G φ P)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.nativeStrip b t).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass :=
  K.class_add b (reciprocalNeckHomeomorph K.neck_pos t)

theorem nativeStrip_energy (b : AllStageBrokenConfigurations G φ P)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (K.nativeStrip b t).energy = b.left.val.energy + b.right.val.energy :=
  K.energy_add b (reciprocalNeckHomeomorph K.neck_pos t)

/-- Restriction to any prescribed later neck keeps exactly the original
correction family. This permits simultaneous collars with another selected
family by taking the maximum of their two retained necks. -/
def restrict (N : ℝ) (hN : K.neck ≤ N) : CollarFamily C := by
  have hNpos : 0 < N := K.neck_pos.trans_le hN
  have hCN : C.threshold ≤ N := K.threshold_le.trans hN
  let includeRay (r : Ioi N) : Ioi K.neck := ⟨r.val, hN.trans_lt r.property⟩
  let hn (b : AllStageBrokenConfigurations G φ P) (r : Ioi N) :
      (C.nativeStrip b r.val (hCN.trans r.property.le)).Nonstationary :=
    K.nonstationary b (includeRay r)
  have hOpen (b : AllStageBrokenConfigurations G φ P) :
      IsOpenEmbedding (stageNativeQuotientRay C b N hCN (hn b)) :=
    isOpenEmbedding_restrictRay hN
      (stageNativeQuotientRay C b K.neck K.threshold_le (K.nonstationary b))
      (isOpenEmbedding_of_collar K.neck_pos
        (stageNativeQuotientRay C b K.neck K.threshold_le (K.nonstationary b))
        (K.open_image b) (K.chart b) (K.chart_eq b))
  exact {
    neck := N
    neck_pos := hNpos
    threshold_le := hCN
    nonstationary := hn
    open_image := fun b ↦ (hOpen b).isOpen_range
    chart := fun b ↦ collarOfOpenEmbedding hNpos
      (stageNativeQuotientRay C b N hCN (hn b)) (hOpen b)
    chart_eq := fun b t ↦ collarOfOpenEmbedding_apply_coe hNpos
      (stageNativeQuotientRay C b N hCN (hn b)) (hOpen b) t
    class_add := fun b r ↦ K.class_add b (includeRay r)
    energy_add := fun b r ↦ K.energy_add b (includeRay r) }

@[simp] theorem restrict_neck (N : ℝ) (hN : K.neck ≤ N) :
    (K.restrict N hN).neck = N := rfl

/-- The smaller collar interval includes into the original interval by
the identity parameter, since only its upper endpoint has changed. -/
def restrictParameter (N : ℝ) (hN : K.neck ≤ N) (t : Ioo (0 : ℝ) (1 / N)) :
    Ioo (0 : ℝ) (1 / K.neck) :=
  ⟨t.val, t.property.1,
    t.property.2.trans_le (one_div_le_one_div_of_le K.neck_pos hN)⟩

/-- Restricting the collar changes no native representative. -/
theorem restrict_nativeStrip (N : ℝ) (hN : K.neck ≤ N)
    (b : AllStageBrokenConfigurations G φ P) (t : Ioo (0 : ℝ) (1 / N)) :
    (K.restrict N hN).nativeStrip b t = K.nativeStrip b (K.restrictParameter N hN t) := rfl

/-- The chart's original quotient point is also unchanged on restriction. -/
theorem restrict_chart (N : ℝ) (hN : K.neck ≤ N)
    (b : AllStageBrokenConfigurations G φ P) (t : Ioo (0 : ℝ) (1 / N)) :
    ((K.restrict N hN).chart b t).val = (K.chart b (K.restrictParameter N hN t)).val := by
  rw [(K.restrict N hN).chart_eq_stripPoint, K.chart_eq_stripPoint]
  rfl

end CollarFamily

/-- Assemble all ordinary punctured collars at one later positive neck.
Finiteness, nonstationarity, class addition and exact energy addition are
derived from the original packet and this same family. Only its separately
owned continuity, quotient injectivity and retained index attachment enter
as geometric prerequisites. The original base product and cap are retained
through the actual all-stage native local-fullness theorem. -/
theorem exists_collarFamily
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : Strip (P.data ∅) i o), RetainedBaseProductChoice G φ F aL P δ i o u)
    (C : StageCorrectionFamily P hw) (hRegular : AllStripsRegular G φ P hw)
    (hMap : ∀ b : AllStageBrokenConfigurations G φ P,
      Continuous (fun r : Ici C.threshold ↦ (C.nativeStrip b r.val r.property).map))
    (hInjective : ∃ T : ℝ, ∀ (b : AllStageBrokenConfigurations G φ P)
      (R S : ℝ) (hR : C.threshold ≤ R) (hS : C.threshold ≤ S)
      (nR : (C.nativeStrip b R hR).Nonstationary)
      (nS : (C.nativeStrip b S hS).Nonstationary),
      T ≤ R → T ≤ S →
      stripPoint (P.data b.stage) b.input b.output ⟨C.nativeStrip b R hR, nR⟩ =
        stripPoint (P.data b.stage) b.input b.output ⟨C.nativeStrip b S hS, nS⟩ → R = S)
    (hIndex : ∀ᶠ R : ℝ in atTop,
      ∀ (b : AllStageBrokenConfigurations G φ P) (hR : C.threshold ≤ R),
        stageRecoveredFullIndexTwo Qbase C b R hR) :
    Nonempty (CollarFamily C) := by
  obtain ⟨N₀, hN₀, hInvariant⟩ := C.exists_invariantNeck
    (finite_allStageBrokenConfigurations G φ hPacket P hw hRegular)
  obtain ⟨T, hInjective⟩ := hInjective
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 hIndex
  let N := max N₀ (max T (max T₂ 1))
  have hN₀N : N₀ ≤ N := le_max_left _ _
  have hTN : T ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂N : T₂ ≤ N :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNpos : 0 < N := lt_of_lt_of_le one_pos
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hCN : C.threshold ≤ N := hN₀.trans hN₀N
  let hn (b : AllStageBrokenConfigurations G φ P) (r : Ioi N) :
      (C.nativeStrip b r.val (hCN.trans r.property.le)).Nonstationary :=
    (hInvariant b r.val (hN₀N.trans r.property.le)).1
  have hOpen (b : AllStageBrokenConfigurations G φ P) :
      IsOpenEmbedding (stageNativeQuotientRay C b N hCN (hn b)) := by
    apply stageCorrection_allStages_isOpenEmbedding hPacket hCap hδcap Qbase C hRegular
      b N hCN (hn b)
    · exact (hMap b).comp
        (continuous_subtype_val.subtype_mk (fun r : Ioi N ↦ hCN.trans r.property.le))
    · intro r s hrs
      exact Subtype.ext (hInjective b r.val s.val _ _ (hn b r) (hn b s)
        (hTN.trans r.property.le) (hTN.trans s.property.le) hrs)
    · intro r
      exact hT₂ r.val (hT₂N.trans r.property.le) b _
  refine ⟨{
    neck := N
    neck_pos := hNpos
    threshold_le := hCN
    nonstationary := hn
    open_image := fun b ↦ (hOpen b).isOpen_range
    chart := fun b ↦ collarOfOpenEmbedding hNpos
      (stageNativeQuotientRay C b N hCN (hn b)) (hOpen b)
    chart_eq := ?_
    class_add := fun b r ↦ (hInvariant b r.val (hN₀N.trans r.property.le)).2.1
    energy_add := fun b r ↦ (hInvariant b r.val (hN₀N.trans r.property.le)).2.2 }⟩
  intro b t
  exact collarOfOpenEmbedding_apply_coe hNpos
    (stageNativeQuotientRay C b N hCN (hn b)) (hOpen b) t

end JainFirst.Pairwise.NativeOrdinaryCoherentCollar
