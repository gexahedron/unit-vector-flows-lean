module

public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollarSelected
public import JainFirst.Pairwise.NativeTrineCoherentCollarSelected

/-!
# One later neck for the original local-S and ordinary collars

The two collar constructions may initially return different thresholds.
Restrict both to their maximum. Their correction families, full native maps,
weights, classes and energies remain identical; only the parameter intervals
are shortened. This is a simultaneous punctured-collar assembly, not an
overlap-coherence or compactification theorem.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly

open JainFirst.Analysis JainFirst.Floer
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRetained
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {a : HilbertParameters} {P : OrdinaryStageFamily G φ axes F a}
  {δ rate : ℝ} {hw : StageWeight G φ P δ}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

/-- Simultaneous collars of the same selected families at exactly one neck. -/
structure CommonCollarFamily (CO : StageCorrectionFamily P hw)
    (CS : TrineCoherentCorrectionFamily A hδ Csl) (hδ' : 0 < δ) where
  neck : ℝ
  neck_pos : 0 < neck
  ordinary : NativeOrdinaryCoherentCollar.CollarFamily CO
  trine : NativeTrineCoherentCollar.CollarFamily CS hδ'
  ordinary_neck : ordinary.neck = neck
  trine_neck : trine.neck = neck

/-- Enlarge the two thresholds without choosing either family again. -/
def commonOf {CO : StageCorrectionFamily P hw}
    {CS : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}
    (KO : NativeOrdinaryCoherentCollar.CollarFamily CO)
    (KS : NativeTrineCoherentCollar.CollarFamily CS hδ') :
    CommonCollarFamily CO CS hδ' where
  neck := max KO.neck KS.neck
  neck_pos := KO.neck_pos.trans_le (le_max_left _ _)
  ordinary := KO.restrict (max KO.neck KS.neck) (le_max_left _ _)
  trine := KS.restrict (max KO.neck KS.neck) (le_max_right _ _)
  ordinary_neck := rfl
  trine_neck := rfl

variable {CO : StageCorrectionFamily P hw}
  {CS : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}
  (KO : NativeOrdinaryCoherentCollar.CollarFamily CO)
  (KS : NativeTrineCoherentCollar.CollarFamily CS hδ')

omit [DecidableEq V] in
/-- Both complete carriers use exactly the same enlarged threshold. -/
theorem commonOf_necks :
    (commonOf KO KS).ordinary.neck = max KO.neck KS.neck ∧
      (commonOf KO KS).trine.neck = max KO.neck KS.neck := ⟨rfl, rfl⟩

omit [DecidableEq V] in
/-- The simultaneous assembly retains the literal ordinary native map. -/
theorem commonOf_ordinary_nativeStrip (b : AllStageBrokenConfigurations G φ P)
    (t : Ioo (0 : ℝ) (1 / max KO.neck KS.neck)) :
    (commonOf KO KS).ordinary.nativeStrip b t =
      KO.nativeStrip b (KO.restrictParameter (max KO.neck KS.neck) (le_max_left _ _) t) := rfl

omit [DecidableEq V] in
/-- The simultaneous assembly retains the literal local-S native map. -/
theorem commonOf_trine_nativeStrip (b : TrineHeightBrokenConfigurations (F.data a))
    (t : Ioo (0 : ℝ) (1 / max KO.neck KS.neck)) :
    (commonOf KO KS).trine.nativeStrip b t =
      KS.nativeStrip b (KS.restrictParameter (max KO.neck KS.neck) (le_max_right _ _) t) := rfl

/-- The two actual coherent producers over the same original datum and
weight admit simultaneous punctured native collars. All geometric collar
prerequisites are discharged by their exact same-family consumers. The
base and local-S caps and local relative-chain index property are the
retained certificates from the original initial selection; no selector is
called and no independently chosen datum or weight is identified here. -/
theorem exists_common_of_originalPacket
    {cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F a)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data a) δ)
    (hBaseCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : Strip (P.data ∅) i o), RetainedBaseProductChoice G φ F a P δ i o u)
    (hRegular : AllStripsRegular G φ P hw)
    (hTrineCap : δ < Classical.choose
      (exists_trineHeight_family_uniform_gluingNativeIndex ε P.local_pos P.local_lt_pi))
    {SO : AllStageTwistedSourceThreshold G φ hw}
    {AO : AllStagePhysicalPhaseSlices G φ hw SO}
    (ordinary : StageCoherentCorrectionFamily SO AO)
    (trine : TrineCoherentCorrectionFamily A hδ Csl)
    (hδ' : 0 < δ) (hRate : 0 < rate) :
    Nonempty (CommonCollarFamily ordinary.toGeneral trine hδ') := by
  obtain ⟨KO⟩ := NativeOrdinaryCoherentCollar.exists_collarFamily_of_coherent
    hPacket hRelative hBaseCap hδcap Qbase hRegular ordinary
  obtain ⟨KS⟩ := NativeTrineCoherentCollar.exists_collarFamily_of_originalLocalPacket
    P.local_pos P.local_lt_pi hPacket hTrineCap trine hδ' hRate
  exact ⟨commonOf KO KS⟩

end JainFirst.Pairwise.NativeCoherentBrokenCollarAssembly
