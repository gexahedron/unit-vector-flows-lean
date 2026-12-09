module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveTailCutoff
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.TrineGluingAtFace
public import JainFirst.Unconditional.DesignatedIndexTwoFaces.RetainedTrine
public import JainFirst.Unconditional.DiscFaceBuildings.Main

/-! The finite positive-end topology consumer on the canonical retained
local-S class fibre. Its original positive gluing already exists; only
positive native limit uniqueness is supplied separately. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer Floer.V2 Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.NativeBaseStage
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.TrineCoherentCorrections
open JainFirst.Unconditional.DesignatedIndexTwoFaces JainFirst.Unconditional.DiscFaceBuildings
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

section OriginalTrine

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data aL) δ rate} {hδ : 0 < δ}
  {Csl : ∀ b,TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le}
  {C : TrineCoherentCorrectionFamily A hδ.le Csl}
  (K : NativeTrineCoherentCollar.CollarFamily C hδ) (d : PolygonDomain 1)
  (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
  (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
  [Nonempty (FullBuilding (NativeRetainedUnaryGeometry.Trine.geometry F aL)
    NativeRetainedUnaryGeometry.Trine.boundaryStructure)]

local notation "DG" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "JJ" => NativeRetainedUnaryGeometry.Trine.boundaryStructure
local notation "Mu" => NativeRetainedUnaryGeometry.Trine.boundaryMaslov
local notation "Lbl" => (![false,true] : Fin 2 → Bool)
local notation "xs" => unaryInputs DG false true input
local notation "Pos" => PositiveFacesOfClass DG JJ Mu Lbl xs output B
local notation "Q" => (DG).OneDimensionalPolygons Lbl xs output B
local notation "Assign" => assembledFaceBuildings DG JJ Mu
  (NativeRetainedUnaryGeometry.Trine.componentStable F aL) (trineDiscFaceBuilding F aL)

/-- The only unproved separation input made here, restricted to the literal
positive faces of this original class fibre. It does not mention disc limits. -/
def TrinePositiveNativeFaceUniqueness : Prop :=
  ∀ (seq : ℕ → Q) (f g : Pos),
    nativeConv Assign Lbl xs output B seq (Sum.inr f.val) →
    nativeConv Assign Lbl xs output B seq (Sum.inr g.val) → f.val = g.val

/-- The actual canonical local-S positive collars beyond a single neck
length, with disjoint images and the unchanged native convergence iff. -/
def TrinePositiveClassFibreCommonNecks : Prop :=
  ∃ (N : Pos → ℝ) (glue : Pos → ℝ → Q) (R : ℝ),
    0 < R ∧ (∀ f, 0 < N f ∧ N f < R) ∧
    (∀ f, ContinuousOn (glue f) (Ioi R)) ∧
    Pairwise (fun f g ↦ Disjoint (glue f '' Ioi R) (glue g '' Ioi R)) ∧
    Injective (fun pair : Pos × Ioi R ↦ glue pair.1 pair.2.val) ∧
    ∀ (f : Pos) (seq : ℕ → Q),
      nativeConv Assign Lbl xs output B seq (Sum.inr f.val) ↔
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ r, R < r ∧ R₁ < r ∧ glue f r = seq m

include K d in
/-- The genuine local-S gluing and original classwise finiteness discharge
both inputs of the positive common cutoff, leaving only the named
uniqueness for sequences converging to actual positive faces. -/
theorem trine_selected_positive_class_fibre_common_necks
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hRate : 0 < rate)
    (hUnique : TrinePositiveNativeFaceUniqueness F aL input output B) :
    TrinePositiveClassFibreCommonNecks F aL input output B := by
  let : Finite (FacesOfClass DG JJ Mu Lbl xs output B) :=
    finite_trine_designated_faces_of_class F aL hPacket d input output B
  obtain ⟨_,_,hAll⟩ := trine_positive_native_end_and_gluingAtFace
    K d JJ Mu (trineDiscFaceBuilding F aL) hPacket hRate
  have hGluing (f : Pos) : GluingAtFace Assign f.val := by
    obtain ⟨p,hp⟩ := f.property
    exact (hAll input output B f.val p hp).2
  exact exists_common_disjoint_positive_class_fibre_gluing_necks Assign hGluing hUnique

end OriginalTrine

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_selected_positive_class_fibre_common_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.trine_selected_positive_class_fibre_common_necks
