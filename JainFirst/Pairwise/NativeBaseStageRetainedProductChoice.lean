module

public import JainFirst.Pairwise.NativeBaseStageInitialProductModel

/-! The retained base product's chart, centre and exact factor data are
chosen once together. Consumers can project the old existential regularity
result, or retain this record to state index laws on the identical chart.
No choice is made after inspecting isolation. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open Floer Floer.V4 GraphCoefficients OrdinaryStageBase TrineReindex NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.PSS JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  (δ : ℝ)

local notation "D" => (F.data aL)
local notation "Chord" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

/-- The factor data must be retained from the construction, before erasing
them in the old weak existential statement. The named graph chart is
definitionally the exact normalized product of these fields. -/
structure RetainedBaseProductChoice (i o : Chord) (u : Strip (P.data ∅) i o) where
  localChart : ∀ v, StripSectionChart D (localBaseChord G φ F aL P v i)
    (localBaseChord G φ F aL P v o) 4 δ
  localCenter : ∀ v, StripW1p δ (localChart v).planes 4
  local_hasFDerivAt : ∀ v, HasFDerivAt (localChart v).sectionMap
    (fderiv ℝ (localChart v).sectionMap (localCenter v)) (localCenter v)
  local_onto : ∀ v, Surjective (fderiv ℝ (localChart v).sectionMap (localCenter v))
  localModel : ∀ v, LocalSectionInitialModel (localBaseStrip G φ F aL P v u)
    (localChart v) (localCenter v)
  radius : V → ℝ
  radius_pos : ∀ v, 0 < radius v
  property :
    let C := baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
      (fun v ↦ localBaseChord G φ F aL P v i) (fun v ↦ localBaseChord G φ F aL P v o)
      localChart radius radius_pos (P.data ∅) i o
    let x := (baseStripNormalizedSource G φ radius radius_pos δ
      (fun v ↦ (localChart v).planes) 4).symm localCenter
    C.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
      x ∈ C.core ∧ C.map x = u.map ∧ C.sectionMap x = 0 ∧
      HasFDerivAt C.sectionMap (fderiv ℝ C.sectionMap x) x ∧
      Surjective (fderiv ℝ C.sectionMap x)

variable {G φ F aL P δ}

/-- The retained graph chart, not another witness from a bare existential. -/
def RetainedBaseProductChoice.chart
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) :
    StripSectionChart (P.data ∅) i o 4 δ :=
  baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
    (fun v ↦ localBaseChord G φ F aL P v i) (fun v ↦ localBaseChord G φ F aL P v o)
    Q.localChart Q.radius Q.radius_pos (P.data ∅) i o

/-- The center in these same normalized graph coordinates. -/
def RetainedBaseProductChoice.center
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) :
    StripW1p δ Q.chart.planes 4 :=
  (baseStripNormalizedSource G φ Q.radius Q.radius_pos δ
    (fun v ↦ (Q.localChart v).planes) 4).symm Q.localCenter

variable (G φ F aL P) in
/-- The single initial retained product choice. Its inputs are exactly the
original pair acceptance and off-center regularity; no index or isolation
is consulted. -/
def retainedBaseProductChoice
    {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    (hOff : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output), u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ))
    (i o : Chord) (u : Strip (P.data ∅) i o) : RetainedBaseProductChoice G φ F aL P δ i o u :=
  Classical.choice (by
    obtain ⟨c, x, hLocal, r, hr, hReal, hb, hMap, hz, hFD, hO⟩ :=
      exists_initial_baseProductSection_with_models G φ F aL hAcc hOff P i o u
    exact ⟨⟨c, x, fun v ↦ (hLocal v).2.2.2.2.1, fun v ↦ (hLocal v).2.2.2.2.2.1,
      fun v ↦ (hLocal v).2.2.2.2.2.2, r, hr, hReal, hb, hMap, hz, hFD, hO⟩⟩)

/-- The old regularity clauses hold for the same named chart and named
center. Existing theorem bodies can project this record without changing
their public statement. -/
theorem RetainedBaseProductChoice.spec
    {i o : Chord} {u : Strip (P.data ∅) i o}
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u) :
    Q.chart.SectionRealized (P.data ∅) i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) ∧
    Q.center ∈ Q.chart.core ∧ Q.chart.map Q.center = u.map ∧ Q.chart.sectionMap Q.center = 0 ∧
    HasFDerivAt Q.chart.sectionMap (fderiv ℝ Q.chart.sectionMap Q.center) Q.center ∧
    Surjective (fderiv ℝ Q.chart.sectionMap Q.center) := Q.property

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.retainedBaseProductChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.retainedBaseProductChoice

/-- info: 'JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.RetainedBaseProductChoice.spec
