module

public import JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
public import JainFirst.Unconditional.Extraction.UnaryStability
public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
import all JainFirst.NativeInterface.V2.UnaryStripRealizationGeometry
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.NativeInterface.V2.UnaryMarkedDataReadback
import all JainFirst.NativeInterface.V2.UnaryConfigurationStripTopology
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis

/-!
# A unary native geometry on one retained strip datum

Only the designated unary pair is used. The auxiliary ordered pairs use the
same datum, and the published block construction supplies unused higher
arities. The auxiliary parity is zero; no index-parity claim is made for it.
The actual unary datum, expansion, filled maps, energies, signed integral
classes and quotient topology are retained.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeRetainedUnaryGeometry

open Floer NativeInterface.V2 Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (L : O → Set M) (Q : StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

/-- A fixed construction from the retained datum, with no second datum selection. -/
def geometry : NativeInterface.Geometry (form := form) L where
  pairData := fun _ _ ↦ Q
  polygonData := blockPolygonFamily (fun _ _ ↦ Q) J hJ
  expand n X d := explicitPolygonExpansion
    (blockPolygonFamily (fun _ _ ↦ Q) J hJ n X d)
  degree := fun _ _ _ ↦ 0

private theorem geometry_eq_blockFloerGeometry :
    geometry L Q J hJ =
      blockFloerGeometry (fun _ _ ↦ Q) J hJ (fun _ _ _ ↦ 0) := by
  unfold geometry blockFloerGeometry
  rfl

@[simp] theorem geometry_pairData (a b : O) :
    (geometry L Q J hJ).pairData a b = Q := rfl

/-- Every unary marked domain uses the actual strip equation and its explicit expansion. -/
theorem markedStripData : UnaryMarkedStripData (geometry L Q J hJ) := by
  intro a b d
  change unaryMarkedData (geometry L Q J hJ) ![a, b] d =
    ⟨UnaryStrip.polygonData Q d,
      explicitPolygonExpansion (UnaryStrip.polygonData Q d)⟩
  rw [geometry_eq_blockFloerGeometry L Q J hJ]
  exact blockFloerGeometry_unaryMarkedData (fun _ _ ↦ Q) J hJ
    (fun _ _ _ ↦ 0) ![a, b] d

/-- The native quotient of the same datum is its original strip translation quotient. -/
def quotientHomeomorph (a b : O) (input output : HamiltonianChord Q (L a) (L b))
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) :
    (geometry L Q J hJ).Moduli ![a, b]
      (unaryInputs (geometry L Q J hJ) a b input) output ≃ₜ StripModuli input output :=
  unaryConfigurationModuliHomeomorph (geometry L Q J hJ) a b input output
    (markedStripData L Q J hJ a b) UnaryStrip.canonicalDomain hLa hLb

/-- The same construction satisfies the full map/energy/class realization contract. -/
theorem realization (a b : O) (hLa : IsClosed (L a)) (hLb : IsClosed (L b)) :
    UnaryStripRealization (geometry L Q J hJ) a b :=
  unaryStripRealization_of_actualMarkedData (geometry L Q J hJ) a b
    (markedStripData L Q J hJ a b) UnaryStrip.canonicalDomain hLa hLb

/-- The actual filled representative, read in its original compactified strip coordinates. -/
def strip (a b : O) (input output : HamiltonianChord Q (L a) (L b))
    (u : (geometry L Q J hJ).Configurations ![a, b]
      (unaryInputs (geometry L Q J hJ) a b input) output) :
    {v : Floer.Strip Q input output // v.Nonstationary} :=
  unaryConfigurationStrip (geometry L Q J hJ) a b input output
    (markedStripData L Q J hJ a b) u

/-- The actual quotient homeomorphism sends the actual configuration to its readback strip. -/
theorem quotientHomeomorph_apply (a b : O)
    (input output : HamiltonianChord Q (L a) (L b))
    (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (u : (geometry L Q J hJ).Configurations ![a, b]
      (unaryInputs (geometry L Q J hJ) a b input) output) :
    quotientHomeomorph L Q J hJ a b input output hLa hLb
      (moduliPoint (geometry L Q J hJ) ![a, b]
        (unaryInputs (geometry L Q J hJ) a b input) output u) =
      stripPoint Q input output (strip L Q J hJ a b input output u) := by
  unfold quotientHomeomorph strip unaryConfigurationModuliHomeomorph
  unfold unaryConfigurationModuliMap moduliPoint JainFirst.NativeInterface.V2.stripPoint
  rfl

/-- Physical maps, energy and the full signed integral class are preserved simultaneously. -/
theorem strip_readback (a b : O) (input output : HamiltonianChord Q (L a) (L b))
    (u : (geometry L Q J hJ).Configurations ![a, b]
      (unaryInputs (geometry L Q J hJ) a b input) output) :
    let v := strip L Q J hJ a b input output u
    v.val.map = u.val.2.map.comp (UnaryStrip.expandedUnaryStripSlice u.val.1) ∧
    v.val.energy = u.val.2.solution.energy ∧
    (geometry L Q J hJ).configurationClass ![a, b]
      (unaryInputs (geometry L Q J hJ) a b input) output u =
        signedSquareClass L a b v.val.map v.val.atLower v.val.atUpper ∧
    EqOn (stripMap v.val.map)
      (u.val.2.solution.toFun ∘ UnaryStrip.unaryFullStripChart u.val.1) closedStrip := by
  obtain ⟨hm, he, hc, hp⟩ := unaryConfigurationStrip_readback
    (geometry L Q J hJ) a b input output (markedStripData L Q J hJ a b) u
  exact ⟨hm, he, hc.trans
    (signedSquareClass_eq_stripClassWithLabels (geometry L Q J hJ) a b _).symm, hp⟩

/-- The native extraction stability input follows for these exact unary data. -/
theorem componentStable (Jlabel : O → SmoothAlmostComplexStructure I M) :
    UnaryComponentStable (geometry L Q J hJ) Jlabel :=
  unaryComponentStable_of_markedStripData (markedStripData L Q J hJ)

end JainFirst.Unconditional.NativeRetainedUnaryGeometry
