module

public import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineChart
public import JainFirst.Unconditional.NativeInteriorCharts.ClassOpen
public import JainFirst.Unconditional.NativeInteriorCharts.StratumTransport
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine
public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Floer.PolygonGluing
import all JainFirst.Floer.StripTopologyCore

/-! The exact local-S class-B full index-two stratum with the original
strip quotient topology is the paper's native one-dimensional polygon
stratum. Only the already selected packet is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineReindex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "L" => stripLabels globalTrine globalEquators

variable {ε rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters)
  (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
  (B : NativeInterface.RelativeClass L)

local notation "Datum" => F.data aL
local notation "Geom" => NativeRetainedUnaryGeometry.Trine.geometry F aL
local notation "UnaryQ" => NativeRetainedUnaryGeometry.Trine.quotientHomeomorph F aL input output
local notation "χ" => unaryInputs Geom false true input
local notation "N" => Subtype (fun u : Floer.Strip (D := Datum) input output ↦ Floer.Strip.Nonstationary u)

/-- This is the pullback of the literal signed class-B fibre under the
original retained unary polygon-to-strip quotient homeomorphism. -/
def retained_trine_native_class_subspace :
    Set (Floer.StripModuli input output) :=
  {q | (Geom).moduliClass ![false,true] χ output ((UnaryQ).symm q) = B}

/-- The two original embedded local branes make the full signed class
locally constant in the native strip quotient topology. -/
theorem isOpen_retained_trine_native_class_subspace :
    IsOpen (retained_trine_native_class_subspace F aL input output B) := by
  let B₀ := trineArcBrane false
  let B₁ := trineArcBrane true
  let : B₀.model.Boundaryless := trineArcBrane_boundaryless false
  let : B₁.model.Boundaryless := trineArcBrane_boundaryless true
  let : IsManifold B₀.model ∞ B₀.carrier := trineArcBrane_isManifold false
  let : IsManifold B₁.model ∞ B₁.carrier := trineArcBrane_isManifold true
  let j₀' := trineArcBrane_isSmoothEmbedding false
  let j₁' := trineArcBrane_isSmoothEmbedding true
  have hl : globalTrine = range B₀.embedding := (trineArcBrane_support false).symm
  have hu : globalEquators = range B₁.embedding := (trineArcBrane_support true).symm
  have hv₀ : output.val chordStart ∈ range B₀.embedding := hl ▸ output.property.1
  have hv₁ : output.val chordFinish ∈ range B₁.embedding := hu ▸ output.property.2.1
  let : Nonempty B₀.carrier := ⟨hv₀.choose⟩
  let : Nonempty B₁.carrier := ⟨hv₁.choose⟩
  let : Nonempty TrineProduct := ⟨output.val chordStart⟩
  let e : SmoothEmbedding I₃ 𝓘(ℝ,Fin 3 → Vec3) ∞ TrineProduct (Fin 3 → Vec3) :=
    ⟨⟨trineSpatialInclusion,trineSpatialInclusion_isImmersion.contMDiff⟩,
      ⟨trineSpatialInclusion_isImmersion,trineSpatialInclusion_isometry.isEmbedding⟩⟩
  let j₀ : SmoothEmbedding B₀.model I₃ ∞ B₀.carrier TrineProduct :=
    ⟨⟨B₀.embedding,j₀'.contMDiff⟩,j₀'⟩
  let j₁ : SmoothEmbedding B₁.model I₃ ∞ B₁.carrier TrineProduct :=
    ⟨⟨B₁.embedding,j₁'.contMDiff⟩,j₁'⟩
  obtain ⟨R,_⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding e j₀ j₁
  have hR : Nonempty (SquareNeighborhoodRetracts TrineProduct (Fin 3 → Vec3)
      globalTrine globalEquators) := by
    rw [hl,hu]
    exact ⟨R⟩
  obtain ⟨R⟩ := hR
  exact isOpen_nativeQuotient_class_fibre (D := Geom) (a := false) (b := true)
    (input := input) (output := output) R isCompact_globalTrine isCompact_globalEquators
    (NativeRetainedUnaryGeometry.Trine.markedStripData F aL false true)
    Floer.UnaryStrip.canonicalDomain B

/-- Membership in the pulled-back class fibre is exactly the genuine
full signed class of the original strip, not a new class predicate. -/
theorem stripPoint_mem_retained_trine_native_class_subspace (u : N) :
    stripPoint Datum input output u ∈ retained_trine_native_class_subspace F aL input output B ↔
      u.val.polygonClass = B := by
  have hc := unaryQuotient_moduliClass_eq_stripClass (D := Geom) (a := false) (b := true)
    (input := input) (output := output)
    (NativeRetainedUnaryGeometry.Trine.markedStripData F aL false true)
    Floer.UnaryStrip.canonicalDomain isCompact_globalTrine.isClosed isCompact_globalEquators.isClosed u
  change (Geom).moduliClass ![false,true] χ output ((UnaryQ).symm (stripPoint Datum input output u)) =
    stripClassWithLabels Geom false true u.val at hc
  change (Geom).moduliClass ![false,true] χ output ((UnaryQ).symm (stripPoint Datum input output u)) = B ↔ _
  rw [hc, ← NativeRetainedUnaryGeometry.Trine.class_transport F aL u.val]

variable {input output}

/-- The actual whole-state spatial Fredholm index at the selected
weight, in a certified transport of this same physical strip. -/
def RetainedTrineActualFullIndexTwo (u : Strip Datum input output) (δ : ℝ) : Prop :=
  ∃ T : StripProductTransport (trineSpatialIndexedMap u.map),
    (∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) j) (T.coords j).matrix) ∧
    TrineSpatialSectionHasIndex u T δ 2

/-- Every real representative detects the full index behind its own native
orbit. Conversely, the locally one-dimensional orbit forces index two in
the actual spatial section; no cap or new regularity is supplied. -/
theorem retained_trine_representative_localInterval_iff_index_two
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (u : N)
    {S : Set (Floer.StripModuli input output)} (hS : IsOpen S)
    (huS : stripPoint Datum input output u ∈ S) :
    LocalOpenModel (⟨stripPoint Datum input output u,huS⟩ : S) ℝ ↔
      RetainedTrineActualFullIndexTwo F aL u.val δ := by
  constructor
  · intro h
    obtain ⟨_, hAcc, _⟩ := originalLocalPacket_nativeFields ε hε hπ rate δ F aL hPacket
    have hSmooth : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) Iπ ∞
        (stripMap (trineSpatialIndexedMap u.val.map)) Floer.closedStrip :=
      contMDiff_toPi.comp_contMDiffOn u.val.smooth
    obtain ⟨T,hCert⟩ := exists_stripProductTransport_certified
      (trineSpatialIndexedMap u.val.map) hSmooth
    obtain ⟨n,hIndex⟩ := trineHeight_actualIndex_of_pairAcceptance hε hπ F aL hAcc u.val T hCert
    have hI := (retained_trine_localInterval_iff_actualIndex_two F aL hPacket
      u.val u.property T hCert hIndex hS huS).1 h
    exact ⟨T,hCert,hI ▸ hIndex⟩
  · rintro ⟨T,hCert,hIndex⟩
    exact (retained_trine_localInterval_iff_actualIndex_two F aL hPacket
      u.val u.property T hCert hIndex hS huS).2 rfl

variable (input output)

local notation "S" => retained_trine_native_class_subspace F aL input output B

/-- The class-B native orbit points of full index two at the original
weight, with both original induced topologies (class and index stratum). -/
abbrev RetainedTrineFullIndexTwoClass (δ : ℝ) :=
  {q : S // ∃ u : N, stripPoint Datum input output u = q.val ∧
    RetainedTrineActualFullIndexTwo F aL u.val δ}

/-- On the actual full class, the native one-dimensional condition is
equivalent to full Fredholm index two of the retained local-S section. -/
theorem retained_trine_class_interval_iff_index_two
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (q : S) :
    LocalOpenModel q ℝ ↔
      ∃ u : N, stripPoint Datum input output u = q.val ∧
        RetainedTrineActualFullIndexTwo F aL u.val δ := by
  have hS := isOpen_retained_trine_native_class_subspace F aL input output B
  have here (u : N) (hu : stripPoint Datum input output u = q.val) :
      LocalOpenModel q ℝ ↔ RetainedTrineActualFullIndexTwo F aL u.val δ := by
    have hm : stripPoint Datum input output u ∈ S := hu.symm ▸ q.property
    have h := retained_trine_representative_localInterval_iff_index_two F aL hPacket u hS hm
    have hq : (⟨stripPoint Datum input output u,hm⟩ : S) = q := Subtype.ext hu
    rwa [hq] at h
  constructor
  · intro h
    obtain ⟨u,hu⟩ := Quotient.exists_rep q.val
    exact ⟨u,hu,(here u hu).1 h⟩
  · rintro ⟨u,hu,hI⟩
    exact (here u hu).2 hI

/-- The exact native local-S homeomorphism for every original pair of
full chords and every full signed class. It is the restriction of the
same originally selected unary identification, not a new chart map. -/
def retainedTrineFullIndexTwoClassHomeomorph
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) :
    RetainedTrineFullIndexTwoClass F aL input output B δ ≃ₜ
      (Geom).OneDimensionalPolygons ![false,true] χ output B :=
  (classwiseLocalIntervalHomeomorph UnaryQ ((Geom).moduliClass ![false,true] χ output) B
    (fun q ↦ ∃ u : N, stripPoint Datum input output u = q.val ∧
      RetainedTrineActualFullIndexTwo F aL u.val δ)
    (retained_trine_class_interval_iff_index_two F aL input output B hPacket)).symm

/-- Forgetting both strata reads back the very same original unary
homeomorphism on its actual class-B moduli point. -/
theorem retainedTrineFullIndexTwoClassHomeomorph_apply_original
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (q : RetainedTrineFullIndexTwoClass F aL input output B δ) :
    ((retainedTrineFullIndexTwoClassHomeomorph F aL input output B hPacket q).val).val =
      (UnaryQ).symm q.val.val := rfl

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.isOpen_retained_trine_native_class_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.isOpen_retained_trine_native_class_subspace

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_trine_representative_localInterval_iff_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_trine_representative_localInterval_iff_index_two

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_trine_class_interval_iff_index_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_trine_class_interval_iff_index_two

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph_apply_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retainedTrineFullIndexTwoClassHomeomorph_apply_original

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.stripPoint_mem_retained_trine_native_class_subspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.stripPoint_mem_retained_trine_native_class_subspace
