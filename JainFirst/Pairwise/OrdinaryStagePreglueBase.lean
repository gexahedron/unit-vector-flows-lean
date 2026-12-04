module

public import JainFirst.Pairwise.OrdinaryStagePreglue
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.NativeLabelEquiv
public import JainFirst.Pairwise.TrineReindexedStrips
public import JainFirst.Pairwise.GraphVertexProductData
public import JainFirst.Unconditional.PSS.NarySplitStrips
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.TrineReindexedStrips
import all JainFirst.Unconditional.PSS.NarySplitStrips
import all JainFirst.Unconditional.PSS.NarySplitChords

/-!
# Pregluing the protected base and every stage of the same family

The empty stage is the literal vertex product of the retained local datum.
Restrict both original strips to their original vertex blocks, use the
simultaneous trine chart at each shared local chord, and assemble the
resulting compactified maps. Finiteness of the vertex set supplies one neck
threshold. The result retains the entire original graph maps on both tails,
the full exterior chords, both curved traces and the original equation off
the neck. No base-product nondegeneracy or regularity certificate is assumed.

Combined with the nonempty-stage construction, this supplies the physical
preglue for every stage of every member of `OrdinaryStageFamily`, including
the protected base. It supplies no analytic Newton correction or collar.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 TrineReindex NativeTorusWeights
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The retained local simultaneous chart is selected from the middle chord
before either strip or the neck parameter. -/
structure LocalChartAt (A : StripData trineProductForm)
    (middle : HamiltonianChord A (nativeLabels false) (nativeLabels true)) where
  chart : PartialDiffeomorph I₃ 𝓘(ℝ, TrineAmbient.TrineArcFibre)
    TrineProduct TrineAmbient.TrineArcFibre ∞
  center_mem : middle.val chordStart ∈ chart.source
  lowerPlane : Submodule ℝ TrineAmbient.TrineArcFibre
  upperPlane : Submodule ℝ TrineAmbient.TrineArcFibre
  center_zero : chart (middle.val chordStart) = 0
  center_frame : partialChartFrame chart (middle.val chordStart) center_mem =
    tangentSpaceCastModel I₃ (middle.val chordStart)
  lower_image : chart.toOpenPartialHomeomorph.IsImage (nativeLabels false) lowerPlane
  upper_image : chart.toOpenPartialHomeomorph.IsImage
    (chordFlow A 0 1 ⁻¹' nativeLabels true) upperPlane

/-- The local chart is derived from the actual height, without an accepted
strip packet or a separate nondegeneracy premise. -/
theorem nonempty_localChartAt (A : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, A.hamiltonian (t, x) = TrineAmbient.firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (middle : HamiltonianChord A (nativeLabels false) (nativeLabels true)) :
    Nonempty (LocalChartAt A middle) := by
  let middle' := TrineAmbient.nativeLabelChordEquiv.symm middle
  obtain ⟨ψ, hx, Q₀, Q₁, hzero, hframe, hlo, hhi⟩ :=
    TrineAmbient.exists_normalized_prescribedHeightChordChart A ε hH hε hπ middle'
  rw [TrineAmbient.globalTrine_eq_nativeLabels] at hlo
  rw [TrineAmbient.globalEquators_eq_nativeLabels] at hhi
  exact ⟨⟨ψ, hx, Q₀, Q₁, hzero, hframe, hlo, hhi⟩⟩

/-- Full-map physical preglue properties of one original local native pair. -/
structure LocalPhysicalPreglue (A : StripData trineProductForm)
    {input middle output : HamiltonianChord A (nativeLabels false) (nativeLabels true)}
    (u : Strip A middle output) (v : Strip A input middle) (R : ℝ)
    (m : C(Square, TrineProduct)) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap m) Floer.closedStrip
  atOutput : ∀ t : ChordInterval, m (chordStart, t) = output.val t
  atInput : ∀ t : ChordInterval, m (chordFinish, t) = input.val t
  atLower : ∀ t : ChordInterval, m (t, chordStart) ∈ nativeLabels false
  atUpper : ∀ t : ChordInterval, m (t, chordFinish) ∈ nativeLabels true
  left : ∀ z ∈ Floer.closedStrip, z.1 ≤ -1 → stripMap m z = stripMap u.map (z + (R, 0))
  right : ∀ z ∈ Floer.closedStrip, 1 ≤ z.1 → stripMap m z = stripMap v.map (z - (R, 0))
  off_neck : ∀ z ∈ Floer.openStrip, 1 < |z.1| → stripResidual A m z = 0

/-- Preglue in the already retained chart, and keep the literal interior
formula together with the original full physical properties. -/
theorem eventually_localPhysicalPreglue_in_chart (A : StripData trineProductForm)
    (input middle output : HamiltonianChord A (nativeLabels false) (nativeLabels true))
    (c : LocalChartAt A middle)
    (u : Strip A middle output) (v : Strip A input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, TrineProduct),
      EqOn (stripMap m)
        (chordFlowChartPreglue A isSymplectic_trineProductForm u v c.chart R) Floer.closedStrip ∧
      LocalPhysicalPreglue A u v R m := by
  filter_upwards [eventually_chordFlowChartPreglue_compactified A isSymplectic_trineProductForm
    u v c.chart c.center_mem c.center_zero c.lowerPlane c.upperPlane
    c.lower_image c.upper_image] with R hR
  obtain ⟨m, hm, hs, ho, hi, hl, hu⟩ := hR
  refine ⟨m, hm, ⟨hs, ho, hi, hl, hu, ?_, ?_, ?_⟩⟩
  · intro z hz hleft
    exact (hm hz).trans (chordFlowChartPreglue_left A isSymplectic_trineProductForm
      u v c.chart R hz hleft)
  · intro z hz hright
    exact (hm hz).trans (chordFlowChartPreglue_right A isSymplectic_trineProductForm
      u v c.chart R hz hright)
  · exact fun z hz hneck ↦ chordFlowChartPreglue_residual_zero_off_neck
      A isSymplectic_trineProductForm u v c.chart R m hm hz hneck

/-- The retained local height supplies the chart and its physical preglue
without an analytic acceptance premise. -/
theorem eventually_localPhysicalPreglue (A : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, A.hamiltonian (t, x) = TrineAmbient.firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (input middle output : HamiltonianChord A (nativeLabels false) (nativeLabels true))
    (u : Strip A middle output) (v : Strip A input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, TrineProduct), LocalPhysicalPreglue A u v R m := by
  let c := Classical.choice (nonempty_localChartAt A ε hH hε hπ middle)
  filter_upwards [eventually_localPhysicalPreglue_in_chart A input middle output c u v]
    with R hR
  obtain ⟨m, _, hm⟩ := hR
  exact ⟨m, hm⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "M" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D

/-- The common physical conclusion, independent of which stage construction
supplies the map. All ends and sides are those of the original datum A. -/
def FullPhysicalPreglue {A : StripData σ} {s : Finset E}
    {input middle output : mixedStageChord G A s}
    (u : Strip A middle output) (v : Strip A input middle) (R : ℝ)
    (m : C(Square, M)) : Prop :=
  ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap m) Floer.closedStrip ∧
  (∀ t : ChordInterval, m (chordStart, t) = output.val t) ∧
  (∀ t : ChordInterval, m (chordFinish, t) = input.val t) ∧
  (∀ t : ChordInterval, m (t, chordStart) ∈ G.vertexConstraint) ∧
  (∀ t : ChordInterval, m (t, chordFinish) ∈ edgeStage s) ∧
  (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 → stripMap m z = stripMap u.map (z + (R, 0))) ∧
  (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 → stripMap m z = stripMap v.map (z - (R, 0))) ∧
  (∀ z ∈ Floer.openStrip, 1 < |z.1| → stripResidual A m z = 0)

variable {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL)

/-- The exact zero-offset Hamiltonian splitting of the protected base. -/
theorem base_hamiltonian_split : ∀ t x, (P.data ∅).hamiltonian (t, x) =
    (0 : ℝ) + ∑ j : V, (piData (F.data aL)).hamiltonian
      (t, blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j x) := by
  intro t x
  rw [P.base, GraphCoefficients.vertexProductStripData_hamiltonian, zero_add]

/-- The exact original complex-structure splitting, with every dart retained. -/
theorem base_structure_split : ∀ (t : ℝ) (x : M) (w : TangentSpace Iₛ x) (j : V)
    (i : Fin 3), (P.data ∅).complexStructure.tangentEndomorphism (t, x) w
      (Unconditional.PSS.vertexDartEquiv G φ ⟨j, i⟩) =
    (piData (F.data aL)).complexStructure.tangentEndomorphism
      (t, blockRestrict (Unconditional.PSS.vertexDartEquiv G φ) j x)
      (fun k ↦ w (Unconditional.PSS.vertexDartEquiv G φ ⟨j, k⟩)) i := by
  intro t x w j i
  rw [P.base]
  exact GraphCoefficients.vertexProductStripData_structure G φ (fun _ ↦ F.data aL) t x w j i

/-- The actual original local chord, with its full time parametrization. -/
def baseChord (j : V) (x : mixedStageChord G (P.data ∅) ∅) :
    HamiltonianChord (F.data aL) (nativeLabels false) (nativeLabels true) :=
  tupleChord (F.data aL)
    (chordRestrict (Unconditional.PSS.vertexDartEquiv G φ) (fun _ : V ↦ piData (F.data aL))
      (P.data ∅) (base_hamiltonian_split G φ P)
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) j x)

/-- Restriction of the original full strip, including its finite energy. -/
def baseStrip (j : V) {input output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) input output) :
    Strip (F.data aL) (baseChord G φ P j input) (baseChord G φ P j output) :=
  tupleStrip (F.data aL)
    (blockStrip (Unconditional.PSS.vertexDartEquiv G φ) (fun _ : V ↦ piData (F.data aL))
      (P.data ∅) (base_hamiltonian_split G φ P) (base_structure_split G φ P)
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) j u)

/-- The full original middle chord fixes all vertex charts, once, before the
two strips and before every neck parameter. -/
def baseChart (middle : mixedStageChord G (P.data ∅) ∅) (j : V) :
    LocalChartAt (F.data aL) (baseChord G φ P j middle) :=
  Classical.choice (nonempty_localChartAt (F.data aL) ε (F.height aL)
    P.local_pos P.local_lt_pi (baseChord G φ P j middle))

/-- The literal original-dart assembly of the local pregluing formulas in
the retained vertex charts. This map involves no neck-dependent chart choice. -/
def basePreglueFormula {input middle output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (R : ℝ) (z : Point) : M :=
  blockAssemble (Unconditional.PSS.vertexDartEquiv G φ) (fun j ↦ toPi
    (chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm
      (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R z))

/-- A constructed base preglue retains the actual local maps, their literal
chart formulas, and the exact full-dart reassembly as mathematical data. -/
structure BasePregluePacket {input middle output : mixedStageChord G (P.data ∅) ∅}
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) (R : ℝ) where
  localMap : V → C(Square, TrineProduct)
  local_map_eq : ∀ j, EqOn (stripMap (localMap j))
    (chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm
      (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R) Floer.closedStrip
  local_properties : ∀ j, LocalPhysicalPreglue (F.data aL)
    (baseStrip G φ P j u) (baseStrip G φ P j v) R (localMap j)
  map : C(Square, M)
  map_eq_assembly : map = assembleMapC (Unconditional.PSS.vertexDartEquiv G φ) (fun j ↦ piMap (localMap j))
  physical : FullPhysicalPreglue G u v R map

/-- The entire physical strip map is the named formula in the charts fixed
by the original middle chord. No reconstruction from a tail-only statement is needed. -/
theorem BasePregluePacket.map_formula
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    (C : BasePregluePacket G φ P u v R) :
    EqOn (stripMap C.map) (basePreglueFormula G φ P u v R) Floer.closedStrip := by
  intro z hz
  rw [C.map_eq_assembly]
  change blockAssemble (Unconditional.PSS.vertexDartEquiv G φ) (fun j ↦ toPi (stripMap (C.localMap j) z)) =
    blockAssemble (Unconditional.PSS.vertexDartEquiv G φ) (fun j ↦ toPi
      (chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R z))
  congr 1
  funext j
  exact congrArg toPi (C.local_map_eq j hz)

/-- The exact vertex-product construction at the same family's protected
base stage. Its retained charts, strip projections and assembled map keep
every original dart and the same literal interior formula. -/
theorem eventually_basePregluePacket
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) :
    ∀ᶠ R : ℝ in atTop, Nonempty (BasePregluePacket G φ P u v R) := by
  let ι := Unconditional.PSS.vertexDartEquiv G φ
  let A := fun _ : V ↦ piData (F.data aL)
  have hH := base_hamiltonian_split G φ P
  have hJ := base_structure_split G φ P
  let U := fun j ↦ baseStrip G φ P j u
  let Vv := fun j ↦ baseStrip G φ P j v
  have hEach : ∀ j : V, ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, TrineProduct),
      EqOn (stripMap m)
        (chordFlowChartPreglue (F.data aL) isSymplectic_trineProductForm
          (U j) (Vv j) (baseChart G φ P middle j).chart R) Floer.closedStrip ∧
      LocalPhysicalPreglue (F.data aL) (U j) (Vv j) R m := by
    intro j
    exact eventually_localPhysicalPreglue_in_chart (F.data aL)
      (baseChord G φ P j input) (baseChord G φ P j middle) (baseChord G φ P j output)
      (baseChart G φ P middle j) (U j) (Vv j)
  filter_upwards [eventually_all.2 hEach] with R hR
  choose m₀ hmEq hm₀ using hR
  let n := fun j ↦ piMap (m₀ j)
  let m := assembleMapC ι n
  have hn : ∀ j, ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel (Fin 3)) ∞
      (stripMap (n j)) Floer.closedStrip := fun j ↦ piMap_smooth (hm₀ j).smooth
  have hm : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap m) Floer.closedStrip :=
    assembleMapC_smooth ι hn
  have hread (j : V) (q : Square) : blockRestrict ι j (m q) = n j q :=
    congrArg (fun f : C(Square, Fin 3 → UnitSphere) ↦ f q) (blockMapC_assemble ι n j)
  have hleft (z : Point) (hz : z ∈ Floer.closedStrip) (hside : z.1 ≤ -1) :
      stripMap m z = stripMap u.map (z + (R, 0)) := by
    funext d
    obtain ⟨⟨j, i⟩, rfl⟩ := ι.surjective d
    change (blockRestrict ι j (stripMap m z)) i = _
    rw [show blockRestrict ι j (stripMap m z) = stripMap (n j) z from
      hread j (stripParameter z.1, chordParameter z.2)]
    change toPi (stripMap (m₀ j) z) i = _
    rw [(hm₀ j).left z hz hside]
    change toPi (toTuple (blockRestrict ι j (stripMap u.map (z + (R, 0))))) i = _
    rw [toPi_toTuple]
    rfl
  have hright (z : Point) (hz : z ∈ Floer.closedStrip) (hside : 1 ≤ z.1) :
      stripMap m z = stripMap v.map (z - (R, 0)) := by
    funext d
    obtain ⟨⟨j, i⟩, rfl⟩ := ι.surjective d
    change (blockRestrict ι j (stripMap m z)) i = _
    rw [show blockRestrict ι j (stripMap m z) = stripMap (n j) z from
      hread j (stripParameter z.1, chordParameter z.2)]
    change toPi (stripMap (m₀ j) z) i = _
    rw [(hm₀ j).right z hz hside]
    change toPi (toTuple (blockRestrict ι j (stripMap v.map (z - (R, 0))))) i = _
    rw [toPi_toTuple]
    rfl
  refine ⟨⟨m₀, hmEq, hm₀, m, rfl, ?_⟩⟩
  refine ⟨hm, ?_, ?_, ?_, ?_, hleft, hright, ?_⟩
  · intro t
    funext d
    obtain ⟨⟨j, i⟩, rfl⟩ := ι.surjective d
    change (blockRestrict ι j (m (chordStart, t))) i = _
    rw [hread]
    change toPi (m₀ j (chordStart, t)) i = _
    rw [(hm₀ j).atOutput]
    change toPi (toTuple (blockRestrict ι j (output.val t))) i = _
    rw [toPi_toTuple]
    rfl
  · intro t
    funext d
    obtain ⟨⟨j, i⟩, rfl⟩ := ι.surjective d
    change (blockRestrict ι j (m (chordFinish, t))) i = _
    rw [hread]
    change toPi (m₀ j (chordFinish, t)) i = _
    rw [(hm₀ j).atInput]
    change toPi (toTuple (blockRestrict ι j (input.val t))) i = _
    rw [toPi_toTuple]
    rfl
  · intro t
    apply (mem_vertexConstraint_iff G φ _).mpr
    intro j
    rw [hread]
    exact (toPi_mem_piLabels false _).mpr ((hm₀ j).atLower t)
  · intro t
    apply (mem_base_torus G φ _).mpr
    intro j
    rw [hread]
    exact (toPi_mem_piLabels true _).mpr ((hm₀ j).atUpper t)
  · intro z hz hneck
    apply (stripEquation_blocks_iff ι A (P.data ∅) hH hJ hm hz).mpr
    intro j
    rw [show blockMapC ι j m = n j from blockMapC_assemble ι n j]
    apply (tupleMap_equation_iff (F.data aL) (hn j) hz).mp
    rw [show tupleMap (n j) = m₀ j from tupleMap_piMap (m₀ j)]
    exact (hm₀ j).off_neck z hz hneck

/-- Forget only the construction certificate after constructing the actual
base packet, keeping its same physical map. -/
theorem eventually_basePhysicalPreglue
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, M), FullPhysicalPreglue G u v R m := by
  filter_upwards [eventually_basePregluePacket G φ P input middle output u v] with R hR
  obtain ⟨C⟩ := hR
  exact ⟨C.map, C.physical⟩

/-- Every stage of the same family, including the protected base, has the
original full-map physical preglue for every actual matching broken pair. -/
theorem eventually_allStagePhysicalPreglue (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, M), FullPhysicalPreglue G u v R m := by
  by_cases hs : s = ∅
  · subst s
    exact eventually_basePhysicalPreglue G φ P input middle output u v
  · filter_upwards [eventually_selectedPhysicalPreglue G φ P hs input middle output u v]
      with R hR
    obtain ⟨m, hm⟩ := hR
    exact ⟨m, hm.2⟩

/-- One eventual threshold for a finite family of actual matching pairs
across arbitrary stages, with the original member and all maps retained. -/
theorem finite_allStage_family_threshold {ι : Type} [Finite ι] (s : ι → Finset E)
    (input middle output : ∀ j, mixedStageChord G (P.data (s j)) (s j))
    (u : ∀ j, Strip (P.data (s j)) (middle j) (output j))
    (v : ∀ j, Strip (P.data (s j)) (input j) (middle j)) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ j, ∃ m : C(Square, M),
      FullPhysicalPreglue G (u j) (v j) R m := by
  have hEach := fun j ↦ eventually_allStagePhysicalPreglue G φ P (s j)
    (input j) (middle j) (output j) (u j) (v j)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  exact ⟨max 0 T, le_max_left _ _, fun R hR ↦ hT R ((le_max_right _ _).trans hR)⟩

end JainFirst.Pairwise.OrdinaryStagePreglue
