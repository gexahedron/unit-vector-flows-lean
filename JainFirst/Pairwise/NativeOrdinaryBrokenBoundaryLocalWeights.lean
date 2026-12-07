module

public import JainFirst.Pairwise.TrineHeightGluingClassNative
public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

/-!
# Original local coefficients of every supplied regional correction

The local trine splice has an actual nonlinear tube before a right inverse
or a zero is chosen. Every state in that tube's coordinate region has the
same original relative class as its zero state: the radial tube homotopy
fixes both complete chord paths and preserves both compact boundary edges.
The already proved geometric comparison of the literal preglue with the
two components therefore gives the class sum, and hence the product of
their original native coefficients, at every sufficiently long neck.

The statements quantify over the literal nonlinear tube and every regional
state. They impose no inverse norm bound, norm-by-offset estimate, choice
of Newton range, or identity with an earlier correction. In particular a
supplied coherent correction may use a larger two-phase slice inverse
bound while retaining the original splice, chart, moving planes, weight
and alignments. The actual field and units are quantified after the neck.

An exact native recovery is read back only through equality of its map
with this same supplied physical map. It is not supplied with a class or
coefficient identity. The complete original broken-pair carrier is used
in the common-neck theorems; its finiteness follows from the same original
local packet without a new datum, weight, cap, or finite subcarrier.

No coherent correction family, native recovery, nonstationarity, collar,
or boundary coverage is constructed here. Any retained before-datum cap
proof remains with its original selection; this relative-homotopy
readout needs only nonnegativity of that unchanged weight.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryLocalWeights

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 TrineAmbient
open NativeBaseStage NativeTorusWeights NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞
local notation "Labels" => stripLabels globalTrine globalEquators
local notation "Class" => PolygonClass (TopCat.of P) Labels
local notation "NativeClass" => PolygonClass (TopCat.of P) nativeLabels
local notation "time" b => ite (b = true) (1 : ℝ) 0
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section RegionalState

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

/-- The original nonlinear tube data, with all geometric fields of `I`
retained. This type does not read `I.inverse_bound`. -/
abbrev TubeData (ℓ : ℝ) :=
  TrineGluingNonlinearTubeData L.component R.component ψ B
    I.left_alignment I.right_alignment I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius ℓ

/-- The original weighted completion on the same moving planes. -/
abbrev State (ℓ : ℝ) :=
  StripW1p δ
    (chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate ψ
      L.component.tube R.component.tube I.left_alignment I.right_alignment B ℓ) 4

variable {ℓ : ℝ}

/-- The literal compactified physical map of the supplied state. -/
def regionalMap (Z : TubeData I ℓ) (x : State I ℓ) : C(Square, P) :=
  Z.tube.map x

/-- Every state retains the full original output chord, including its ends. -/
theorem regionalMap_at_output (Z : TubeData I ℓ) (x : State I ℓ) (t : ChordInterval) :
    regionalMap I Z x (chordStart, t) = output.val t := by
  rw [regionalMap, Z.tube.map_at_start, Z.compact_literal,
    chordFlowSplicedCompactTube,
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_bot.symm, EReal.rec_bot,
    map_zero, ← L.component.tube.map_zero, L.component.map_zero]
  exact L.representative.atOutput t

/-- Every state retains the full original input chord, including its ends. -/
theorem regionalMap_at_input (Z : TubeData I ℓ) (x : State I ℓ) (t : ChordInterval) :
    regionalMap I Z x (chordFinish, t) = input.val t := by
  rw [regionalMap, Z.tube.map_at_finish, Z.compact_literal,
    chordFlowSplicedCompactTube,
    stripEndHomeomorph.symm_apply_eq.mpr stripEndHomeomorph_top.symm, EReal.rec_top,
    map_zero, ← R.component.tube.map_zero, R.component.map_zero]
  exact R.representative.atInput t

/-- The regional state has the two actual nonlinear physical traces. -/
theorem regionalMap_trace (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) (side : Bool) (s : ℝ) :
    stripMap (regionalMap I Z x) (s, time side) ∈ Labels side := by
  exact Z.tube.stripMap_mem_originalTrace_of_region hδ hx Labels
    (fun c r y hy hPlane ↦ Z.traces c r y
      (by simpa only [Z.radius_eq] using hy) hPlane) side s

/-- The same brane labels hold on both whole compact edges, including
their four corners; no boundary points are removed. -/
theorem regionalMap_boundary (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) (side : Bool) (c : ChordInterval) :
    regionalMap I Z x (c, if side then chordFinish else chordStart) ∈ Labels side := by
  let t : ChordInterval := if side then chordFinish else chordStart
  have hE := stripEndHomeomorph.apply_symm_apply c
  generalize he : stripEndHomeomorph.symm c = q at hE
  cases q using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot] at hE
    rw [← hE, regionalMap_at_output]
    cases side
    · exact output.property.1
    · exact output.property.2.1
  | top =>
    rw [stripEndHomeomorph_top] at hE
    rw [← hE, regionalMap_at_input]
    cases side
    · exact input.property.1
    · exact input.property.2.1
  | coe s =>
    rw [stripEndHomeomorph_coe] at hE
    rw [← hE]
    have ht : chordParameter (time side) = t := by
      cases side <;> apply projIcc_of_mem
    simpa only [stripMap, ht, t] using regionalMap_trace I hδ Z x hx side s

/-- The actual original signed integral class of this supplied physical square. -/
def regionalClass (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) : Class :=
  signedSquareClass Labels false true (regionalMap I Z x)
    (regionalMap_boundary I hδ Z x hx false) (regionalMap_boundary I hδ Z x hx true)

/-- The same physical square with the original native names for its two branes. -/
def nativeRegionalClass (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) : NativeClass :=
  signedSquareClass nativeLabels false true (regionalMap I Z x)
    (fun c ↦ by
      rw [← globalTrine_eq_nativeLabels]
      exact regionalMap_boundary I hδ Z x hx false c)
    (fun c ↦ by
      rw [← globalEquators_eq_nativeLabels]
      exact regionalMap_boundary I hδ Z x hx true c)

/-- Identity relabelling changes neither the square nor its orientation. -/
theorem nativeRegionalClass_eq_map (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) :
    nativeRegionalClass I hδ Z x hx = trineGluingNativeClassMap (regionalClass I hδ Z x hx) := by
  exact (trineGluingNativeClassMap_signedSquareClass (regionalMap I Z x)
    (regionalMap_boundary I hδ Z x hx false)
    (regionalMap_boundary I hδ Z x hx true)).symm

/-- Radial contraction is a homotopy through this same physical tube.
It fixes both full chords and preserves both complete labelled edges. -/
theorem exists_relative_zero_homotopy (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) :
    ∃ H : (regionalMap I Z 0).Homotopy (regionalMap I Z x),
      (∀ τ : unitInterval, (τ : ℝ) • x ∈ Z.tube.region) ∧
      (∀ (τ : unitInterval) (q : Square), H (τ, q) = regionalMap I Z ((τ : ℝ) • x) q) ∧
      (∀ τ t, H (τ, (chordStart, t)) = output.val t) ∧
      (∀ τ t, H (τ, (chordFinish, t)) = input.val t) ∧
      ∀ τ side c, H (τ, (c, if side then chordFinish else chordStart)) ∈ Labels side := by
  obtain ⟨H, hRegion, hRead⟩ := Z.tube.exists_spatialTube_radialHomotopy hx
  refine ⟨H, hRegion, hRead, ?_, ?_, ?_⟩
  · intro τ t
    rw [hRead]
    exact regionalMap_at_output I Z _ t
  · intro τ t
    rw [hRead]
    exact regionalMap_at_input I Z _ t
  · intro τ side c
    rw [hRead]
    exact regionalMap_boundary I hδ Z _ (hRegion τ) side c

/-- Every regional state has the class of the literal zero-state preglue.
No equation, inverse bound, or class-conservation hypothesis is used. -/
theorem regionalClass_eq_zero (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) :
    regionalClass I hδ Z x hx = regionalClass I hδ Z 0 Z.tube.zero_mem_region := by
  obtain ⟨H, _hRegion, _hRead, hOutput, hInput, hBoundary⟩ :=
    exists_relative_zero_homotopy I hδ Z x hx
  exact (signedSquareClass_eq_of_fixed_end_homotopy Labels false true
    (regionalMap I Z 0) (regionalMap I Z x)
    (regionalMap_boundary I hδ Z 0 Z.tube.zero_mem_region false)
    (regionalMap_boundary I hδ Z 0 Z.tube.zero_mem_region true)
    (regionalMap_boundary I hδ Z x hx false) (regionalMap_boundary I hδ Z x hx true)
    H output.val input.val (fun τ c ↦ hBoundary τ false c)
    (fun τ c ↦ hBoundary τ true c) hOutput hInput).symm

/-- Exact recovery of the same map identifies the actual original strip
class; it does not require a supplied class identity. -/
theorem recoveryClass_eq_regionalClass (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) (g : Strip D input output)
    (hg : g.map = regionalMap I Z x) :
    g.polygonClass = regionalClass I hδ Z x hx := by
  simpa only [regionalClass, hg] using g.polygonClass_eq_signedSquareClass

/-- The native coefficient is evaluated on that exact recovered map,
with the same field and native character. -/
theorem recoveryWeight_eq_regionalWeight (hδ : 0 ≤ δ) (Z : TubeData I ℓ) (x : State I ℓ)
    (hx : x ∈ Z.tube.region) (g : Strip D input output)
    (hg : g.map = regionalMap I Z x) {K : Type} [Field K] (lambda : Fin 3 → Kˣ) :
    nativeStripWeight lambda (nativeLabelStrip g) =
      nativePolygonWeight lambda (nativeRegionalClass I hδ Z x hx) := by
  unfold nativeStripWeight
  rw [← trineGluingNativeClassMap_polygonClass,
    recoveryClass_eq_regionalClass I hδ Z x hx g hg, nativeRegionalClass_eq_map]

end RegionalState

section OriginalPair

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  (S : TrineHeightIsolatedPairSplice L R)
  (I : TrineHeightGluingInverseFamily L R S.chart S.planes)

/-- The geometric preglue comparison gives one eventual neck for every
original tube and every regional state of this same pair. -/
theorem eventually_regionalClass_eq_add (hδ : 0 ≤ δ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (Z : TubeData I ℓ) (x : State I ℓ) (hx : x ∈ Z.tube.region),
      regionalClass I hδ Z x hx = L.representative.polygonClass + R.representative.polygonClass := by
  filter_upwards [eventually_trinePreglue_signedSquareClass_eq_add
    L.representative R.representative S.chart S.center_mem S.centered] with ℓ hClass Z x hx
  have hZero : regionalClass I hδ Z 0 Z.tube.zero_mem_region =
      L.representative.polygonClass + R.representative.polygonClass :=
    hClass (regionalMap I Z 0) Z.map_zero
      (regionalMap_at_output I Z 0) (regionalMap_at_input I Z 0)
      (regionalMap_boundary I hδ Z 0 Z.tube.zero_mem_region false)
      (regionalMap_boundary I hδ Z 0 Z.tube.zero_mem_region true)
  exact (regionalClass_eq_zero I hδ Z x hx).trans hZero

/-- The same eventual neck precedes every supplied state, coefficient
field and unit character. Both quotient weights are the original ones. -/
theorem eventually_regionalCoefficients (hδ : 0 ≤ δ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (Z : TubeData I ℓ) (x : State I ℓ) (hx : x ∈ Z.tube.region),
      regionalClass I hδ Z x hx = L.representative.polygonClass + R.representative.polygonClass ∧
      ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ),
        nativePolygonWeight lambda (nativeRegionalClass I hδ Z x hx) =
          trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
  filter_upwards [eventually_regionalClass_eq_add S I hδ] with ℓ hClass Z x hx
  refine ⟨hClass Z x hx, ?_⟩
  intro K _ lambda
  calc
    nativePolygonWeight lambda (nativeRegionalClass I hδ Z x hx) =
        nativePolygonWeight lambda (trineGluingNativeClassMap
          (L.representative.polygonClass + R.representative.polygonClass)) := by
      rw [nativeRegionalClass_eq_map, hClass Z x hx]
    _ = nativeStripWeight lambda (nativeLabelStrip L.representative) *
        nativeStripWeight lambda (nativeLabelStrip R.representative) := by
      rw [map_add, nativePolygonWeight_add,
        trineGluingNativeClassMap_polygonClass, trineGluingNativeClassMap_polygonClass]
      rfl
    _ = trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
      rw [L.trineModuliWeight_eq_representative lambda,
        R.trineModuliWeight_eq_representative lambda]

/-- Every exact recovery of a supplied regional map has the original
class sum and coefficient product. No recovery or coherent family is chosen. -/
theorem eventually_recoveryCoefficients (hδ : 0 ≤ δ) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (Z : TubeData I ℓ) (x : State I ℓ) (_hx : x ∈ Z.tube.region)
      (g : Strip D input output), g.map = regionalMap I Z x →
      g.polygonClass = L.representative.polygonClass + R.representative.polygonClass ∧
      ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ),
        nativeStripWeight lambda (nativeLabelStrip g) =
          trineModuliWeight lambda q₀.val * trineModuliWeight lambda q₁.val := by
  filter_upwards [eventually_regionalCoefficients S I hδ] with ℓ hCoefficients Z x hx g hg
  obtain ⟨hClass, hWeight⟩ := hCoefficients Z x hx
  refine ⟨(recoveryClass_eq_regionalClass I hδ Z x hx g hg).trans hClass, ?_⟩
  intro K _ lambda
  exact (recoveryWeight_eq_regionalWeight I hδ Z x hx g hg lambda).trans (hWeight K lambda)

end OriginalPair

section WholeCarrier

variable {D : StripData trineProductForm} {δ : ℝ}
  (L : ∀ b : TrineHeightBrokenConfigurations D, TrineHeightIsolatedGluingData b.2.2.2.1 δ)
  (R : ∀ b : TrineHeightBrokenConfigurations D, TrineHeightIsolatedGluingData b.2.2.2.2 δ)
  (S : ∀ b, TrineHeightIsolatedPairSplice (L b) (R b))
  (I : ∀ b, TrineHeightGluingInverseFamily (L b) (R b) (S b).chart (S b).planes)

/-- A common later neck covers the full original carrier and every
supplied regional state, before any coefficient field or units are fixed. -/
theorem exists_commonNeck_regionalCoefficients [Finite (TrineHeightBrokenConfigurations D)]
    (hδ : 0 ≤ δ) (start : ℝ) :
    ∃ N : ℝ, start ≤ N ∧
      ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), N ≤ ℓ →
        ∀ (Z : TubeData (I b) ℓ) (x : State (I b) ℓ) (hx : x ∈ Z.tube.region),
          regionalClass (I b) hδ Z x hx =
              (L b).representative.polygonClass + (R b).representative.polygonClass ∧
          ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ),
            nativePolygonWeight lambda (nativeRegionalClass (I b) hδ Z x hx) =
              trineModuliWeight lambda b.2.2.2.1.val *
                trineModuliWeight lambda b.2.2.2.2.val := by
  have hEach := fun b : TrineHeightBrokenConfigurations D ↦
    eventually_regionalCoefficients (S b) (I b) hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Filter.eventually_all.2 hEach)
  refine ⟨max start N, le_max_left _ _, ?_⟩
  intro b ℓ hℓ
  exact hN ℓ ((le_max_right _ _).trans hℓ) b

/-- Every exact native recovery on that same full carrier has the product
of the two original quotient coefficients, at the same common later neck. -/
theorem exists_commonNeck_recoveryCoefficients [Finite (TrineHeightBrokenConfigurations D)]
    (hδ : 0 ≤ δ) (start : ℝ) :
    ∃ N : ℝ, start ≤ N ∧
      ∀ (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ), N ≤ ℓ →
        ∀ (Z : TubeData (I b) ℓ) (x : State (I b) ℓ) (_hx : x ∈ Z.tube.region)
          (g : Strip D b.1 b.2.1), g.map = regionalMap (I b) Z x →
          g.polygonClass = (L b).representative.polygonClass + (R b).representative.polygonClass ∧
          ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ),
            nativeStripWeight lambda (nativeLabelStrip g) =
              trineModuliWeight lambda b.2.2.2.1.val *
                trineModuliWeight lambda b.2.2.2.2.val := by
  obtain ⟨N, hStart, hN⟩ := exists_commonNeck_regionalCoefficients L R S I hδ start
  refine ⟨N, hStart, ?_⟩
  intro b ℓ hℓ Z x hx g hg
  obtain ⟨hClass, hWeight⟩ := hN b ℓ hℓ Z x hx
  refine ⟨(recoveryClass_eq_regionalClass (I b) hδ Z x hx g hg).trans hClass, ?_⟩
  intro K _ lambda
  exact (recoveryWeight_eq_regionalWeight (I b) hδ Z x hx g hg lambda).trans (hWeight K lambda)

end WholeCarrier

section OriginalPacket

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi} {rate δ : ℝ}
  (F : TrineKleinHilbertHeightFamily ε) (a : JainFirst.Analysis.HilbertParameters)
  (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)

include hPacket in
/-- Positivity is already a clause of this same packet's regularity
acceptance; no new weight or additional bound is selected. -/
private theorem originalPacket_weight_pos : 0 < δ :=
  (Classical.choose_spec hPacket).1.2.1

include hPacket in
/-- The supplied original packet gives finiteness of the entire physical
broken-pair carrier, using the actual four-chord equivalence. -/
theorem originalPacket_brokenConfigurations_finite :
    Finite (TrineHeightBrokenConfigurations (F.data a)) := by
  obtain ⟨_, _, _, _, _, _, hFinite, _⟩ := hPacket
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool)
      (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  exact trineHeightBrokenConfigurations_finite hFinite

variable
  (L : ∀ b : TrineHeightBrokenConfigurations (F.data a),
    TrineHeightIsolatedGluingData b.2.2.2.1 δ)
  (R : ∀ b : TrineHeightBrokenConfigurations (F.data a),
    TrineHeightIsolatedGluingData b.2.2.2.2 δ)
  (S : ∀ b, TrineHeightIsolatedPairSplice (L b) (R b))
  (I : ∀ b, TrineHeightGluingInverseFamily (L b) (R b) (S b).chart (S b).planes)

include hPacket in
/-- Same-packet common-neck readout for every regional state. The weight's
positivity is read from this packet. All branch geometry and the requested
start are supplied before the later neck. -/
theorem originalPacket_exists_commonNeck_regionalCoefficients (start : ℝ) :
    let hδ : 0 ≤ δ := ((Classical.choose_spec hPacket).1.2.1 : 0 < δ).le
    ∃ N : ℝ, start ≤ N ∧
      ∀ (b : TrineHeightBrokenConfigurations (F.data a)) (ℓ : ℝ), N ≤ ℓ →
        ∀ (Z : TubeData (I b) ℓ) (x : State (I b) ℓ) (hx : x ∈ Z.tube.region),
          regionalClass (I b) hδ Z x hx =
              (L b).representative.polygonClass + (R b).representative.polygonClass ∧
          ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ),
            nativePolygonWeight lambda (nativeRegionalClass (I b) hδ Z x hx) =
              trineModuliWeight lambda b.2.2.2.1.val *
                trineModuliWeight lambda b.2.2.2.2.val := by
  let := originalPacket_brokenConfigurations_finite F a hPacket
  exact exists_commonNeck_regionalCoefficients L R S I
    (originalPacket_weight_pos F a hPacket).le start

include hPacket in
/-- Same original datum, weight, packet, whole carrier and literal
supplied recoveries: one later neck gives all native coefficient products.
The retained coherent family may be restricted to this neck; no new
corrections, inverse bound, cap, or coefficient choice is selected. -/
theorem originalPacket_exists_commonNeck_recoveryCoefficients (start : ℝ) :
    ∃ N : ℝ, start ≤ N ∧
      ∀ (b : TrineHeightBrokenConfigurations (F.data a)) (ℓ : ℝ), N ≤ ℓ →
        ∀ (Z : TubeData (I b) ℓ) (x : State (I b) ℓ) (_hx : x ∈ Z.tube.region)
          (g : Strip (F.data a) b.1 b.2.1), g.map = regionalMap (I b) Z x →
          g.polygonClass = (L b).representative.polygonClass + (R b).representative.polygonClass ∧
          ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ),
            nativeStripWeight lambda (nativeLabelStrip g) =
              trineModuliWeight lambda b.2.2.2.1.val *
                trineModuliWeight lambda b.2.2.2.2.val := by
  let := originalPacket_brokenConfigurations_finite F a hPacket
  exact exists_commonNeck_recoveryCoefficients L R S I
    (originalPacket_weight_pos F a hPacket).le start

end OriginalPacket

end JainFirst.Pairwise.NativeOrdinaryLocalWeights
