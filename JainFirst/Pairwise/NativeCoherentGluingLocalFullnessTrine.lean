module

public import JainFirst.Analysis.NativeCurveLocalFullness
public import JainFirst.Pairwise.TrineSpatialGluingNativeCurve
public import JainFirst.Unconditional.TrineCoherentCorrections.Regional
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.StripSectionChartRestriction

/-!
# Local fullness of the same coherent trine gluing

A continuous, injective neck curve is locally open in the original native
translation quotient once its actual native derivative has index two. The
real coordinate is constructed from that derivative and the existing native
quotient construction; openness then uses the one-dimensional intermediate
value theorem. No local fullness, local real coordinate or open-image property
of the neck parametrization is assumed.

The original packet supplies physical end decay at a rate above its retained
weight. That gives native coverage for the exact spatial tube already present
in the index-two witness. No new cap or selector enters the construction; the
same datum, positive weight, complete chords, map and full derivative remain.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected spectral gaps already place every physical end jet above
the retained analysis weight. Use those jets to recover an open native image
for the exact spatial tube in the supplied index-two witness. The resulting
quotient chart has that same full derivative, with a one-dimensional slice.
No additional cap, replacement transport or index comparison is required. -/
theorem TrineSpatialGluingNativeIndexData.exists_curveData_of_pairAcceptance
    {D : StripData trineProductForm} {δ : ℝ}
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    {gap : HamiltonianChord D globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance D ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow D 0) gap)
    {input output : HamiltonianChord D globalTrine globalEquators}
    {g : Strip D input output} (native : TrineSpatialGluingNativeIndexData g δ) :
    Nonempty (TrineSpatialGluingNativeCurveData g δ) := by
  obtain ⟨_, hδ, _, _, _, _, _, _, hDecay, _, _⟩ := hAcc
  have hEndsAccepted := hDecay input output
  obtain ⟨rate, hδr, hrGap⟩ := exists_between hEndsAccepted.1.2
  have hr : 0 < rate := hδ.trans hδr
  let k := trineHeightEndLabels ε hε hπ hH input output
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  have ha : ∀ (out : Bool) t, (if out then output else input).val t = a out :=
    trineHeightEndLabels_apply ε hε hπ hH input output
  have hDecayEnds (v : Strip D input output) := exists_trineSpatialAmbientChordJets_of_decay v hr
    (hEndsAccepted.2 rate hδr hrGap v) a ha
  let T := native.transport
  obtain ⟨b, S, U, hU, hG, hF, hJet, hBg, hTube, hMap, hEnds,
      hReal, hFD, hFred, hTwo⟩ := native.index_two
  let G := trineSpatialResidualPrincipal g.map D
  let F := trineSpatialResidualZeroth g.map D
  let c := S.spatialSectionChart b U hU G F hG hF D input output
  let L := S.spatialLinearization b U hU G F hG hF
  have hSurj : Surjective L := native.regular b S U hU hG hF hJet hBg
  have hCover := exists_trineSpatialTube_native_map_ball g T hδr S hTube b hJet hDecayEnds
  obtain ⟨N, _, hN₀, _, C, hCSection, hC, hMem⟩ :=
    exists_trineSpatialNative_realizedStripChart_of_centerRegular g T native.nonstationary
      hδ.le hδr hDecayEnds S hTube b hJet U hU hG hF hBg hReal hFred hSurj (by
        intro N₀ hN₀ hN₀₀
        obtain ⟨N, hN, hN₀', hSub, _, _, r₀, hr₀, _, hMap₀, hCenter⟩ :=
          exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
            g T S native.nonstationary hTube hMap native.certified hr
              (hEndsAccepted.2 rate hδr hrGap g) a ha hδ b hJet U hU hG hF hBg
              hFred N₀ hN₀ hN₀₀ hCover
        exact ⟨N, hN, hN₀', hSub, r₀, hr₀, hMap₀, hCenter⟩)
  have hZero : c.sectionMap 0 = 0 := S.spatialSection_zero b U hU G F hG hF
  have hDeriv : fderiv ℝ c.sectionMap 0 = L := hFD.fderiv
  cases C with
  | mk cC slice orbit represent quotientChart =>
    change cC = c.restrict N at hCSection
    subst cC
    let C : StripChart D input output 4 δ :=
      ⟨c.restrict N, slice, orbit, represent, quotientChart⟩
    have hCFred : (fderiv ℝ C.sectionMap 0).IsFredholm := hDeriv.symm ▸ hFred
    have hCOnto : Surjective (fderiv ℝ C.sectionMap 0) := hDeriv.symm ▸ hSurj
    have hCIndex : (fderiv ℝ C.sectionMap 0).index = 2 := by
      change (fderiv ℝ c.sectionMap 0).index = 2
      rw [hDeriv]
      exact hTwo
    obtain ⟨_, _, _, _, hSReal⟩ := hC.2.2.2.2 0 hN₀ hZero
    obtain ⟨hNorm, hKernel, _, _, _, _, _⟩ := hSReal
    obtain ⟨hFullKer, hSFred, hSOn, hSOne, hSliceKer⟩ :=
      trineGluing_full_and_sliced_dimensions_of_index_two
        (fderiv ℝ C.sectionMap 0) C.slice _ hCFred hCOnto hCIndex hNorm hKernel
    let Q : TrineSpatialGluingNativeQuotientData g δ := {
      native := native
      chart := C
      realized := hC
      point_mem := hMem
      planes_eq := rfl
      map_zero := hMap
      zero_mem := hN₀
      section_zero := hZero
      ends := hEnds
      full_fredholm := hCFred
      full_surjective := hCOnto
      full_index := hCIndex
      full_kernel_dim := hFullKer
      sliced_fredholm := hSFred
      sliced_surjective := hSOn
      sliced_index := hSOne
      sliced_kernel_dim := hSliceKer }
    obtain ⟨curve, _⟩ := Q.exists_curveData
    exact ⟨curve⟩

end JainFirst.Pairwise.TrineAmbient

namespace JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
  (C : TrineCoherentCorrectionFamily A hδ Csl)

/-- Restrict the original coherent family to its supplied open neck ray and
take the original native quotient. No new correction, representative or
choice of neck is made. -/
def localFullnessQuotient (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations D)
    {N : ℝ} (hN : C.neck ≤ N)
    (hn : ∀ ℓ : Ioi N,
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').Nonstationary)
    (ℓ : Ioi N) : StripModuli b.1 b.2.1 :=
  stripPoint D b.1 b.2.1
    ⟨(C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ', hn ℓ⟩

/-- Full-map continuity, which is the coherent native-continuity prerequisite,
passes to the exact original quotient with the same nonstationarity proofs. -/
theorem continuous_localFullnessQuotient (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) {N : ℝ} (hN : C.neck ≤ N)
    (hn : ∀ ℓ : Ioi N,
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').Nonstationary)
    (hMap : Continuous (fun ℓ : Ioi N ↦
      (C.regionalZero b ℓ (hN.trans ℓ.property.le)).physicalMap)) :
    Continuous (C.localFullnessQuotient hδ' b hN hn) := by
  have hStrip : Continuous (fun ℓ : Ioi N ↦
      (C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ') :=
    continuous_induced_rng.2 hMap
  exact (isQuotientMap_stripPoint D b.1 b.2.1).continuous.comp
    (hStrip.subtype_mk hn)

/-- Apply actual index-two quotient charts to the same coherent recovery.
For every neighbourhood of an interior neck, its image is a neighbourhood
of that same strip in the original quotient. The proof derives the real
coordinate by the Banach implicit function theorem, then derives openness
from injectivity and continuity by the real intermediate value theorem. -/
theorem localFullness_of_nativeQuotientData (hδ' : 0 < δ)
    (b : TrineHeightBrokenConfigurations D) {N : ℝ} (hN : C.neck ≤ N)
    (hn : ∀ ℓ : Ioi N,
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').Nonstationary)
    (hMap : Continuous (fun ℓ : Ioi N ↦
      (C.regionalZero b ℓ (hN.trans ℓ.property.le)).physicalMap))
    (hInjective : Injective (C.localFullnessQuotient hδ' b hN hn))
    (hNative : ∀ ℓ : Ioi N, Nonempty (TrineSpatialGluingNativeQuotientData
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ') δ))
    (ℓ : Ioi N) {V : Set (Ioi N)} (hV : V ∈ 𝓝 ℓ) :
    C.localFullnessQuotient hδ' b hN hn '' V ∈
      𝓝 (C.localFullnessQuotient hδ' b hN hn ℓ) := by
  obtain ⟨Q⟩ := hNative ℓ
  obtain ⟨curve, _⟩ := Q.exists_curveData
  exact NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate isOpen_Ioi
    (C.continuous_localFullnessQuotient hδ' b hN hn hMap) hInjective ℓ
    curve.coordinate curve.point_mem_coordinate_source hV

/-- The same already selected original packet supplies all-strip regularity and
physical end decay above the retained weight. A native index-two witness,
rather than a local-curve or local-fullness premise, therefore suffices on the
entire supplied open ray. Every neighbourhood is allowed, so the open-interval
action is an immediate specialization. No cap certificate is added. -/
theorem localFullness_of_originalPacket
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    {F : TrineKleinHilbertHeightFamily ε} {a : JainFirst.Analysis.HilbertParameters}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl)
    (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations (F.data a))
    {N : ℝ} (hN : C.neck ≤ N)
    (hn : ∀ ℓ : Ioi N,
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').Nonstationary)
    (hMap : Continuous (fun ℓ : Ioi N ↦
      (C.regionalZero b ℓ (hN.trans ℓ.property.le)).physicalMap))
    (hInjective : Injective (C.localFullnessQuotient hδ' b hN hn))
    (hIndex : ∀ ℓ : Ioi N,
      ∃ T : StripProductTransport (trineSpatialIndexedMap
        ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').map),
        (∀ i, SphereStripCertifiedTails
          (stripSphereCoordinate (trineSpatialIndexedMap
            ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').map) i)
          (T.coords i).matrix) ∧
        TrineSpatialSectionHasIndex
          ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ') T δ 2)
    (ℓ : Ioi N) {V : Set (Ioi N)} (hV : V ∈ 𝓝 ℓ) :
    C.localFullnessQuotient hδ' b hN hn '' V ∈
      𝓝 (C.localFullnessQuotient hδ' b hN hn ℓ) := by
  obtain ⟨_, hAcc, _, hRegular, _⟩ := hPacket
  obtain ⟨T, hCert, hTwo⟩ := hIndex ℓ
  obtain ⟨reg⟩ := hRegular b.1 b.2.1 _ (hn ℓ)
  let native : TrineSpatialGluingNativeIndexData
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ') δ :=
    ⟨hn ℓ, T, hCert, hTwo, reg.regularity_of_nativeIndex T hδ'.le hTwo⟩
  obtain ⟨curve⟩ := native.exists_curveData_of_pairAcceptance ε hε hπ (F.height a) hAcc
  exact NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate isOpen_Ioi
    (C.continuous_localFullnessQuotient hδ' b hN hn hMap) hInjective ℓ
    curve.coordinate curve.point_mem_coordinate_source hV

/-- The class-addition ancestor supplies the exact spatial index witness
needed by local fullness. The displayed cap is the already retained witness
of the original before-datum native index theorem; it is definitionally the
cap exported by the coherent-index producer. Its inequality must come from
that one original selection, not from a new choice after `F`, `a`, or `δ`.

This consumer invokes the existing native-index theorem at the same actual
recovery and the same original two representatives. It neither transfers
the index from an unrelated section nor assumes that an arbitrary full
section realization comes with a native quotient chart. -/
theorem localFullness_of_originalPacket_pairClass
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    {F : TrineKleinHilbertHeightFamily ε} {a : JainFirst.Analysis.HilbertParameters}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hCap : δ < Classical.choose
      (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ))
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl)
    (hδ' : 0 < δ) (b : TrineHeightBrokenConfigurations (F.data a))
    {N : ℝ} (hN : C.neck ≤ N)
    (hn : ∀ ℓ : Ioi N,
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').Nonstationary)
    (hMap : Continuous (fun ℓ : Ioi N ↦
      (C.regionalZero b ℓ (hN.trans ℓ.property.le)).physicalMap))
    (hInjective : Injective (C.localFullnessQuotient hδ' b hN hn))
    (hClass : ∀ ℓ : Ioi N,
      ((C.regionalZero b ℓ (hN.trans ℓ.property.le)).nativeStrip hδ').polygonClass =
        (A.branches b).left.representative.polygonClass +
          (A.branches b).right.representative.polygonClass)
    (ℓ : Ioi N) {V : Set (Ioi N)} (hV : V ∈ 𝓝 ℓ) :
    C.localFullnessQuotient hδ' b hN hn '' V ∈
      𝓝 (C.localFullnessQuotient hδ' b hN hn ℓ) := by
  refine C.localFullness_of_originalPacket hε hπ hPacket hδ' b hN hn hMap
    hInjective ?_ ℓ hV
  intro r
  obtain ⟨_, _, _, hRegular, _, hAdd, _⟩ := hPacket
  obtain ⟨native⟩ := (Classical.choose_spec
    (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)).2
      (F.data a) (F.height a) (F.roundEnds a) δ hδ' hCap hRegular hAdd
      (A.branches b).left (A.branches b).right
      ((C.regionalZero b r (hN.trans r.property.le)).nativeStrip hδ')
      (hn r) (hClass r)
  exact ⟨native.transport, native.certified, native.index_two⟩

end JainFirst.Unconditional.TrineCoherentCorrections.TrineCoherentCorrectionFamily
