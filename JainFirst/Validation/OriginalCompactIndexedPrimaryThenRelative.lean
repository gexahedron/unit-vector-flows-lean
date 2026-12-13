module

public import JainFirst.Validation.OriginalCompactPaperRegularParameter
public import JainFirst.Validation.OriginalCompactPrimaryIndexedMembers
public import JainFirst.Pairwise.SmallRoundTrip
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityGlobal
public import JainFirst.Pairwise.NativeRelativeContinuationCompactRelative
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Indexed fixed comparisons first, then one relative tuple

For each stage the six independently prescribed primary balls are in
the argument order RU, IU, RO, IO, IW, RW. A first-edge torus test at
the empty stage concerns only IU, RU, and the third relative coordinate.
Its endpoint threshold precedes the end data. Every parameter shrinkage
precedes both selections; no earlier choice is replaced. Selection works
at arbitrary admitted endpoints; the additional strict bound is asserted
only at the empty stage with both small endpoint Hamiltonians.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.RelativeHomotopyChartCover

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 20000000

open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.CylindricalEndData.Selection

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096

private theorem primary_smooth_window {E : Type} [Fintype E]
    {A B : StripData (sphereProductForm (Dart E))}
    (K : CompactContinuationFamily (E := E) A B) : SmoothWindow K.family.perturbation := by
  refine ⟨K.family.jointSmooth_perturbation, K.family.perturbation_zero, ?_⟩
  intro b z x hz
  refine image_eq_zero_of_notMem_tsupport ?_
  intro h
  have hm := (K.family.tsupport_perturbation_subset b h).1
  rw [real_closure_sourceCore_eq] at hm
  apply hz
  constructor <;> linarith [hm.1.1, hm.1.2]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "Triple" => HilbertParameters × HilbertParameters × HilbertParameters

/-- The current endpoint tests are all at one weight. Slot k = 0,1,2,3,4,5
records RU, IU, RO, IO, IW, RW respectively. The stock trip record with
zero placeholders is used only to test its two fixed directions, not as
a choice of any perturbation or a specification of the based homotopy. -/
theorem exists_indexed_primary_and_paper_relative :
    ∃ η : ℝ, 0 < η ∧ ∀
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    {δ : ℝ}
    (_hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (_hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (p : HilbertParameters)
    (_hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (_hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (_hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (_hReg : AllStripsRegular G φ P₀ hw)
    {ι : Type} [Finite ι] (stages : ι → {s : Finset E // edge ∉ s})
    (RU : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 1)) (P₀.data (stages i).val))
    (IU : ∀ i, CompactContinuationFamily (E := E)
      (P₀.data (stages i).val) (Q.data p (endIndex edge (stages i).val 1)))
    (RO : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 0))
      (JainFirst.Unconditional.CompactCompositionFrames.imageDatum G φ edge hR P₀ (stages i).val))
    (IO : ∀ i, CompactContinuationFamily (E := E)
      (JainFirst.Unconditional.CompactCompositionFrames.imageDatum G φ edge hR P₀ (stages i).val)
      (Q.data p (endIndex edge (stages i).val 0)))
    (IW : ∀ i, CompactContinuationFamily (E := E)
      (P₀.data (insert edge (stages i).val)) (Q.data p (endIndex edge (stages i).val 2)))
    (RW : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 2)) (P₀.data (insert edge (stages i).val)))
    (radius : Fin 6 → ι → ℝ) (_hradius : ∀ k i, 0 < radius k i)
    {ρ : ℝ} (_hρ : 0 < ρ),
    let eligible := fun i : ι ↦ (stages i).val = ∅ ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, |(P₀.data (stages i).val).hamiltonian (t,x)| ≤ η) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
        |(Q.data p (endIndex edge (stages i).val 1)).hamiltonian (t,x)| ≤ η)
    let slots := fun i : ι ↦ JainFirst.Unconditional.CompactCompositionFrames.based_trips
      G φ edge hQ p P₀ (stages i) (RU i) (IU i) (RO i) (IO i) (IW i) (RW i)
      0 0 0 0 0 0 0
    let good := fun (i : ι) (z : HilbertParameters) ↦ z ∈ Members (slots i) δ ∧ ∀ j,
      IndexedDirection (slots i j).transverse.low (slots i j).transverse.high
        (slots i j).lower (slots i j).upper (slots i j).forward δ z ∧
      IndexedDirection (slots i j).transverse.low (slots i j).transverse.high
        (slots i j).lower (slots i j).upper (slots i j).reverse δ z
    let allowance := fun (i : ι) (bf br q : HilbertParameters) ↦
      let H := fun t : ℝ ↦ selectedCompactRelativeData (IU i) (RU i) bf br t q
      (∀ t : Ici (0 : ℝ), IntegrableOn
        (fun z ↦ ⨆ x, |(H t.val).curvature z x|) JainFirst.Floer.openStrip) ∧
      BddAbove (Set.range (fun t : Ici (0 : ℝ) ↦ ∫ z in JainFirst.Floer.openStrip,
        ⨆ x, |(H t.val).curvature z x|)) ∧
      (⨆ t : Ici (0 : ℝ), ∫ z in JainFirst.Floer.openStrip,
        ⨆ x, |(H t.val).curvature z x|) < Real.pi
    let regular := fun (i : ι) (b : Fin 6 → ι → HilbertParameters) (c : Triple) ↦
      let s := (stages i).val
      let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
      let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
      CompactFibreRegular Vertex U₀ (RW i) (IW i) (b 5 i) (b 4 i) δ
        G.vertexConstraint U₀.support c.1 ∧
      CompactFibreRegular Vertex O₀ (RO i) (IO i) (b 2 i) (b 3 i) δ
        G.vertexConstraint O₀.support c.2.1 ∧
      CompactFibreRegular Vertex (nativeStageBrane s)
        (IU i) (RU i) (b 1 i) (b 0 i) δ G.vertexConstraint (edgeStage s) c.2.2
    ∃ b : Fin 6 → ι → HilbertParameters,
      (∀ k i, b k i ∈ Metric.ball (0 : HilbertParameters) (radius k i) ∧ good i (b k i)) ∧
      ∃ c ∈ Metric.ball (0 : Triple) ρ, ∀ i, regular i b c ∧
        (eligible i → allowance i (b 1 i) (b 0 i) c.2.2) := by
  classical
  obtain ⟨η,hη,hsize⟩ := small_round_trip (Λ := HilbertParameters) (sphereProductForm (Dart E))
  refine ⟨η,hη,?_⟩
  intro edge R hR small a U Q hQ δ hSpec hRate p hEnd axes ε F aL P₀ hWeight
    rate hε hπ hPacket hw hReg ι inst stages RU IU RO IO IW RW radius hradius ρ hρ
    eligible slots good allowance regular
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  have hgood : ∀ i, ∀ᶠ z in residual HilbertParameters, good i z := fun i ↦
    indexed_members_residual (slots i) (paper_endpoints G φ edge hQ p P₀ (stages i)
      (RU i) (IU i) (RO i) (IO i) (IW i) (RW i) 0 0 0 0 0 0 0 hSpec hRate hWeight)
  have hcand : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ bf br q : HilbertParameters,
      ‖bf‖ < r → ‖br‖ < r → ‖q‖ < r →
      eligible i → allowance i bf br q := by
    intro i
    by_cases hi : eligible i
    · obtain ⟨hA,hB⟩ := hi.2
      obtain ⟨r,hr,htrip⟩ := hsize (P₀.data (stages i).val)
        (Q.data p (endIndex edge (stages i).val 1)) hA hB
        (IU i).family.perturbation (RU i).family.perturbation
        (primary_smooth_window (IU i)) (primary_smooth_window (RU i))
      refine ⟨r,hr,?_⟩
      intro bf br q hf hr' hq _
      exact htrip bf br q hf hr' hq ((IU i).family.data bf) ((RU i).family.data br)
        ((IU i).family.data_def bf) ((RU i).family.data_def br)
    · exact ⟨ρ,hρ,fun _ _ _ _ _ _ h ↦ (hi h).elim⟩
  choose r hr htrip using hcand
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < ρ ∧ ∀ i, d < r i :=
    ((eventually_lt_nhds hρ).and
      (Filter.eventually_all.mpr fun i ↦ eventually_lt_nhds (hr i))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ξ,hξ,hξρ,hξr⟩ := (hpos.and hsmall).exists
  let rad := fun (k : Fin 6) (i : ι) ↦ if (k = 0 ∨ k = 1) ∧ eligible i
    then min (radius k i) (r i) else radius k i
  have hprimary : ∀ k i, ∃ z ∈ Metric.ball (0 : HilbertParameters) (rad k i), good i z := by
    intro k i
    have hrad : 0 < rad k i := by
      unfold rad
      split
      · exact lt_min (hradius k i) (hr i)
      · exact hradius k i
    obtain ⟨z,hz,h⟩ := exists_commonRegularParameter_mem_ball
      (fun _ : Unit ↦ good i) (fun _ ↦ hgood i) 0 hrad
    exact ⟨z,hz,h ()⟩
  choose b hb hgoodb using hprimary
  refine ⟨b,?_,?_⟩
  · intro k i
    have hle : rad k i ≤ radius k i := by
      unfold rad
      split
      · exact min_le_left _ _
      · exact le_rfl
    exact ⟨Metric.ball_subset_ball hle (hb k i),hgoodb k i⟩
  obtain ⟨c,hc,hreg⟩ := exists_paper_regular_compact_parameter G φ edge hQ hSpec hRate p
    hEnd P₀ hWeight hPacket hw hReg stages RU IU RO IO IW RW
    (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) hξ
  refine ⟨c,Metric.ball_subset_ball hξρ.le hc,?_⟩
  intro i
  refine ⟨hreg i,?_⟩
  intro hi
  have ht : ∀ k : Fin 6, k = 0 ∨ k = 1 → ‖b k i‖ < r i := by
    intro k hk
    have h := hb k i
    rw [Metric.mem_ball,dist_zero_right] at h
    unfold rad at h
    rw [ite_eq_left (And.intro hk hi)] at h
    exact (lt_min_iff.mp h).2
  rw [Metric.mem_ball,dist_zero_right] at hc
  have hq : ‖c.2.2‖ < r i :=
    ((norm_snd_le c.2).trans (norm_snd_le c)).trans_lt (hc.trans (hξr i))
  exact htrip i (b 1 i) (b 0 i) c.2.2 (ht 1 (Or.inr rfl)) (ht 0 (Or.inl rfl))
    hq hi

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.exists_indexed_primary_and_paper_relative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.exists_indexed_primary_and_paper_relative
