module

public import JainFirst.Validation.OriginalCompactRelativeMatchedIndex
public import JainFirst.Unconditional.CompactRelativeEnergy.Difference
public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Unconditional.FixedContinuationEnergy.SignedClass

/-!
# Energy over all necks at fixed compact state index

Compare two solutions of the original based family at arbitrary
nonnegative lengths. Use one fixed ordering, relative coordinate,
weight and complete outer chord pair. The state indices are measured
in the retained native sections, including at a displaced zero.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeEnergy

open JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Pairwise.NativeRelativeContinuationCurvature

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
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 1024

open CategoryTheory
open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.CompactCompositionInverse (Weights)
open scoped unitInterval

local instance compactRelativeEnergyLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance compactRelativeEnergyStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy
open RetainedCompactSectionConstruction
open JainFirst.Unconditional.ContinuationActualIndexAttachment

variable {Edge : Type} [Fintype Edge]
local notation "Target" => (Dart Edge → UnitSphere)
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => (Dart Edge → R²)
local notation "Parameter" => ℝ × HilbertParameters
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "hω" => sphereProductForm_isSymplectic (Dart Edge)

variable (low high : JainFirst.NativeInterface.V2.BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br c : HilbertParameters) (δ : ℝ)
  {L₀ L₁ : Set (Dart Edge → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)

local notation "Fam" => (fun b : Parameter ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst b) (Prod.snd b))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₀)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₁)
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "labels" => stripLabels low.support high.support
local notation "Cl" => PolygonClass (TopCat.of Target) labels


/-- The state index at this solution, before adjoining any parameter
direction. Either the centre or a represented zero may supply the chart. -/
def Measured (i o : HamiltonianChord A L₀ L₁) (τ : ℝ)
    (w : ContinuationStrip (Fam (τ,c)) (Lo (τ,c)) (Hi (τ,c)) i.val o.val) (k : ℤ) : Prop :=
  ∃ (r : Parameter)
    (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u : ContinuationStrip (Fam r) (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br r j₀ j₁ u δ),
    (j₀ : low.carrier → Target) = low.embedding ∧
    (j₁ : high.carrier → Target) = high.embedding ∧
    ((r = (τ,c) ∧ u.map = w.map ∧ P.linearization.IsFredholm ∧
      k = (fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦ P.sectionMap (y,r)) 0).index) ∨
    (∃ (N : Set ((StripW1p δ P.reference.planes 4) × Parameter)),
      N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1 ∧
      ∃ (C : OriginalZeroChart (nativeTime Fam Lo Hi i.val o.val)
        (nativeParameter Fam Lo Hi i.val o.val) (nativeMap Fam Lo Hi i.val o.val)
        P.sectionMap (fun x : StripW1p δ P.reference.planes 4 × Parameter ↦
          P.reference.tube.map x.1) N),
        C.RegularAt (P.linearization.index + 1) (nativePoint Fam Lo Hi i.val o.val (τ,c) w) ∧
        ∃ q : {x : (StripW1p δ P.reference.planes 4) × Parameter // x ∈ N ∧ P.sectionMap x = 0},
          (C.zeroHomeomorph q).val = nativePoint Fam Lo Hi i.val o.val (τ,c) w ∧
          k = (fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
            P.sectionMap (y,(τ,c))) q.val.1).index))

theorem measured_index
    (hreg : CompactFibreRegular low high Qf Qr bf br δ L₀ L₁ c)
    (i o : HamiltonianChord A L₀ L₁) (τ : ℝ) (hτ : 0 ≤ τ)
    (w : ContinuationStrip (Fam (τ,c)) (Lo (τ,c)) (Hi (τ,c)) i.val o.val) :
    ∃ k, Measured low high Qf Qr bf br c δ i o τ w k := by
  obtain ⟨r, _, _, _, j₀, j₁, u, P, hj₀, hj₁, _, _, _, _, _, N, _, hN, C, hz⟩ :=
    hreg i o τ hτ w
  have hz' := hz
  obtain ⟨q,hq,_⟩ := hz'
  exact ⟨_, r, j₀, j₁, u, P, hj₀, hj₁, Or.inr ⟨N,hN,C,hz,q,hq,rfl⟩⟩

theorem measured_level
    (i o : HamiltonianChord A L₀ L₁) (τ : ℝ)
    (w : ContinuationStrip (Fam (τ,c)) (Lo (τ,c)) (Hi (τ,c)) i.val o.val) (k : ℤ)
    (h : Measured low high Qf Qr bf br c δ i o τ w k) :
    BasedFiniteLevel low high Qf Qr bf br c δ hl hh (endKey A o.val) (endKey A i.val)
      (signedSquareClass labels false true w.map
        (fun t ↦ show w.map (t,chordStart) ∈ low.support from hl.symm.subset (w.atLower t))
        (fun t ↦ show w.map (t,chordFinish) ∈ high.support from hh.symm.subset (w.atUpper t))) k :=
  ⟨τ,i,o,w,rfl,rfl,rfl,h⟩

/-- Use a string of length one. Its sole entry can lie at a different
neck. All endpoint terms cancel on the same pair of full paths. -/
theorem equal_index_area [Nonempty (Dart Edge)]
    [low.model.Boundaryless] [high.model.Boundaryless]
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hw : Weights A low high L₀ L₁ δ)
    {area : Cl →ₗ[ℤ] ℝ}
    (hcal : ∀ z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
      area z.val = Real.pi * (compactMaslov low high h₀ h₁ z : ℝ))
    {i o : Key} {X Y : Cl} {k : ℤ}
    (hx : BasedFiniteLevel low high Qf Qr bf br c δ hl hh o i X k)
    (hy : BasedFiniteLevel low high Qf Qr bf br c δ hl hh o i Y k) :
    area (X - Y) = 0 := by
  obtain ⟨z,hz,_,hk⟩ := compact_relative_matched_index low high Qf Qr bf br c δ hl hh
    h₀ h₁ hw (Zf := ℝ) (Zr := ℝ) (N := 0)
    (left := fun _ ↦ o) (right := fun _ ↦ i) (T := fun _ ↦ Y) (l := fun _ ↦ k)
    rfl rfl (fun t ↦ Fin.elim0 t) hx (fun _ ↦ Or.inl hy)
  simp at hz hk
  rw [← hz, hcal, ← hk, Int.cast_zero, mul_zero]

/-- The measured index exists on every strip. The bound fixes the
ordered input and output and the state index, and precedes the neck,
the strip and the chart reading the index. -/
def EnergyBound (S₀ S₁ : Set Target) : Prop :=
  ∀ i o : HamiltonianChord A S₀ S₁,
    (∀ τ ≥ (0 : ℝ), ∀ u : ContinuationStrip (Fam (τ,c))
      (fun _ ↦ S₀) (fun _ ↦ S₁) i.val o.val,
      ∃ k, Measured low high Qf Qr bf br c δ i o τ u k) ∧
    ∀ k : ℤ, ∃ E : ℝ, ∀ τ ≥ (0 : ℝ),
      ∀ u : ContinuationStrip (Fam (τ,c)) (fun _ ↦ S₀) (fun _ ↦ S₁) i.val o.val,
        Measured low high Qf Qr bf br c δ i o τ u k → u.energy ≤ E

include hl hh in
theorem all_necks_energy [Nonempty (Dart Edge)] [SimplyConnectedSpace Target]
    [low.model.Boundaryless] [high.model.Boundaryless]
    (h₀ : low.Valid (hω).isNondegenerate) (h₁ : high.Valid (hω).isNondegenerate)
    (hL : Calibrated low) (hH : Calibrated high)
    (hw : Weights A low high L₀ L₁ δ)
    (hreg : CompactFibreRegular low high Qf Qr bf br δ L₀ L₁ c)
    {ρ : ℝ} (hc : c ∈ closedBall (0 : HilbertParameters) ρ) :
    EnergyBound low high Qf Qr bf br c δ L₀ L₁ := by
  intro i o
  refine ⟨measured_index low high Qf Qr bf br c δ hreg i o, ?_⟩
  intro k
  subst L₀
  subst L₁
  obtain ⟨area,ha,hcal⟩ := pair_calibration low high (i.val chordStart) h₀ h₁ hL hH
  obtain ⟨B₀,B₁,_,hb,hcost⟩ := selectedCompactRelativeData_curvature_cost_bound Qf Qr bf br
  have hn : ‖c‖ ≤ ρ := by simpa only [mem_closedBall, dist_zero_right] using hc
  have hj : EndpointEndJets A low.support high.support δ := by
    intro K lower upper input output out s₀ he hlow hhigh v g hg
    exact hw.2 out (s₀ := s₀) he hlow hhigh v g hg
  let X := Σ t : Ici (0 : ℝ), ContinuationStrip (Fam (t.val,c))
    (fun _ ↦ low.support) (fun _ ↦ high.support) i.val o.val
  let P := fun u : X ↦ Measured low high Qf Qr bf br c δ i o u.1.val u.2 k
  let cost := fun u : X ↦ curvatureTerm (Fam (u.1.val,c)) u.2.map
  have hbnd : ∀ u : X, P u → -(B₀ + B₁ * ρ) ≤ cost u := by
    intro u _
    have hv := hcost u.1.val u.1.property c (stripMap u.2.map) u.2.continuous_stripMap
    exact (abs_le.mp ((curvature_le_cost _ u.2.map).trans
      (hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hb))))).1
  have hcommon : ∀ u v : X, P u → P v →
      u.2.energy + cost u = v.2.energy + cost v := by
    rintro ⟨⟨t,ht⟩,u⟩ ⟨⟨r,hr⟩,v⟩ hu hv
    have hu' := measured_level low high Qf Qr bf br c δ rfl rfl i o t u k hu
    have hv' := measured_level low high Qf Qr bf br c δ rfl rfl i o r v k hv
    have hz := equal_index_area low high Qf Qr bf br c δ rfl rfl h₀ h₁ hw hcal hu' hv'
    have hju := compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br (t,c) hj
      (input := i) (output := o) u
    have hjv := compactRelative_fullEndJets_of_endpointSupplier Qf Qr bf br (r,c) hj
      (input := i) (output := o) v
    have heq := varying_difference (a := false) (b := true) (D := Fam (t,c)) (D' := Fam (r,c))
      (input := i.val) (output := o.val) (δ := δ) incl (hω).isNondegenerate ha
      u v i.property.2.2.1 o.property.2.2.1 hju hjv
      (selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c ht)
      (selectedCompactRelativeData_cylindricalEnds Qf Qr bf br c hr)
      A.hamiltonian.contMDiff.continuous A.hamiltonian.contMDiff.continuous
    exact sub_eq_zero.mp (heq.symm.trans hz)
  obtain ⟨C,hC⟩ := bounded_of_common_value P (fun u ↦ u.2.energy) cost hbnd hcommon
  exact ⟨C, fun t ht u hu ↦ hC ⟨⟨t,ht⟩,u⟩ hu⟩

end JainFirst.Unconditional.CompactRelativeEnergy
