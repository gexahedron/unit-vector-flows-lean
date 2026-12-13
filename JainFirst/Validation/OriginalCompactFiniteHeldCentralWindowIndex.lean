module

public import JainFirst.Validation.OriginalCompactFiniteHeldCentralStrip
public import JainFirst.Validation.OriginalCompactFiniteHeldCompletedWindow
public import JainFirst.Validation.OriginalCompactHeldZeroNeckStateIndexNonneg
public import JainFirst.Validation.OriginalCompactHeldFiniteNeckStateLowerBound
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactApplication
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier

/-!
# One retained compact central strip: local mass and the state index

The same filled zero-clock profile supplies the native square to both the
window limit and the regularity readout. The extraction threshold η and the
analytic weight δ are independent. At zero neck only a lower bound is used;
nothing identifies a general completed central strip as stationary.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationRemovable ContinuationChordEnds RelativeParameterRegularity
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
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096

local instance heldCentralWindowIndexLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance heldCentralWindowIndexStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

section Compact

variable {E : Type} [Fintype E]
local notation "R2" => (ℝ × ℝ)
local notation "Target" => Dart E → UnitSphere
local notation "Model" => sphereProductModel (Dart E)
local notation "Fibre" => Dart E → R²
local notation "Parameter" => ℝ × HilbertParameters

variable {A B : StripData (sphereProductForm (Dart E))}
    (Qf : CompactContinuationFamily (E := E) A B)
    (Qr : CompactContinuationFamily (E := E) B A)
    (bf br c : HilbertParameters)
    {T : ℕ → ℝ} {low high : Set (Dart E → UnitSphere)}

local notation "Fam" => (fun q : Parameter ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ low)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ high)

/-- One finite central completion, all compact windows off the same marks,
and one chart from the held regular fibre. The joint derivative fixes only c;
the state derivative fixes τ and c, with no assertion of surjectivity. -/
theorem finite_held_central_window_and_index
    {x y : ℕ → C(ChordInterval,(Dart E → UnitSphere))}
    (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
      (fun _ ↦ low) (fun _ ↦ high) (x n) (y n))
    {σ : ℕ → ℕ} {τ η K : ℝ} {Z : Finset R2} {v : R2 → Dart E → UnitSphere}
    (hT : Tendsto (T ∘ σ) atTop (𝓝 τ))
    (h : MovingHomotopyLevels.Profile
      (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T n) c)
      (low := fun _ _ ↦ low) (U := high) (x := x) (y := y)
      u univ η K σ (fun _ ↦ 0) (selectedCompactRelativeData Qf Qr bf br τ c)
      (fun _ ↦ low) Z v)
    (hK : ∀ n, (u n).energy ≤ K)
    (hTnn : ∀ n, 0 ≤ T n)
    {L₀ L₁ : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    [L₀.model.Boundaryless] [IsManifold L₀.model ∞ L₀.carrier]
    [L₁.model.Boundaryless] [IsManifold L₁.model ∞ L₁.carrier]
    [CompactSpace L₀.carrier] [CompactSpace L₁.carrier]
    (hLag₀ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L₀.model L₀.embedding)
    (hLag₁ : (sphereProductForm_isSymplectic (Dart E)).isNondegenerate.IsLagrangianEmbedding
      L₁.model L₁.embedding)
    (hl : L₀.support = low) (hh : L₁.support = high)
    (hreg : EndpointRegime (sphereProductForm_isSymplectic (Dart E)) A L₀ L₁)
    {δ : ℝ} (hδ : 0 < δ)
    (hReg : CompactFibreRegular L₀ L₁ Qf Qr bf br δ low high c)
    (hBase : τ = 0 → ∀ i o : HamiltonianChord A low high, ∀ b : Strip A i o,
      ActualStripStateRegular L₀ L₁ δ b) :
    ∃ (i o : HamiltonianChord A low high)
      (w : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br τ c)
        (fun _ ↦ low) (fun _ ↦ high) i.val o.val),
      (∀ q ∈ Floer.closedStrip \ (Z : Set R2), stripMap w.map q = v q) ∧
      (∃ f : R2 → Dart E → UnitSphere,
        NativePunctureRemovalOutcome (selectedCompactRelativeData Qf Qr bf br τ c)
          (fun _ ↦ low) (fun _ ↦ high) univ Z v f ∧
        ∀ q ∈ Floer.closedStrip, stripMap w.map q = f q) ∧
      (∀ W : Set R2, IsCompact W → W ⊆ Floer.closedStrip \ (Z : Set R2) →
        Tendsto (fun n ↦ ∫ q in W,
          Floer.continuationDensity (selectedCompactRelativeData Qf Qr bf br (T (σ n)) c)
            (u (σ n)).map q) atTop
          (𝓝 (∫ q in W, Floer.continuationDensity
            (selectedCompactRelativeData Qf Qr bf br τ c) w.map q))) ∧
    ∃ (r : Parameter) (a : ContinuationStrip (Fam r) (Lo r) (Hi r) i.val o.val),
      (τ = 0 → (r,a.map) = ((τ,c),w.map)) ∧ (0 < τ → 0 < r.1) ∧
    ∃ (j₀ : SmoothEmbedding L₀.model Model ∞ L₀.carrier Target)
      (j₁ : SmoothEmbedding L₁.model Model ∞ L₁.carrier Target)
      (u' : ContinuationStrip (Fam r) (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
      (P : RetainedCompactSectionConstruction Qf Qr bf br r j₀ j₁ u' δ),
      (j₀ : L₀.carrier → Target) = L₀.embedding ∧
      (j₁ : L₁.carrier → Target) = L₁.embedding ∧ u'.map = a.map ∧
      Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
      P.linearization.IsFredholm ∧
    ∃ (N : Set ((StripW1p δ P.reference.planes 4) × Parameter)),
      (0,r) ∈ N ∧ N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1 ∧
    ∃ (C : OriginalZeroChart (nativeTime Fam Lo Hi i.val o.val)
      (nativeParameter Fam Lo Hi i.val o.val) (nativeMap Fam Lo Hi i.val o.val)
      P.sectionMap (fun x : StripW1p δ P.reference.planes 4 × Parameter ↦
        P.reference.tube.map x.1) N),
      C.RegularAt (P.linearization.index + 1) (nativePoint Fam Lo Hi i.val o.val (τ,c) w) ∧
    ∃ q : {x : (StripW1p δ P.reference.planes 4) × Parameter // x ∈ N ∧ P.sectionMap x = 0},
      (C.zeroHomeomorph q).val = nativePoint Fam Lo Hi i.val o.val (τ,c) w ∧
      q.val.2 = (τ,c) ∧ P.reference.tube.map q.val.1 = w.map ∧
      let D : (StripW1p δ P.reference.planes 4) × ℝ →L[ℝ] StripLp (E := Fibre) 4 :=
        fderiv ℝ (fun x : (StripW1p δ P.reference.planes 4) × ℝ ↦
          P.sectionMap (x.1,(x.2,c))) (q.val.1,τ)
      let L : StripW1p δ P.reference.planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
        fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
          P.sectionMap (y,(τ,c))) q.val.1
      D.IsFredholm ∧ D.index = P.linearization.index + 1 ∧ Surjective D ∧
      L = D.comp (ContinuousLinearMap.inl ℝ (StripW1p δ P.reference.planes 4) ℝ) ∧
      L.IsFredholm ∧ L.index = P.linearization.index ∧ -1 ≤ L.index ∧
      (τ = 0 → 0 ≤ L.index) := by
  have hτ : τ ∈ Ici (0 : ℝ) :=
    isClosed_Ici.mem_of_tendsto hT (Eventually.of_forall fun n ↦ hTnn (σ n))
  obtain ⟨i,o,w,offZ,fill⟩ :=
    finite_held_profile_central_strip Qf Qr bf br c (T := T) (low := low) (high := high)
      (x := x) (y := y) u hT h hK hTnn (L₀ := L₀) (L₁ := L₁) hLag₀ hLag₁ hl hh hreg
  refine ⟨i,o,w,offZ,fill,?_,?_⟩
  · intro W hW hWS
    exact finite_held_completed_window_mass Qf Qr bf br c (T := T) (low := low) (high := high)
      (x := x) (y := y) u hT h i o w offZ hW hWS
  obtain ⟨r,a,hface,hpos,j₀,j₁,u',P,hj₀,hj₁,hu,hGeom,hFred,_,_,N,h0,hN,C,hz⟩ :=
    hReg i o τ hτ w
  have hread : τ = 0 → (r,a.map) = ((τ,c),w.map) :=
    fun ht ↦ congrArg Subtype.val (hface ht)
  have hc : τ = 0 → 0 ≤ P.linearization.index := by
    intro ht
    have hpa := hread ht
    have hb := hBase ht i o
    subst τ
    exact compact_zero_neck_state_index_nonneg (low := L₀) (high := L₁)
      (input := i) (output := o) (p₀ := r) (c := c) w a hpa
      j₀ j₁ u' P hj₀ hj₁ hu hGeom hFred hδ hl hh hb
  obtain ⟨q,hq,hp,hm,hD,hI,hS,hL,hF,hi,hb⟩ :=
    compact_finite_neck_state_index_lower_bound L₀ L₁ Qf Qr bf br δ low high i o
      τ c w r j₀ j₁ u' P N hN C hz
  exact ⟨r,a,hread,hpos,j₀,j₁,u',P,hj₀,hj₁,hu,hGeom,hFred,N,h0,hN,C,hz,
    q,hq,hp,hm,hD,hI,hS,hL,hF,hi,hb,fun ht ↦ (hc ht).trans hi.ge⟩

end Compact
end JainFirst.Unconditional.CompactHomotopyEquationPassage

/-- info: 'JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_central_window_and_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactHomotopyEquationPassage.finite_held_central_window_and_index
