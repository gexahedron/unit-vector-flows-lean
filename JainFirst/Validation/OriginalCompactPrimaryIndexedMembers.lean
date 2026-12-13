module

public import JainFirst.Unconditional.CompactCompositionInverse.Three
public import JainFirst.Unconditional.CompactCompositionInverse.Original
public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates

/-!
# Fixed members before the relative compact tuple

Keep both conclusions on every original solution, not just the implication
for a rigid solution. No direction is selected a second time. The residual
event can be intersected with further primary requirements before applying
the prescribed open-set choice. It is independent of the relative tuple.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPreglueResidual

variable {A B : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}

local notation "OneFeature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)
local notation "OneJet" => (OneFeature × (Point →L[ℝ] OneFeature))

local instance compactFixedIndexedOneJetProper : ProperSpace OneJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ OneFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] OneFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ OneJet

/-- Both conclusions concern the same weighted family, member and square.
The first is unconditional in the index; the second applies at index zero. -/
def IndexedDirection (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (L₀ L₁ : Set (Dart E → UnitSphere)) (K : CompactContinuationFamily (E := E) A B)
    (δ : ℝ) (a : HilbertParameters) : Prop :=
  ∀ (i : HamiltonianChord B L₀ L₁) (o : HamiltonianChord A L₀ L₁)
    (u : ContinuationStrip (K.family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁) i.val o.val),
    IndexedAt (Z := OneJet) K.family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) i.val o.val (a,u.map) ∧
    (AtIndex (Z := OneJet) (family := K.family) (a := a) low high δ u 0 →
      Nonempty (RigidComponent low high K.family a δ u))

variable {δ : ℝ}

private theorem indexed_direction_residual [Nonempty (Dart E)]
    (m : NondegenerateEnd A L₀ L₁)
    (h₀ : IsCompact L₀) (h₁ : IsCompact L₁)
    {P N : StripData (sphereProductForm (Dart E))}
    (K : CompactContinuationFamily (E := E) N P)
    [Finite (HamiltonianChord P L₀ L₁)] [Finite (HamiltonianChord N L₀ L₁)]
    (hp : Weights P m.low m.high L₀ L₁ δ) (hn : Weights N m.low m.high L₀ L₁ δ) :
    ∀ᶠ a in residual HilbertParameters, IndexedDirection m.low m.high L₀ L₁ K δ a := by
  have := m.low_boundaryless
  have := m.high_boundaryless
  have := m.low_manifold
  have := m.high_manifold
  have hl : m.low.Valid hND :=
    ⟨m.low_manifold,m.nondegenerate.1,by rw [m.low_support]; exact h₀⟩
  have hh : m.high.Valid hND :=
    ⟨m.high_manifold,m.nondegenerate.2.1,by rw [m.high_support]; exact h₁⟩
  unfold IndexedDirection
  refine eventually_all.mpr fun i ↦ eventually_all.mpr fun o ↦ ?_
  obtain ⟨gp,hgp,hsp⟩ := hp.1 i
  obtain ⟨gn,hgn,hsn⟩ := hn.1 o
  have he : ∀ a (u : ContinuationStrip (K.family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁)
      i.val o.val), ContinuationStripFullEndJets u δ := by
    intro a u
    obtain ⟨rp,hrp,hδp,hJetp⟩ := hp.2 false (s₀ := 1) (K.family.exact_positive a)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u i rfl
    obtain ⟨rn,hrn,hδn,hJetn⟩ := hn.2 true (s₀ := 0) (K.family.exact_negative a)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u o rfl
    exact ⟨rp,rn,hrp,hrn,hδp,hδn,hJetp,hJetn,
      continuationGlobalClosedStripJets_of_twoEnds u i.property.2.2.1
        o.property.2.2.1 hrp hrn hJetp hJetn⟩
  exact residual_rigid_components m.low m.high hl hh K.family m.low_support
    m.high_support i o hgp hgn hsp hsn he

/-- The ordinary inverse hypotheses and the actual all-solution state
index certificates can be requested at each of the initial six parameters.
The two directions share their endpoint weights, not their operators. -/
theorem indexed_members_residual [Nonempty (Dart E)] (T : Fin 3 → RoundTrip E)
    (h : ∀ j, Supplied (T j) δ) :
    ∀ᶠ z in residual HilbertParameters, z ∈ Members T δ ∧ ∀ j,
      IndexedDirection (T j).transverse.low (T j).transverse.high
        (T j).lower (T j).upper (T j).forward δ z ∧
      IndexedDirection (T j).transverse.low (T j).transverse.high
        (T j).lower (T j).upper (T j).reverse δ z := by
  have hAll : ∀ᶠ z in residual HilbertParameters, ∀ j,
      IndexedDirection (T j).transverse.low (T j).transverse.high
        (T j).lower (T j).upper (T j).forward δ z ∧
      IndexedDirection (T j).transverse.low (T j).transverse.high
        (T j).lower (T j).upper (T j).reverse δ z := by
    refine eventually_all.mpr fun j ↦ ?_
    obtain ⟨h₀,h₁,⟨hb,hf⟩,hm,hg⟩ := h j
    let _ : Finite (T j).Outer := hf
    let _ : Finite (T j).Middle := hg
    exact (indexed_direction_residual (T j).transverse h₀ h₁ (T j).forward hm hb).and
      (indexed_direction_residual (T j).transverse h₀ h₁ (T j).reverse hb hm)
  filter_upwards [hAll] with z hz
  refine ⟨?_,hz⟩
  change ∀ j, RegularAt (T j) δ z z
  intro j
  exact ⟨fun i o u ↦ ((hz j).1 i o u).2,fun i o u ↦ ((hz j).2 i o u).2⟩

end JainFirst.Unconditional.CompactCompositionInverse

/-- info: 'JainFirst.Unconditional.CompactCompositionInverse.indexed_members_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CompactCompositionInverse.indexed_members_residual
