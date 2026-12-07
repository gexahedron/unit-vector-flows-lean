module

public import JainFirst.Unconditional.DiscResidual.Main
public import JainFirst.Native.NativeDiscFacePreglueFaces
public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
public import JainFirst.Native.NativeDiscFacePreglueTrine
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.NativeHeightTrineFibre
public import JainFirst.Pairwise.NativeHeightTorusFibre
public import JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Native.NativeDiscFacePreglueFaces

/-!
# The residual control of every required disc-face carrier

Action `face-pregluing--disc-residual`, deliverable D7. Each carrier supplies its own
holomorphicity for the structure of its datum frozen at the side time; the complete residual
control `ResidualControl` (support, pointwise bound, weighted `L⁴` bound with rate `ε²` and limit,
`StripLp 4` packaging) then follows from `exists_residualControl` (`Main.lean`).

* `fibrePreglue`: under `hJ : A.complexStructure.freezeSmooth (sideTime upper) = J`.
* `stationaryBubblePreglue`: under the two fixed-boundary-structure identities of the pair datum
  (frozen at `0` it is `J X`, at `1` it is `J Y`).
* `ordinaryPreglue`: every stage (the empty stage included), both sides, no hypothesis; one
  constant for the complete face carrier of a stage (all chords, both sides, all fibre elements),
  whose finiteness is derived (`OrdinaryStage.chordFiniteness` and the round fibre instances).
* `trineFibrePreglue`: no hypothesis; one constant for the complete face carrier whenever its
  chords are finite, in particular for `0 < εL < π` (`prescribedHeightChordEquiv`).
* `trinePreglue`: no hypothesis, at its own node `C.profile.point.re`.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

/-! ### Original evaluation fibres -/

section Fibre

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool}
  {J : SmoothAlmostComplexStructure I M} {μ : DiscClass (sideBrane L₀ L₁ upper) → ℤ}

theorem fibreDisc_frozenHolomorphic (hJ : A.complexStructure.freezeSmooth (sideTime upper) = J)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    (fibreDisc a).disc.IsHolomorphic (A.complexStructure.freezeSmooth (sideTime upper)) := by
  rw [hJ]
  exact fibreDisc_holomorphic a

/-- (D7) The complete residual control of `fibrePreglue`. -/
theorem exists_residualControl_fibrePreglue (hω : form.IsNondegenerate)
    (hJ : A.complexStructure.freezeSmooth (sideTime upper) = J)
    (a : MaslovTwoEvaluationFiber J μ (sideChordPoint x upper)) :
    ∃ C : ℝ, ResidualControl A upper (fun node _ hε ↦ fibrePreglue hω a node hε) C :=
  exists_residualControl hω (fibreDisc a) (fibreDisc_frozenHolomorphic hJ a)

end Fibre

/-! ### Stationary-disc faces -/

section Stationary

open JainFirst.Floer.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : FloerGeometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}
  {X Y : O} {input output : D.Generators X Y}

/-- The disc of every stationary-disc face is holomorphic for the pair datum frozen at its side,
given the two fixed boundary structures of that datum. -/
theorem stationaryBubbleDisc_frozenHolomorphic
    (h0 : (D.pairData X Y).complexStructure.freezeSmooth 0 = J X)
    (h1 : (D.pairData X Y).complexStructure.freezeSmooth 1 = J Y)
    (b : StationaryBubbleAt D J μ X Y input output) :
    (stationaryBubbleDisc b).disc.IsHolomorphic
      ((D.pairData X Y).complexStructure.freezeSmooth (sideTime (stationaryBubbleSide b))) := by
  obtain ⟨a | a, h⟩ := b
  · change (fibreDisc (x := output) (upper := false) a).disc.IsHolomorphic
      ((D.pairData X Y).complexStructure.freezeSmooth 0)
    rw [h0]
    exact fibreDisc_holomorphic (x := output) (upper := false) a
  · change (fibreDisc (x := output) (upper := true) a).disc.IsHolomorphic
      ((D.pairData X Y).complexStructure.freezeSmooth 1)
    rw [h1]
    exact fibreDisc_holomorphic (x := output) (upper := true) a

/-- (D7) The complete residual control of `stationaryBubblePreglue`, for every face `b`. -/
theorem exists_residualControl_stationaryBubblePreglue (hω : form.IsNondegenerate)
    (h0 : (D.pairData X Y).complexStructure.freezeSmooth 0 = J X)
    (h1 : (D.pairData X Y).complexStructure.freezeSmooth 1 = J Y)
    (b : StationaryBubbleAt D J μ X Y input output) :
    ∃ C : ℝ, ResidualControl (D.pairData X Y) (stationaryBubbleSide b)
      (fun node _ hε ↦ stationaryBubblePreglue hω b node hε) C :=
  exists_residualControl hω (stationaryBubbleDisc b)
    (stationaryBubbleDisc_frozenHolomorphic h0 h1 b)

/-- The stationary-disc face as a holomorphic attached disc of the pair datum. -/
def stationaryBubbleMember (h0 : (D.pairData X Y).complexStructure.freezeSmooth 0 = J X)
    (h1 : (D.pairData X Y).complexStructure.freezeSmooth 1 = J Y)
    (b : StationaryBubbleAt D J μ X Y input output) :
    HolomorphicAttachedDisc (D.pairData X Y) (L X) (L Y) :=
  ⟨output, stationaryBubbleSide b, stationaryBubbleDisc b,
    stationaryBubbleDisc_frozenHolomorphic h0 h1 b⟩

/-- (D6/D7) One constant for every stationary-disc face of a finite face carrier. -/
theorem exists_common_residualControl_stationaryBubblePreglue
    [Finite (StationaryBubbleAt D J μ X Y input output)] (hω : form.IsNondegenerate)
    (h0 : (D.pairData X Y).complexStructure.freezeSmooth 0 = J X)
    (h1 : (D.pairData X Y).complexStructure.freezeSmooth 1 = J Y) :
    ∃ C : ℝ, ∀ b : StationaryBubbleAt D J μ X Y input output,
      ResidualControl (D.pairData X Y) (stationaryBubbleSide b)
        (fun node _ hε ↦ stationaryBubblePreglue hω b node hε) C :=
  exists_common_residualControl hω (stationaryBubbleMember h0 h1)

end Stationary

/-! ### Ordinary stages -/

section Ordinary

open _root_.JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

variable {V Eg : Type} [Fintype V] [Fintype Eg] [DecidableEq Eg]
  {G : Graph V Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart Eg → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

/-- (D7) The complete residual control of `ordinaryPreglue`: every stage, the empty stage
included, both sides, no hypothesis. -/
theorem exists_residualControl_ordinaryPreglue {s : Finset Eg}
    {x : mixedStageChord G (P.data s) s} {upper : Bool}
    (a : OrdinaryFaceFibre G φ P s x upper) :
    ∃ C : ℝ, ResidualControl (P.data s) upper (fun node _ hε ↦ ordinaryPreglue a node hε) C :=
  exists_residualControl (sphereProductForm_isSymplectic (Dart Eg)).isNondegenerate (fibreDisc a)
    (ordinaryFibreDisc_physicalHolomorphic a)

variable (P) in
/-- The complete disc-face carrier of a stage: all chords, both sides, all fibre elements. -/
abbrev OrdinaryFaceCarrier (s : Finset Eg) :=
  Σ (x : mixedStageChord G (P.data s) s) (upper : Bool), OrdinaryFaceFibre G φ P s x upper

theorem finite_ordinaryFaceFibre (s : Finset Eg) (x : mixedStageChord G (P.data s) s)
    (upper : Bool) : Finite (OrdinaryFaceFibre G φ P s x upper) := by
  cases upper
  · have h := OrdinaryNativePotentials.lowerFibre_finite G φ axes F aL P s
      ⟨x.val chordStart, x.property.1⟩
    rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P s 0 (Or.inl rfl)] at h
    exact h
  · have h := OrdinaryNativePotentials.upperFibre_finite G φ axes F aL P s
      ⟨x.val chordFinish, x.property.2.1⟩
    rw [OrdinaryNativePotentials.boundaryStructure_eq_round G φ axes F aL P s 1 (Or.inr rfl)] at h
    exact h

/-- The complete face carrier of every stage is finite (derived, not assumed). -/
theorem finite_ordinaryFaceCarrier (s : Finset Eg) : Finite (OrdinaryFaceCarrier P s) := by
  have := chordFiniteness G φ axes F aL P s
  have := finite_ordinaryFaceFibre (P := P) s
  infer_instance

/-- A member of the complete face carrier as a holomorphic attached disc of `P.data s`. -/
def ordinaryFaceMember {s : Finset Eg} (c : OrdinaryFaceCarrier P s) :
    HolomorphicAttachedDisc (P.data s) G.vertexConstraint (edgeStage s) :=
  ⟨c.1, c.2.1, fibreDisc c.2.2, ordinaryFibreDisc_physicalHolomorphic c.2.2⟩

/-- (D7) One constant for the COMPLETE disc-face carrier of a stage (all chords, both sides, all
fibre elements), every stage including the empty one, with no hypothesis. -/
theorem exists_common_residualControl_ordinaryPreglue (s : Finset Eg) :
    ∃ C : ℝ, ∀ c : OrdinaryFaceCarrier P s,
      ResidualControl (P.data s) c.2.1 (fun node _ hε ↦ ordinaryPreglue c.2.2 node hε) C := by
  have := finite_ordinaryFaceCarrier (P := P) s
  exact exists_common_residualControl (sphereProductForm_isSymplectic (Dart Eg)).isNondegenerate
    (ordinaryFaceMember (P := P) (s := s))

end Ordinary

/-! ### The selected trine family -/

section TrineFibre

open Floer.SplitProduct Pairwise.TrineAmbient JainFirst.Analysis

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}

/-- (D7) The complete residual control of `trineFibrePreglue`, no hypothesis. -/
theorem exists_residualControl_trineFibrePreglue
    {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
    (b : TrineFaceFibre F a x upper) :
    ∃ C : ℝ, ResidualControl (F.data a) upper (fun node _ hε ↦ trineFibrePreglue b node hε) C :=
  exists_residualControl isSymplectic_trineProductForm.isNondegenerate (fibreDisc b)
    (trineFibreDisc_physicalHolomorphic b)

variable (F a) in
/-- The complete trine disc-face carrier: all chords, both sides, all fibre elements. -/
abbrev TrineFaceCarrier :=
  Σ (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool),
    TrineFaceFibre F a x upper

theorem finite_trineFaceFibre (x : HamiltonianChord (F.data a) globalTrine globalEquators)
    (upper : Bool) : Finite (TrineFaceFibre F a x upper) := by
  cases upper
  · exact Pairwise.NativeHeightTrine.finite_evaluationFiber ⟨x.val chordStart, x.property.1⟩
  · exact Pairwise.NativeHeightTorus.finite_evaluationFiber ⟨x.val chordFinish, x.property.2.1⟩

/-- The chords of the selected trine datum are finite at every scale `0 < εL < π`. -/
theorem finite_trineChords (hε : 0 < εL) (hπ : εL < Real.pi) :
    Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
  Finite.of_equiv _ (prescribedHeightChordEquiv (F.data a) εL (F.height a) hε hπ)

theorem finite_trineFaceCarrier [Finite (HamiltonianChord (F.data a) globalTrine globalEquators)] :
    Finite (TrineFaceCarrier F a) := by
  have := finite_trineFaceFibre (F := F) (a := a)
  infer_instance

/-- A member of the trine face carrier as a holomorphic attached disc of `F.data a`. -/
def trineFaceMember (c : TrineFaceCarrier F a) :
    HolomorphicAttachedDisc (F.data a) globalTrine globalEquators :=
  ⟨c.1, c.2.1, fibreDisc c.2.2, trineFibreDisc_physicalHolomorphic c.2.2⟩

/-- (D7) One constant for the complete trine face carrier, whenever its chords are finite. -/
theorem exists_common_residualControl_trineFibrePreglue
    [Finite (HamiltonianChord (F.data a) globalTrine globalEquators)] :
    ∃ C : ℝ, ∀ c : TrineFaceCarrier F a,
      ResidualControl (F.data a) c.2.1 (fun node _ hε ↦ trineFibrePreglue c.2.2 node hε) C := by
  have := finite_trineFaceCarrier (F := F) (a := a)
  exact exists_common_residualControl isSymplectic_trineProductForm.isNondegenerate
    (trineFaceMember (F := F) (a := a))

/-- (D7) One constant for the complete trine face carrier at every scale `0 < εL < π`, where the
chord finiteness is the published `prescribedHeightChordEquiv`. -/
theorem exists_common_residualControl_trineFibrePreglue_of_scale (hε : 0 < εL)
    (hπ : εL < Real.pi) :
    ∃ C : ℝ, ∀ c : TrineFaceCarrier F a,
      ResidualControl (F.data a) c.2.1 (fun node _ hε ↦ trineFibrePreglue c.2.2 node hε) C := by
  have := finite_trineChords (F := F) (a := a) hε hπ
  exact exists_common_residualControl_trineFibrePreglue

end TrineFibre

section Trine

open Floer.SplitProduct Pairwise.TrineAmbient

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output}

/-- (D7) The complete residual control of the retained trine configuration's disc, for every
node; `trinePreglue C` is its member at the node `C.profile.point.re`. -/
theorem exists_residualControl_trineAttachedDisc (C : TrineHeightCriticalDiscConfiguration u) :
    ∃ K : ℝ, ResidualControl D C.upper (fun node _ hε ↦
      compactifiedMap isSymplectic_trineProductForm.isNondegenerate (trineAttachedDisc C) node hε)
      K :=
  exists_residualControl isSymplectic_trineProductForm.isNondegenerate (trineAttachedDisc C)
    (trineAttachedDisc_holomorphic C)

/-- (D7) `trinePreglue` itself: one constant `K`, chosen before the scale, with the pointwise
profile bound at the configuration's node and the `StripLp 4` packaging of every
representation. -/
theorem exists_trinePreglue_residual_le (C : TrineHeightCriticalDiscConfiguration u) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ z ∈ Floer.openStrip,
        residualNorm D (trinePreglue C hε) z ≤
          K * profile ε (sideCoordinate C.upper C.profile.point.re z)) ∧
      (∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ (δ B : ℝ), 0 ≤ δ → 0 ≤ B →
        ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F),
          AEStronglyMeasurable f (volume.restrict Floer.openStrip) →
          (∀ᵐ z ∂(volume.restrict Floer.openStrip),
            ‖f z‖ ≤ B * Real.exp (δ * |z.1|) * residualNorm D (trinePreglue C hε) z) →
          ∃ g : StripLp (E := F) 4, (g : ℝ × ℝ → F) =ᵐ[volume.restrict Floer.openStrip] f ∧
            ‖g‖ ≤ B * (K * profileLpConst) * Real.exp (δ * (|C.profile.point.re| + 1 / 4)) *
              Real.sqrt ε) := by
  obtain ⟨K, hK⟩ := exists_residualControl_trineAttachedDisc C
  exact ⟨K, hK.nonneg, fun ε hε hε1 z hz ↦ hK.pointwise C.profile.point.re ε hε hε1 z hz,
    fun ε hε hε1 δ B hδ hB F _ _ f hf hfb ↦
      hK.stripLp C.profile.point.re ε hε hε1 δ B hδ hB f hf hfb⟩

end Trine

end JainFirst.Unconditional.DiscResidual
