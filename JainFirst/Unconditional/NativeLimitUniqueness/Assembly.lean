module

public import JainFirst.Unconditional.NativeLimitUniqueness.StripNative
public import JainFirst.Unconditional.NativeLimitUniqueness.MixedNative
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscNative
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.InteriorBuildings
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Floer.V2.Bubbling

/-!
# Uniqueness on the original stable compactification set

All nine ordered combinations of interior, positive broken face and stationary
disc face are handled on the identical original sequence. The conclusion is
equality of the original class-stratified `StableCompactification` elements.
No Hausdorffness or uniqueness of arbitrary full buildings is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.UnaryStrip NativeInterface.V2
  Extraction DiscFaceBuildings NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Contract

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The exact designated unary uniqueness contract. Nonemptiness of the full
building carrier is constructed from the first configuration of the supplied
sequence, so this definition adds no existence assumption. The assigned
interior, positive and disc buildings are the original assembled ones. -/
def UnaryLimitUniqueness (hI : DiscFaceInputs D J μ)
    (hU : UnaryComponentStable D J) (a b : O) : Prop :=
  ∀ (input output : D.Generators a b) (B : NativeInterface.RelativeClass L)
    (u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output),
    letI : Nonempty (FullBuilding D J) := ⟨interiorBuilding D J hU Nat.one_pos
      (moduliPoint D ![a,b] (unaryInputs D a b input) output (u 0))⟩
    ∀ c c' : Floer.V2.StableCompactification D J μ ![a,b] (unaryInputs D a b input) output B,
      FullConverges D J ![a,b] (unaryInputs D a b input) output u
        ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).toFull
          1 ![a,b] (unaryInputs D a b input) output B c) →
      FullConverges D J ![a,b] (unaryInputs D a b input) output u
        ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).toFull
          1 ![a,b] (unaryInputs D a b input) output B c') → c = c'

end Contract

section Assembly

variable {E H M O W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}
  {a b : O} {input output : D.Generators a b}

local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input
local notation "U" => D.Configurations X x output

variable (hMass : CompactMassReadback (D.pairData a b) (L a) (L b))
  (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
  (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
  (hTP : TwoPointCharts I M) (hI : DiscFaceInputs D J μ)
  (hU : UnaryComponentStable D J)
  (harea : ∀ (l : O) (d : Disc I (L l)), d.area form = Real.pi * (μ l d.relClass : ℝ))
  (hab : a ≠ b)

include hMass hω he he' hTP harea hab in
/-- The complete designated native face is unique, including the comparison
between a positive broken pair and a stationary disc face. -/
theorem face_fullConverges_unique
    (u : ℕ → U) (f g : NativeInterface.CodimensionOneFaces D J μ X x output)
    (hf : FullConverges D J X x output u
      (faceMap D J μ hU (discFaceBuilding μ hI) 1 X x output f))
    (hg : FullConverges D J X x output u
      (faceMap D J μ hU (discFaceBuilding μ hI) 1 X x output g)) : f = g := by
  let toBubble (k : Floer.V2.StationaryBubbles D J μ 1 X x output) :
      Floer.V2.StationaryBubbleAt D J μ a b input output :=
    bubblesAt (D := D) (J := J) (μ := μ) («X» := X) («x» := x) (z := output) k
  rcases f with f | f <;> rcases g with g | g
  · change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f) at hf
    change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU g) at hg
    exact congrArg Sum.inl (positive_fullConverges_unique hTP hU (hI.markedStripData a b)
      hMass hab canonicalDomain (hI.closed a) (hI.closed b) u f g hf hg)
  · change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f) at hf
    change FullConverges D J X x output u (faceBuildingAt hI (toBubble g)) at hg
    exact (not_positive_and_disc_fullConverges (D := D) (J := J) (μ := μ)
      (a := a) (b := b) (input := input) (output := output)
      hMass hω he he' hTP hI hU hab
      f (toBubble g) u hf hg).elim
  · change FullConverges D J X x output u (faceBuildingAt hI (toBubble f)) at hf
    change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU g) at hg
    exact (not_positive_and_disc_fullConverges (D := D) (J := J) (μ := μ)
      (a := a) (b := b) (input := input) (output := output)
      hMass hω he he' hTP hI hU hab
      g (toBubble f) u hg hf).elim
  · change FullConverges D J X x output u (faceBuildingAt hI (toBubble f)) at hf
    change FullConverges D J X x output u (faceBuildingAt hI (toBubble g)) at hg
    have hend : input = output := (bubbleData (toBubble f)).property
    subst input
    exact congrArg Sum.inr (nativeFace_eq_of_fullConverges_of_monotone
      (D := D) (J := J) (μ := μ) (a := a) (b := b) (z := output) hω he he'
      hTP hI harea hab (toBubble f) (toBubble g) u hf hg)

include hMass hω he he' hTP hab in
/-- An original interior and any designated native face cannot be limits of
the identical original configuration sequence. -/
theorem not_interior_and_face_fullConverges
    (u : ℕ → U) (p : D.Moduli X x output)
    (f : NativeInterface.CodimensionOneFaces D J μ X x output)
    (hp : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos p))
    (hf : FullConverges D J X x output u
      (faceMap D J μ hU (discFaceBuilding μ hI) 1 X x output f)) : False := by
  let toBubble (k : Floer.V2.StationaryBubbles D J μ 1 X x output) :
      Floer.V2.StationaryBubbleAt D J μ a b input output :=
    bubblesAt (D := D) (J := J) (μ := μ) («X» := X) («x» := x) (z := output) k
  rcases f with f | f
  · change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f) at hf
    exact not_interior_and_positive_fullConverges hTP hU (hI.markedStripData a b)
      hMass hab u p f hp hf
  · change FullConverges D J X x output u (faceBuildingAt hI (toBubble f)) at hf
    exact not_interior_and_disc_fullConverges (D := D) (J := J) (μ := μ)
      (a := a) (b := b) (input := input) (output := output)
      hMass hω he he' hTP hI hU hab p (toBubble f) u hp hf

include hMass hω he he' hTP harea hab in
/-- **Designated limit uniqueness in the original stable compactification.**
The three same-type comparisons and all mixed comparisons have been proved
from the two actual native convergence readings. The full class stratum and
both original complete chords are retained in the conclusion. -/
theorem assembled_unary_fullConverges_unique [Nonempty (FullBuilding D J)]
    (B : NativeInterface.RelativeClass L) (u : ℕ → U)
    (c c' : Floer.V2.StableCompactification D J μ X x output B)
    (hc : FullConverges D J X x output u
      ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).toFull 1 X x output B c))
    (hc' : FullConverges D J X x output u
      ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).toFull 1 X x output B c')) :
    c = c' := by
  rcases c with p | f <;> rcases c' with q | g
  · change FullConverges D J X x output u (interiorMap D J hU 1 X x output B p) at hc
    change FullConverges D J X x output u (interiorMap D J hU 1 X x output B q) at hc'
    rw [interiorMap_of_pos D J hU Nat.one_pos] at hc hc'
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext
      (interior_fullConverges_unique hTP hU (hI.markedStripData a b) hMass hab canonicalDomain
        (hI.closed a) (hI.closed b) u p.val.val q.val.val hc hc')))
  · change FullConverges D J X x output u (interiorMap D J hU 1 X x output B p) at hc
    rw [interiorMap_of_pos D J hU Nat.one_pos] at hc
    exact (not_interior_and_face_fullConverges hMass hω he he' hTP hI hU hab
      u p.val.val g.val hc hc').elim
  · change FullConverges D J X x output u (interiorMap D J hU 1 X x output B q) at hc'
    rw [interiorMap_of_pos D J hU Nat.one_pos] at hc'
    exact (not_interior_and_face_fullConverges hMass hω he he' hTP hI hU hab
      u q.val.val f.val hc' hc).elim
  · exact congrArg Sum.inr (Subtype.ext
      (face_fullConverges_unique hMass hω he he' hTP hI hU harea hab u f.val g.val hc hc'))

include hMass hω he he' hTP harea hab in
/-- The exact unary contract, with carrier nonemptiness supplied by the
original sequence itself. All analytic premises are discharged for the paper
families in `Main`; this theorem adds no extraction or uniqueness premise. -/
theorem unary_limit_uniqueness : UnaryLimitUniqueness hI hU a b := by
  intro input output B u
  let : Nonempty (FullBuilding D J) := ⟨interiorBuilding D J hU Nat.one_pos
    (moduliPoint D ![a,b] (unaryInputs D a b input) output (u 0))⟩
  intro c c' hc hc'
  exact assembled_unary_fullConverges_unique hMass hω he he' hTP hI hU harea hab B u c c' hc hc'

end Assembly

end JainFirst.Unconditional.NativeLimitUniqueness
