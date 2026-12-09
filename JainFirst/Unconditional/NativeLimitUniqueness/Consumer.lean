module

public import JainFirst.Unconditional.NativeLimitUniqueness.Assembly
public import JainFirst.Unconditional.NativeLimitUniqueness.StripNativeLifts
public import JainFirst.Unconditional.NativeLimitUniqueness.MixedNativeLifts
public import JainFirst.Unconditional.Gluing.CollarAcceptance
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.InteriorBuildings
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Floer.V2.Bubbling

/-!
# Uniqueness for the actual native convergence consumer

The two convergence witnesses in `Gluing.nativeConv` may use different
configuration lifts at every index. Their equality in the original native
moduli quotient supplies the actual source translations used by the strip,
disc and mixed comparisons. All nine ordered cases therefore identify the
original elements of the class-stratified stable compactification.

`nativeConv_unique` is precisely the uniqueness conjunct used by
`Gluing.FibreConvergence`. It assumes neither uniqueness nor invariance of
arbitrary full-building convergence, and introduces no extraction premise.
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

/-- Native limit uniqueness with carrier nonemptiness constructed from
the first point of the original moduli sequence itself. -/
def UnaryNativeLimitUniqueness (hI : DiscFaceInputs D J μ)
    (hU : UnaryComponentStable D J) (a b : O) : Prop :=
  ∀ (input output : D.Generators a b) (B : NativeInterface.RelativeClass L)
    (seq : ℕ → D.OneDimensionalPolygons ![a,b] (unaryInputs D a b input) output B),
    letI : Nonempty (FullBuilding D J) := ⟨interiorBuilding D J hU Nat.one_pos
      (seq 0).val.val⟩
    ∀ c c' : Floer.V2.StableCompactification D J μ ![a,b] (unaryInputs D a b input) output B,
      Gluing.nativeConv (assembledFaceBuildings D J μ hU (discFaceBuilding μ hI))
        ![a,b] (unaryInputs D a b input) output B seq c →
      Gluing.nativeConv (assembledFaceBuildings D J μ hU (discFaceBuilding μ hI))
        ![a,b] (unaryInputs D a b input) output B seq c' → c = c'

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
/-- Designated native faces agree even when their full-convergence
witnesses use different lifts of the same original moduli sequence. -/
theorem face_fullConverges_unique_lifts
    (u u' : ℕ → U)
    (hpoint : ∀ n, moduliPoint D X x output (u n) = moduliPoint D X x output (u' n))
    (f g : NativeInterface.CodimensionOneFaces D J μ X x output)
    (hf : FullConverges D J X x output u
      (faceMap D J μ hU (discFaceBuilding μ hI) 1 X x output f))
    (hg : FullConverges D J X x output u'
      (faceMap D J μ hU (discFaceBuilding μ hI) 1 X x output g)) : f = g := by
  let toBubble (k : Floer.V2.StationaryBubbles D J μ 1 X x output) :
      Floer.V2.StationaryBubbleAt D J μ a b input output :=
    bubblesAt (D := D) (J := J) (μ := μ) («X» := X) («x» := x) (z := output) k
  rcases f with f | f <;> rcases g with g | g
  · change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f) at hf
    change FullConverges D J X x output u' (positiveFaceBuilding D J X x output hU g) at hg
    exact congrArg Sum.inl (positive_fullConverges_unique_lifts hTP hU (hI.markedStripData a b)
      hMass hab canonicalDomain (hI.closed a) (hI.closed b) u u' hpoint f g hf hg)
  · change FullConverges D J X x output u (positiveFaceBuilding D J X x output hU f) at hf
    change FullConverges D J X x output u' (faceBuildingAt hI (toBubble g)) at hg
    exact (not_positive_and_disc_fullConverges_lifts (D := D) (J := J) (μ := μ)
      (a := a) (b := b) (input := input) (output := output)
      hMass hω he he' hTP hI hU hab
      f (toBubble g) u u' hpoint hf hg).elim
  · change FullConverges D J X x output u (faceBuildingAt hI (toBubble f)) at hf
    change FullConverges D J X x output u' (positiveFaceBuilding D J X x output hU g) at hg
    exact (not_positive_and_disc_fullConverges_lifts (D := D) (J := J) (μ := μ)
      (a := a) (b := b) (input := input) (output := output)
      hMass hω he he' hTP hI hU hab
      g (toBubble f) u' u (fun n ↦ (hpoint n).symm) hg hf).elim
  · change FullConverges D J X x output u (faceBuildingAt hI (toBubble f)) at hf
    change FullConverges D J X x output u' (faceBuildingAt hI (toBubble g)) at hg
    have hend : input = output := (bubbleData (toBubble f)).property
    subst input
    exact congrArg Sum.inr (nativeFace_eq_of_fullConverges_lifts_of_monotone
      (D := D) (J := J) (μ := μ) (a := a) (b := b) (z := output) hω he he'
      hTP hI harea hab canonicalDomain (hI.closed a) (hI.closed b)
      (toBubble f) (toBubble g) u u' hpoint hf hg)

include hMass hω he he' hTP hab in
/-- Interior/face exclusion on the original moduli sequence, with the
two supplied configuration lifts retained. -/
theorem not_interior_and_face_fullConverges_lifts
    (u u' : ℕ → U)
    (hpoint : ∀ n, moduliPoint D X x output (u n) = moduliPoint D X x output (u' n))
    (p : D.Moduli X x output)
    (f : NativeInterface.CodimensionOneFaces D J μ X x output)
    (hp : FullConverges D J X x output u (interiorBuilding D J hU Nat.one_pos p))
    (hf : FullConverges D J X x output u'
      (faceMap D J μ hU (discFaceBuilding μ hI) 1 X x output f)) : False := by
  let toBubble (k : Floer.V2.StationaryBubbles D J μ 1 X x output) :
      Floer.V2.StationaryBubbleAt D J μ a b input output :=
    bubblesAt (D := D) (J := J) (μ := μ) («X» := X) («x» := x) (z := output) k
  rcases f with f | f
  · change FullConverges D J X x output u' (positiveFaceBuilding D J X x output hU f) at hf
    exact not_interior_and_positive_fullConverges_lifts hTP hU (hI.markedStripData a b)
      hMass hab canonicalDomain (hI.closed a) (hI.closed b) u u' hpoint p f hp hf
  · change FullConverges D J X x output u' (faceBuildingAt hI (toBubble f)) at hf
    exact not_interior_and_disc_fullConverges_lifts (D := D) (J := J) (μ := μ)
      (a := a) (b := b) (input := input) (output := output)
      hMass hω he he' hTP hI hU hab p (toBubble f) u u' hpoint hp hf

include hMass hω he he' hTP harea hab in
/-- All designated limits agree on the exact original stable
compactification, independently of the two supplied configuration lifts. -/
theorem assembled_unary_fullConverges_unique_lifts [Nonempty (FullBuilding D J)]
    (B : NativeInterface.RelativeClass L) (u u' : ℕ → U)
    (hpoint : ∀ n, moduliPoint D X x output (u n) = moduliPoint D X x output (u' n))
    (c c' : Floer.V2.StableCompactification D J μ X x output B)
    (hc : FullConverges D J X x output u
      ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).toFull 1 X x output B c))
    (hc' : FullConverges D J X x output u'
      ((assembledFaceBuildings D J μ hU (discFaceBuilding μ hI)).toFull 1 X x output B c')) :
    c = c' := by
  rcases c with p | f <;> rcases c' with q | g
  · change FullConverges D J X x output u (interiorMap D J hU 1 X x output B p) at hc
    change FullConverges D J X x output u' (interiorMap D J hU 1 X x output B q) at hc'
    rw [interiorMap_of_pos D J hU Nat.one_pos] at hc hc'
    exact congrArg Sum.inl (Subtype.ext (Subtype.ext
      (interior_fullConverges_unique_lifts hTP hU (hI.markedStripData a b) hMass hab
        canonicalDomain (hI.closed a) (hI.closed b) u u' hpoint p.val.val q.val.val hc hc')))
  · change FullConverges D J X x output u (interiorMap D J hU 1 X x output B p) at hc
    rw [interiorMap_of_pos D J hU Nat.one_pos] at hc
    exact (not_interior_and_face_fullConverges_lifts hMass hω he he' hTP hI hU hab
      u u' hpoint p.val.val g.val hc hc').elim
  · change FullConverges D J X x output u' (interiorMap D J hU 1 X x output B q) at hc'
    rw [interiorMap_of_pos D J hU Nat.one_pos] at hc'
    exact (not_interior_and_face_fullConverges_lifts hMass hω he he' hTP hI hU hab
      u' u (fun n ↦ (hpoint n).symm) q.val.val f.val hc' hc).elim
  · exact congrArg Sum.inr (Subtype.ext
      (face_fullConverges_unique_lifts hMass hω he he' hTP hI hU harea hab
        u u' hpoint f.val g.val hc hc'))

include hMass hω he he' hTP harea hab in
/-- **The literal uniqueness conjunct of `Gluing.FibreConvergence`.**
The two existential lifts in `nativeConv` are compared through their exact
pointwise moduli equality; no common-lift premise is added. -/
theorem nativeConv_unique [Nonempty (FullBuilding D J)]
    (B : NativeInterface.RelativeClass L)
    (seq : ℕ → D.OneDimensionalPolygons X x output B)
    (c c' : Floer.V2.StableCompactification D J μ X x output B)
    (hc : Gluing.nativeConv (assembledFaceBuildings D J μ hU (discFaceBuilding μ hI))
      X x output B seq c)
    (hc' : Gluing.nativeConv (assembledFaceBuildings D J μ hU (discFaceBuilding μ hI))
      X x output B seq c') : c = c' := by
  obtain ⟨u, hu, hc⟩ := hc
  obtain ⟨u', hu', hc'⟩ := hc'
  exact assembled_unary_fullConverges_unique_lifts hMass hω he he' hTP hI hU harea hab
    B u u' (fun n ↦ (hu n).trans (hu' n).symm) c c' hc hc'

include hMass hω he he' hTP harea hab in
/-- The native-convergence contract without an extra full-building
existence premise: the given moduli sequence supplies that instance. -/
theorem unary_nativeConv_uniqueness : UnaryNativeLimitUniqueness hI hU a b := by
  intro input output B seq
  let : Nonempty (FullBuilding D J) := ⟨interiorBuilding D J hU Nat.one_pos (seq 0).val.val⟩
  intro c c' hc hc'
  exact nativeConv_unique hMass hω he he' hTP hI hU harea hab B seq c c' hc hc'

end JainFirst.Unconditional.NativeLimitUniqueness
