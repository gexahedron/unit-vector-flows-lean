module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightedContribution
import all JainFirst.NativeInterface.V2.Boundary

/-! At an actual full boundary limit already identified with a native positive
face, its building class and the eventual source class are the sum of the
classes of its two original ordered isolated strip orbits. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option pp.sorrySource true

variable {E H M O R : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CommRing R]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O} {input output : D.Generators a b}

local notation "X" => (![a,b] : Fin 2 → O)
local notation "xs" => unaryInputs D a b input
local notation "Triples" => UnaryIsolatedOrbitTriples D a b input output
local notation "Positive" => Floer.V2.PositiveBroken D X xs output
local notation "Source" => D.Configurations X xs output

/-- The pointwise boundary identity, recording the exact full building and
realized positive face, its full signed class, and the weights of the original
approaching sequence (not of a chosen replacement gluing sequence). -/
def NativePositiveBoundaryWeight (μ : ∀ a, DiscClass (L a) → ℤ)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D X d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (hU : UnaryComponentStable D J) (T : FullBuilding D J)
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ)
    (orbitWeight : ∀ {i o : D.Generators a b}, StripModuli i o → R)
    (sourceWeight : ℕ → R) : Prop :=
  ∃ t : Triples,
    let f : Positive := isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2
    T = positiveFaceBuilding D J X xs output hU f ∧
      FaceRealization D J μ X xs output (.inl f) T ∧
      T.class D J = unaryIsolatedOrbitTripleClass t ∧
      nativeClassCoefficient w (T.class D J) = orbitWeight t.2.2.val * orbitWeight t.2.1.val ∧
      ∀ᶠ n in atTop, sourceWeight n = orbitWeight t.2.2.val * orbitWeight t.2.1.val

/-- Attach the original character to a given actual full limit. Positive
classification supplies a face of this very building; full convergence
supplies the signed class of this very sequence. Neither is inferred from a
coefficient sum, a selected collar, or uniqueness of limits. -/
theorem nativePositiveBoundaryWeight_of_fullConverges
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D X d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (hU : UnaryComponentStable D J) {u : ℕ → Source} {T : FullBuilding D J}
    (h : FullConverges D J X xs output u T)
    (hBoundary : ∃ f : Positive, T = positiveFaceBuilding D J X xs output hU f ∧
      FaceRealization D J μ X xs output (.inl f) T)
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ)
    (orbitWeight : ∀ {i o : D.Generators a b}, StripModuli i o → R)
    (sourceWeight : ℕ → R)
    (hOrbit : ∀ {i o : D.Generators a b} (q : StripModuli i o),
      nativeClassCoefficient w (nativeUnaryStripOrbitClass (D := D) (a := a) (b := b) q) =
        orbitWeight q)
    (hRead : ∀ n, nativeClassCoefficient w (D.configurationClass X xs output (u n)) =
      sourceWeight n) :
    NativePositiveBoundaryWeight (D := D) (J := J) (μ := μ) (input := input) (output := output)
      hData d hLa hLb hU T w (@orbitWeight) sourceWeight := by
  obtain ⟨f, hT, hFace⟩ := hBoundary
  obtain ⟨m, q₀, q₁, hF⟩ := exists_isolatedFace hData d hLa hLb f
  let t : Triples := ⟨m, q₀, q₁⟩
  let p : Positive := isolatedFace hData d hLa hLb t.1 t.2.1 t.2.2
  have hp : f = p := hF
  have hT' : T = positiveFaceBuilding D J X xs output hU p :=
    hT.trans (congrArg (positiveFaceBuilding D J X xs output hU) hp)
  have hFace' : FaceRealization D J μ X xs output (.inl p) T := hp ▸ hFace
  have hClass : T.class D J = unaryIsolatedOrbitTripleClass t :=
    (congrArg (fun C : FullBuilding D J ↦ C.class D J) hT').trans
      ((positiveFace_class D J X xs output hU p).trans
        (positiveBrokenClass_isolatedOrbitTriple hData d hLa hLb t))
  have hProduct : nativeClassCoefficient w (T.class D J) =
      orbitWeight t.2.2.val * orbitWeight t.2.1.val := by
    rw [hClass, unaryIsolatedOrbitTripleClass, nativeClassCoefficient_add, hOrbit, hOrbit]
  have hSourceClass : ∀ᶠ n in atTop, D.configurationClass X xs output (u n) = T.class D J := by
    obtain ⟨c, hct, r, -, -, -, -, -, -, -, -, -, -, hc⟩ := h
    have hcc : c.class D J = T.class D J :=
      (fullBuilding_class_mk D J c).symm.trans
        (congrArg (fun C : FullBuilding D J ↦ C.class D J) hct)
    filter_upwards [hc] with n hn
    exact hn.trans hcc
  refine ⟨t, hT', hFace', hClass, hProduct, ?_⟩
  filter_upwards [hSourceClass] with n hn
  exact (hRead n).symm.trans ((congrArg (nativeClassCoefficient w) hn).trans hProduct)

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativePositiveBoundaryWeight_of_fullConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.nativePositiveBoundaryWeight_of_fullConverges
