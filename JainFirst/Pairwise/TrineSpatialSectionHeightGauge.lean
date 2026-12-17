module

public import JainFirst.Pairwise.TrineSpatialSectionHeightInverseFrame
public import JainFirst.Pairwise.TrineSpatialSectionEndNormalizedGauge
public import JainFirst.Pairwise.TrineSpatialSectionBackground
import all JainFirst.Pairwise.TrineSpatialSectionRoundPrincipal
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import JainFirst.Pairwise.TrineProductReindex
import all JainFirst.NativeInterface.Ends

/-!
# The actual smooth round-height gauge, with identical physical chord readouts

The positive compatible gauge is corrected by a smooth unitary interpolation.
The two prescribed ends are not auxiliary choices: they are the actual
inverse time maps in Euclidean coordinates chosen at the physical chord points.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex Native.StripAnalysis NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Rot" => (Fin 3 → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "J₀" => triangleProductStructure
local notation "mid" => stripTransportMidpoint
local notation "param" w => (stripParameter w.1, chordParameter w.2)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)

/-- The native centre readout in the fixed fibre coordinates. -/
def trineSpatialNativeCenterFrame (f : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f)) (q : Square) : Fibre ≃L[ℝ] Fibre :=
  (trineSpatialCenterFrame f T q).trans (tangentSpaceCastModel I₃ (f q))

/-- Constancy of the actual end rotations fixes the entire central frame, not
just its base point. The proof uses the true rotation differential. -/
theorem trineSpatialNativeCenterFrame_constantEnd
    (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (out : Bool) (m : Rot) (hm : ∀ t, T.matrixMap (side out,t) = m)
    (t : ChordInterval) :
    trineSpatialNativeCenterFrame f T (side out,t) =
      trineSpatialNativeCenterFrame f T (side out,mid) := by
  apply ContinuousLinearEquiv.ext
  funext v
  let q (t : ChordInterval) := (side out,t)
  change (trineSpatialCenterFrame f T (q t) v : Fibre) = trineSpatialCenterFrame f T (q mid) v
  apply trineSpatialFibreEquiv.injective
  have he (t : ChordInterval) : trineSpatialFibreEquiv (trineSpatialCenterFrame f T (q t) v) =
      T.tangentFromModel (q t) (trineSpatialFibreEquiv v) :=
    (toPi_derivative_eq_fibreEquiv (f (q t)) _).symm.trans (trineSpatialCenterFrame_toPi f T (q t) v)
  have hr : T.rotations (q t) = T.rotations (q mid) := by
    funext i
    apply Subtype.ext
    exact congrFun ((hm t).trans (hm mid).symm) i
  rw [he, he, T.tangentFromModel_apply, T.tangentFromModel_apply, hr]
  rfl

/-- The selected literal end gauge is the actual inverse time differential,
composed with the original central frame and a fixed physical readout. -/
def trineSpatialHeightGaugeEnd (D : StripData trineProductForm) (f : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (a : TrineProduct) (out : Bool) (t : ℝ) : Fibre ≃L[ℝ] H :=
  (trineSpatialNativeCenterFrame f T (side out,mid)).trans
    ((trineSpatialInverseFlowEquiv D a t).trans (trineSpatialRoundPointCoordinates a))

theorem trineSpatialHeightGaugeEnd_apply (D : StripData trineProductForm)
    (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))
    (a : TrineProduct) (out : Bool) (m : Rot) (hm : ∀ t, T.matrixMap (side out,t) = m)
    (hRest : ∀ t, chordVectorField D t a = 0)
    (t : ChordInterval) (v : Fibre) :
    trineSpatialHeightGaugeEnd D f T a out t v =
      trineSpatialRoundPointCoordinates a
        ((mfderiv I₃ I₃ (chordFlow D t 0) a) (trineSpatialCenterFrame f T (side out,t) v)) := by
  change trineSpatialRoundPointCoordinates a (trineSpatialInverseFlowEquiv D a t
    (trineSpatialNativeCenterFrame f T (side out,mid) v)) = _
  rw [← trineSpatialNativeCenterFrame_constantEnd f T out m hm t,
    trineSpatialInverseFlowEquiv_apply D a hRest]
  rfl

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "P" => trineSpatialIndexedMap u.map
local notation "Ω" => trineSpatialModelSymplecticForm u.map
local notation "JJ" => trineSpatialCompactPrincipal u.map T D

/-- The actual smooth gauge with both literal inverse-flow chord faces.
The face formula is independent of the chosen strip after returning from the
original model to each native tangent fibre. -/
theorem exists_trineSpatial_heightNormalizedGauge
    (ε : ℝ) (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate P i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (k : Bool → Bool × Bool)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = globalArcEndPoint (k out).1 (k out).2)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ v : TangentSpace I₃ p,
        D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v) :
    let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
    ∃ A : Square → Fibre ≃L[ℝ] H,
      Continuous (fun q ↦ (A q).toContinuousLinearMap) ∧
      ContDiffOn ℝ ∞ (fun w : Point ↦ (A (param w)).toContinuousLinearMap) Floer.closedStrip ∧
      (∀ q v, A q (JJ q v) = Complex.I • A q v) ∧
      (∀ q v w, (inner ℂ (A q v) (A q w)).im = Ω v w) ∧
      (∀ (out : Bool) t v, A (side out,t) v = trineSpatialRoundPointCoordinates (a out)
        ((mfderiv I₃ I₃ (chordFlow D t 0) (a out)) (trineSpatialCenterFrame u.map T (side out,t) v))) ∧
      (∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
        A (param ((s,t) : Point)) = trineSpatialHeightGaugeEnd D u.map T (a out) out t) := by
  intro a
  let q (out : Bool) := (side out,mid)
  let C (out : Bool) := trineSpatialNativeCenterFrame u.map T (q out)
  let E (out : Bool) := trineSpatialHeightGaugeEnd D u.map T (a out) out
  have hbase (out : Bool) : u.map (q out) = a out := by
    cases out
    · exact (u.atInput mid).trans (ha false mid)
    · exact (u.atOutput mid).trans (ha true mid)
  have hr (out : Bool) (t : ℝ) : chordVectorField D t (a out) = 0 :=
    trineSpatialHeightChords_rest D ε hH (k out).1 (k out).2 t
  have hE (out : Bool) : ContDiff ℝ ∞ (fun t ↦ (E out t).toContinuousLinearMap) := by
    change ContDiff ℝ ∞ (fun t ↦ (trineSpatialRoundPointCoordinates (a out)).toContinuousLinearMap.comp
      ((trineSpatialInverseFlowEquiv D (a out) t).toContinuousLinearMap.comp (C out).toContinuousLinearMap))
    exact contDiff_const.clm_comp ((contDiff_trineSpatialInverseFlowEquiv D (a out) (hr out)).clm_comp
      contDiff_const)
  have hEi (out : Bool) (t : ℝ) (v : Fibre) :
      E out t (J₀ (u.map (mid,mid)) v) = Complex.I • E out t v := by
    have hc : J₀ (a out) (C out v) = C out (J₀ (u.map (mid,mid)) v) := by
      have hh := trineSpatialCenterFrame_round u.map T (q out) v
      rw [hbase out] at hh
      exact hh
    change trineSpatialRoundPointCoordinates (a out) (trineSpatialInverseFlowEquiv D (a out) t
      (C out (J₀ (u.map (mid,mid)) v))) = _
    rw [← hc, trineSpatialInverseFlowEquiv_complex D ε hH (a out) (hr out),
      trineSpatialRoundPointCoordinates_complex]
    rfl
  have hEΩ (out : Bool) (t : ℝ) (v w : Fibre) :
      (inner ℂ (E out t v) (E out t w)).im = Ω v w := by
    change (inner ℂ (trineSpatialRoundPointCoordinates (a out) (trineSpatialInverseFlowEquiv D (a out) t (C out v)))
      (trineSpatialRoundPointCoordinates (a out) (trineSpatialInverseFlowEquiv D (a out) t (C out w)))).im = _
    rw [trineSpatialRoundPointCoordinates_area, trineSpatialInverseFlowEquiv_area D (a out) (hr out)]
    have hh := trineSpatialCenterFrame_symplectic u.map T (q out) v w
    rw [hbase out] at hh
    exact hh
  obtain ⟨A, hA, hAs, hAi, hAΩ, hAE, hAT⟩ :=
    exists_trineSpatial_endNormalizedRoundGauge u T a ha (fun out ↦ hRound (k out)) E hE hEi hEΩ
  refine ⟨A, hA, hAs, hAi, hAΩ, ?_, hAT⟩
  intro out t v
  let m := T.matrixMap (side out,mid)
  have hm : ∀ t', T.matrixMap (side out,t') = m := by
    have h := (exists_trineSpatialFeature_end_C1 u T hCert hγ hDecay out (ha out)).1
    cases out <;> exact h
  rw [hAE out t]
  exact trineSpatialHeightGaugeEnd_apply D u.map T (a out) out m hm (hr out) t v

end JainFirst.Pairwise.TrineAmbient
