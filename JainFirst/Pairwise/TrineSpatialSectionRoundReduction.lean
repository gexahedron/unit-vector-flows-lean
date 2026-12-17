module

public import JainFirst.Pairwise.TrineSpatialSectionRoundPrincipal
public import JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame
import all JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame
import all JainFirst.Native.BlockF2TraceBound

/-!
# Smooth true complex readout that is constant on locally round height tails

The actual variable principal from the nonlinear section supplies the
compatible family. Canonical metric normalization then produces a smooth
symplectic complex readout on the whole closed cylindrical strip. On each
literal locally round end it is *constant*, not just asymptotic to one.
The subsequent inverse Hamiltonian end gauge is a distinct step.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator RealInnerProductSpace Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 150000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "K" => Floer.closedStrip
local notation "param" w => (stripParameter w.1, chordParameter w.2)
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "J₀" => triangleProductStructure

local instance trineRoundEuclideanRealInnerProduct : InnerProductSpace ℝ H :=
  InnerProductSpace.rclikeToReal ℂ H

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "J" => trineSpatialCompactPrincipal u.map T D
local notation "JH" => trineSpatialEuclideanPrincipal u.map T D
local notation "σ" => trineSpatialEuclideanForm u.map T D
local notation "e" => trineSpatialReferenceCoordinates u.map T D

/-- Smoothness in the cylindrical variables is a consequence of the actual
finite features, not an assumed analytic regularity of a compactified frame. -/
theorem contDiffOn_trineSpatialCompactPrincipal_cylindrical :
    ContDiffOn ℝ ∞ (fun w : Point ↦ (J (param w)).toLinearMap.toContinuousLinearMap) K := by
  let f := trineSpatialResidualFeatureMap u.map T
  have hf := contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth
  have hD := hf.fderivWithin (m := ∞) uniqueDiffOn_closedStrip (by simp)
  have hJets : ContDiffOn ℝ ∞ (trineSpatialResidualJetAt u.map T) K :=
    hf.prodMk ((hD.clm_apply contDiffOn_const).prodMk (hD.clm_apply contDiffOn_const))
  let p (z : Point) := (trineSpatialResidualJetAt u.map T z, (0 : Fibre))
  obtain ⟨O, r, _, hr, hRange, hDom⟩ := exists_trineSpatialResidualDomain u.map T
  have hp : ContDiffOn ℝ ∞ p K := hJets.prodMk contDiffOn_const
  have hpΩ : MapsTo p K (trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain u.map) := by
    intro w _
    change (f w, (0 : Fibre)) ∈ trineSpatialResidualDomain u.map
    exact hDom ⟨hRange (mem_range_self (param w)), mem_ball_self hr⟩
  refine ((contDiffOn_trineSpatialResidualPrincipal u.map D).comp hp hpΩ).congr ?_
  intro w hw
  apply ContinuousLinearMap.ext
  intro v
  exact (trineSpatialResidualPrincipal_at_center u T w hw v).symm

/-- The canonical actual-to-standard readout in the true original model. -/
def trineSpatialCanonicalRoundReadout (q : Square) : Fibre ≃L[ℝ] H :=
  (e).trans (stripCanonicalCompatibleCoordinates σ (JH q)
    (trineSpatialEuclideanPrincipal_compatible u.map T D q))

/-- The readout is genuinely smooth on the same closed cylindrical strip on
which the actual spatial first jet is defined. -/
theorem contDiffOn_trineSpatialCanonicalRoundReadout :
    ContDiffOn ℝ ∞ (fun w : Point ↦
      (trineSpatialCanonicalRoundReadout u T (param w)).toContinuousLinearMap) K := by
  have hJ : ContDiffOn ℝ ∞ (fun w : Point ↦ (JH (param w)).toLinearMap.toContinuousLinearMap) K := by
    have hc : ContDiffOn ℝ ∞ (fun w : Point ↦ (e).toContinuousLinearMap.comp
        ((J (param w)).toLinearMap.toContinuousLinearMap.comp (e).symm.toContinuousLinearMap)) K :=
      (contDiffOn_const (c := (e).toContinuousLinearMap)).clm_comp
      ((contDiffOn_trineSpatialCompactPrincipal_cylindrical u T).clm_comp
        (contDiffOn_const (c := (e).symm.toContinuousLinearMap)))
    refine hc.congr ?_
    intro w _
    apply ContinuousLinearMap.ext
    intro v
    change JH (param w) v = e (J (param w) ((e).symm v))
    rw [trineSpatialEuclideanPrincipal, AlmostComplexStructure.transport_apply]
    rfl
  have hF : ContDiffOn ℝ ∞ (fun w : Point ↦ (σ).unitaryFrame (JH (param w))) K :=
    hJ.unitaryFrame (fun w _ ↦ trineSpatialEuclideanPrincipal_compatible u.map T D (param w))
  have hI := hF.clm_inverse
    (fun w _ ↦ (trineSpatialEuclideanPrincipal_compatible u.map T D (param w)).isInvertible_unitaryFrame)
  refine (hI.clm_comp (contDiffOn_const (c := (e).toContinuousLinearMap))).congr ?_
  intro w _
  change (stripCanonicalCompatibleCoordinates σ (JH (param w))
    (trineSpatialEuclideanPrincipal_compatible u.map T D (param w))).toContinuousLinearMap.comp
      (e).toContinuousLinearMap =
      ((σ).unitaryFrame (JH (param w))).inverse.comp (e).toContinuousLinearMap
  rw [stripCanonicalCompatibleCoordinates_coe]

/-- The actual readout intertwines the actual principal and preserves the
native symplectic form at the fixed midpoint, as required for trace planes. -/
theorem trineSpatialCanonicalRoundReadout_complex_area (q : Square) :
    (∀ v, trineSpatialCanonicalRoundReadout u T q (J q v) =
      Complex.I • trineSpatialCanonicalRoundReadout u T q v) ∧
    (∀ v w, (inner ℂ (trineSpatialCanonicalRoundReadout u T q v)
      (trineSpatialCanonicalRoundReadout u T q w)).im = trineSpatialModelSymplecticForm u.map v w) := by
  let C := stripCanonicalCompatibleCoordinates σ (JH q)
    (trineSpatialEuclideanPrincipal_compatible u.map T D q)
  have h := trineSpatialEuclideanForm_apply u.map T D
  refine ⟨?_, ?_⟩
  · intro v
    change C (e (J q v)) = Complex.I • C (e v)
    have hJ : JH q (e v) = e (J q v) := by
      rw [trineSpatialEuclideanPrincipal, AlmostComplexStructure.transport_apply]
      change e (J q ((e).symm (e v))) = _
      rw [(e).symm_apply_apply]
    rw [← hJ]
    exact stripCanonicalCompatibleCoordinates_intertwines σ h _ _ _
  · intro v w
    change (inner ℂ (C (e v)) (C (e w))).im = _
    rw [stripCanonicalCompatibleCoordinates_area σ h, ← h, trineSpatialReferenceCoordinates_area]

/-- On a round tail this smooth normalization is exactly its end-face
value, because the true pulled principal there is the fixed round model. -/
theorem trineSpatialCanonicalRoundReadout_eventually_constant
    (out : Bool) {a : TrineProduct} (ha : ∀ t, (if out then output else input).val t = a)
    {U : Set TrineProduct} (hU : IsOpen U) (haU : a ∈ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v) :
    ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1,
      trineSpatialCanonicalRoundReadout u T (param ((s, t) : Point)) =
        trineSpatialCanonicalRoundReadout u T (side out, stripTransportMidpoint) := by
  let q₀ := (side out, stripTransportMidpoint)
  have hq₀ : u.map q₀ = a := by
    cases out
    · exact (u.atInput stripTransportMidpoint).trans (ha stripTransportMidpoint)
    · exact (u.atOutput stripTransportMidpoint).trans (ha stripTransportMidpoint)
  have hRef (v : Fibre) : J q₀ v = J₀ (u.map (stripTransportMidpoint, stripTransportMidpoint)) v :=
    trineSpatialCompactPrincipal_eq_round u.map T D q₀
      (hJ (q₀.2 : ℝ) q₀.2.property _ (hq₀.symm ▸ haU)) v
  filter_upwards [trineSpatialResidualPrincipal_eventually_eq_round u T out ha hU haU hJ]
    with s hs
  intro t ht
  let q := param ((s, t) : Point)
  have hEq : J q = J q₀ := by
    apply AlmostComplexStructure.ext
    intro v
    exact (trineSpatialResidualPrincipal_at_center u T (s, t) ht v).symm.trans
      ((hs t ht v).trans (hRef v).symm)
  have hE : JH q = JH q₀ := by rw [trineSpatialEuclideanPrincipal, trineSpatialEuclideanPrincipal, hEq]
  have hEq' : (⟨JH q, trineSpatialEuclideanPrincipal_compatible u.map T D q⟩ :
      {J' : AlmostComplexStructure H // (σ).Compatible J'}) =
      ⟨JH q₀, trineSpatialEuclideanPrincipal_compatible u.map T D q₀⟩ := Subtype.ext hE
  exact congrArg (fun j ↦ (e).trans (stripCanonicalCompatibleCoordinates σ j.1 j.2)) hEq'

end JainFirst.Pairwise.TrineAmbient
