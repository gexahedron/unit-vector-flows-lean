module

public import JainFirst.Pairwise.TrineSpatialSectionRoundReduction
public import JainFirst.Pairwise.TrineSpatialSectionUnitaryCompactGauge
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The same normalized frame on the cylinder and on the labelled square

The smooth positive canonical readout first reduces the actual compatible
principal to the standard complex structure. A smooth unitary extension
then installs the prescribed physical inverse-flow readouts on both entire
end faces and both literal cylindrical tail plateaux.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "U" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "K" => Floer.closedStrip
local notation "param" w => (stripParameter w.1, chordParameter w.2)
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "J₀" => triangleProductStructure

local instance trineGaugeEuclideanRealInnerProduct : InnerProductSpace ℝ H :=
  InnerProductSpace.rclikeToReal ℂ H

private theorem contDiff_trineSpatialUnitary_of_action
    (W : ℝ → U) (E : ℝ → H ≃L[ℝ] H)
    (hE : ContDiff ℝ ∞ (fun t ↦ (E t).toContinuousLinearMap))
    (hW : ∀ t v, UnitaryGroup.toLinearIsometryEquiv (W t) v = E t v) :
    ContDiff ℝ ∞ (fun t ↦ (W t : Mat)) := by
  apply contDiff_pi.2
  intro i
  apply contDiff_pi.2
  intro j
  have he : ContDiff ℝ ∞ (fun t ↦ E t (EuclideanSpace.single j 1)) :=
    hE.clm_apply contDiff_const
  have h : (fun t ↦ (W t : Mat) i j) = fun t ↦ (E t (EuclideanSpace.single j 1)) i := by
    funext t
    have hval := congrFun (congrArg (fun z : H ↦ z.ofLp) (hW t (EuclideanSpace.single j 1))) i
    simpa only [UnitaryGroup.toLinearIsometryEquiv_single, ofLp_toLp, Matrix.col_apply] using hval
  rw [h]
  exact ((EuclideanSpace.proj i).restrictScalars ℝ).contDiff.comp he

private theorem contDiffOn_trineSpatialUnitary_realAction (W : Point → U)
    (hW : ContDiffOn ℝ ∞ (fun w ↦ (W w : Mat)) K) :
    ContDiffOn ℝ ∞ (fun w ↦ (stripUnitaryRealEquiv (W w)).toContinuousLinearMap) K := by
  apply contDiffOn_clm_apply.2
  intro v
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 ↦ ℂ)
  have he : ContDiffOn ℝ ∞ (fun w : Point ↦ fun i ↦ ∑ j, (W w : Mat) i j * v j) K := by
    apply contDiffOn_pi.2
    intro i
    apply ContDiffOn.sum
    intro j _
    exact ((contDiffOn_pi.1 ((contDiffOn_pi.1 hW) i)) j).mul contDiffOn_const
  let eᵣ : (Fin 3 → ℂ) →L[ℝ] H := e.symm.toContinuousLinearMap.restrictScalars ℝ
  have h := eᵣ.contDiff.comp_contDiffOn he
  refine h.congr ?_
  intro w _
  change UnitaryGroup.toLinearIsometryEquiv (W w) v =
    e.symm (fun i ↦ ∑ j, (W w : Mat) i j * v j)
  rw [UnitaryGroup.toLinearIsometryEquiv_apply]
  rfl

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "J" => trineSpatialCompactPrincipal u.map T D
local notation "B" => trineSpatialCanonicalRoundReadout u T
local notation "Ω" => trineSpatialModelSymplecticForm u.map
local notation "mid" => (stripTransportMidpoint, stripTransportMidpoint)

/-- Install smooth physical end gauges while preserving the true principal
and actual symplectic tangent readout everywhere. The output is simultaneously
a smooth cylindrical frame and one continuous compactified frame. -/
theorem exists_trineSpatial_endNormalizedRoundGauge
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (hRound : ∀ out, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧ a out ∈ U₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ v : TangentSpace I₃ p,
        D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
    (E : Bool → ℝ → Fibre ≃L[ℝ] H)
    (hE : ∀ out, ContDiff ℝ ∞ (fun t ↦ (E out t).toContinuousLinearMap))
    (hEI : ∀ out t v, E out t (J₀ (u.map mid) v) = Complex.I • E out t v)
    (hEΩ : ∀ out t v w, (inner ℂ (E out t v) (E out t w)).im = Ω v w) :
    ∃ A : Square → Fibre ≃L[ℝ] H,
      Continuous (fun q ↦ (A q).toContinuousLinearMap) ∧
      ContDiffOn ℝ ∞ (fun w : Point ↦ (A (param w)).toContinuousLinearMap) K ∧
      (∀ q v, A q (J q v) = Complex.I • A q v) ∧
      (∀ q v w, (inner ℂ (A q v) (A q w)).im = Ω v w) ∧
      (∀ (out : Bool) t, A (side out, t) = E out (t : ℝ)) ∧
      (∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Icc (0 : ℝ) 1, A (param ((s,t) : Point)) = E out t) := by
  let q₀ (out : Bool) := (side out, stripTransportMidpoint)
  let B₀ (out : Bool) := B (q₀ out)
  let e := trineSpatialReferenceCoordinates u.map T D
  let f := trineSpatialEuclideanForm u.map T D
  let JH := trineSpatialEuclideanPrincipal u.map T D
  have hB : Continuous (fun q ↦ (B q).toContinuousLinearMap) :=
    (continuous_stripCanonicalCompatibleCoordinates f JH
      (continuous_trineSpatialEuclideanPrincipal u.map T D)
      (trineSpatialEuclideanPrincipal_compatible u.map T D)).clm_comp
        (continuous_const (y := e.toContinuousLinearMap))
  have hEnd (out : Bool) (t : ChordInterval) : u.map (side out,t) = a out := by
    cases out
    · exact (u.atInput t).trans (ha false t)
    · exact (u.atOutput t).trans (ha true t)
  have hJEnd (out : Bool) (t : ChordInterval) (v : Fibre) : J (side out,t) v = J₀ (u.map mid) v := by
    obtain ⟨U₀, _, hu, hJ⟩ := hRound out
    exact trineSpatialCompactPrincipal_eq_round u.map T D (side out,t)
      (hJ t t.property _ ((hEnd out t).symm ▸ hu)) v
  have hBI (out : Bool) (v : Fibre) : B₀ out (J₀ (u.map mid) v) = Complex.I • B₀ out v := by
    rw [← hJEnd out stripTransportMidpoint v]
    exact (trineSpatialCanonicalRoundReadout_complex_area u T (q₀ out)).1 v
  have hBEnd (out : Bool) (t : ChordInterval) : B (side out,t) = B₀ out := by
    have hJ : J (side out,t) = J (q₀ out) :=
      AlmostComplexStructure.ext fun v ↦ (hJEnd out t v).trans (hJEnd out stripTransportMidpoint v).symm
    have hJH : JH (side out,t) = JH (q₀ out) := by simp only [JH, trineSpatialEuclideanPrincipal, hJ]
    have hJH' : (⟨JH (side out,t), trineSpatialEuclideanPrincipal_compatible u.map T D (side out,t)⟩ :
        {J' : AlmostComplexStructure H // f.Compatible J'}) =
        ⟨JH (q₀ out), trineSpatialEuclideanPrincipal_compatible u.map T D (q₀ out)⟩ :=
      Subtype.ext hJH
    exact congrArg (fun j ↦ e.trans (stripCanonicalCompatibleCoordinates f j.1 j.2)) hJH'
  let Q (out : Bool) (t : ℝ) : H ≃L[ℝ] H := (B₀ out).symm.trans (E out t)
  have hQI (out : Bool) (t : ℝ) (v : H) : Q out t (Complex.I • v) = Complex.I • Q out t v := by
    have hI : (B₀ out).symm (Complex.I • v) = J₀ (u.map mid) ((B₀ out).symm v) := by
      apply (B₀ out).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, hBI, ContinuousLinearEquiv.apply_symm_apply]
    change E out t ((B₀ out).symm (Complex.I • v)) = Complex.I • E out t ((B₀ out).symm v)
    rw [hI, hEI]
  have hQΩ (out : Bool) (t : ℝ) (v w : H) : (inner ℂ (Q out t v) (Q out t w)).im = (inner ℂ v w).im := by
    change (inner ℂ (E out t ((B₀ out).symm v)) (E out t ((B₀ out).symm w))).im = _
    rw [hEΩ, ← (trineSpatialCanonicalRoundReadout_complex_area u T (q₀ out)).2,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  choose W hW using fun out t ↦ exists_stripUnitary_of_complex_symplectic_equiv
    (Q out t) (hQI out t) (hQΩ out t)
  have hQS (out : Bool) : ContDiff ℝ ∞ (fun t ↦ (Q out t).toContinuousLinearMap) := by
    change ContDiff ℝ ∞ (fun t ↦ (E out t).toContinuousLinearMap.comp (B₀ out).symm.toContinuousLinearMap)
    exact (hE out).clm_comp contDiff_const
  have hWS (out : Bool) : ContDiff ℝ ∞ (fun t ↦ (W out t : Mat)) :=
    contDiff_trineSpatialUnitary_of_action (W out) (Q out) (hQS out) (hW out)
  obtain ⟨G, hG, hG₀, hG₁, ht₀, ht₁⟩ :=
    exists_trineSpatial_smoothCompactUnitaryPathPlateau (W true) (W false) (hWS true) (hWS false)
  let A (q : Square) := (B q).trans (stripUnitaryRealEquiv (G q))
  have hEqG (q : Square) (out : Bool) (t : ℝ) (hg : G q = W out t) (hb : B q = B₀ out) : A q = E out t := by
    apply ContinuousLinearEquiv.ext
    funext v
    change UnitaryGroup.toLinearIsometryEquiv (G q) (B q v) = _
    rw [hg, hW out t, hb]
    change E out t ((B₀ out).symm (B₀ out v)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨A, (continuous_stripUnitaryRealEquiv G).clm_comp hB,
    (contDiffOn_trineSpatialUnitary_realAction (fun w ↦ G (param w)) hG).clm_comp
      (contDiffOn_trineSpatialCanonicalRoundReadout u T), ?_, ?_, ?_, ?_⟩
  · intro q v
    change UnitaryGroup.toLinearIsometryEquiv (G q) (B q (J q v)) =
      Complex.I • UnitaryGroup.toLinearIsometryEquiv (G q) (B q v)
    rw [(trineSpatialCanonicalRoundReadout_complex_area u T q).1, map_smul]
  · intro q v w
    change (inner ℂ (UnitaryGroup.toLinearIsometryEquiv (G q) (B q v))
      (UnitaryGroup.toLinearIsometryEquiv (G q) (B q w))).im = _
    rw [(UnitaryGroup.toLinearIsometryEquiv (G q)).inner_map_map]
    exact (trineSpatialCanonicalRoundReadout_complex_area u T q).2 v w
  · intro out t
    exact hEqG (side out,t) out t (by cases out; exact hG₁ t; exact hG₀ t) (hBEnd out t)
  · intro out
    obtain ⟨U₀, hU, hA, hRoundJ⟩ := hRound out
    have hGt : ∀ᶠ s in tail out, ∀ t : ChordInterval, G (stripParameter s,t) = W out t := by
      cases out
      · exact (eventually_ge_atTop (1 : ℝ)).mono fun s hs ↦ ht₁ s hs
      · exact (eventually_le_atBot (-1 : ℝ)).mono fun s hs ↦ ht₀ s hs
    filter_upwards [hGt, trineSpatialCanonicalRoundReadout_eventually_constant
      u T out (ha out) hU hA hRoundJ] with s hGs hBs
    intro t ht
    have ht' : (chordParameter t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    exact hEqG (stripParameter s,chordParameter t) out t
      (by simpa only [ht'] using hGs (chordParameter t)) (hBs t ht)

end JainFirst.Pairwise.TrineAmbient
