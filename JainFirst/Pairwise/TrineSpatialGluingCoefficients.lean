module

public import JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
public import JainFirst.Pairwise.TrineSpatialDerivativeUniqueness
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Native.StripAnalysis.StripConstantGaugeIndex
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.Ends
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Application

/-!
# Unweighted native coefficient operator for trine height gluing

The physical Hamiltonian potential does not vanish at an end. The same
height gauge that reads the normalized trace planes cancels its actual
limit, leaving the exponentially decaying compact defect. This argument
applies at weight zero without asserting a nonlinear chart realization
there. The distinction matters because realization is currently available
only at positive weights.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator NNReal Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripOpen_ae stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "I₁" => stripEuclideanPrincipal 3
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "param" w => (stripParameter w.1, chordParameter w.2)
local notation "K" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "Jets" => TrineSpatialJetFeatures
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "P" => trineSpatialPlanes u.map T (trineSpatialStripEdges u)
local notation "J" => trineSpatialCompactPrincipal u.map T D
local notation "C" => trineSpatialResidualLinearCoefficients u.map D
local notation "b₀" => trineSpatialResidualJetAt u.map T
local notation "b∞" => trineSpatialResidualLimitJet u.map T
local notation "G₀" => trineSpatialResidualPrincipal u.map D
local notation "F₀" => trineSpatialResidualZeroth u.map D

/-- The actual physical first-jet symbol is Fredholm on the unweighted
native domain. Only the normalized zero-potential operator is supplied;
the Hamiltonian potential cancellation and compact gauge defect are proved
for this literal strip and transport. -/
theorem exists_trineSpatial_heightCoefficient_fredholm
    (ε : ℝ) (hHeight : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i)
      (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (k : Bool → Bool × Bool)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = globalArcEndPoint (k out).1 (k out).2)
    (hRound : ∀ (out : Bool) (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1)
      (v : TangentSpace I₃ (globalArcEndPoint (k out).1 (k out).2)),
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint (k out).1 (k out).2) v =
        triangleProductStructure (globalArcEndPoint (k out).1 (k out).2) v)
    (G : Square → Fibre ≃L[ℝ] H)
    (hG : ContDiffOn ℝ ∞ (fun w : Point ↦ (G (param w)).toContinuousLinearMap) K)
    (hGi : ∀ q v, G q (J q v) = Complex.I • G q v)
    (hGend : ∀ (out : Bool), ∀ᶠ s in tail out, ∀ t ∈ Width,
      G (param ((s,t) : Point)) = trineSpatialHeightGaugeEnd D u.map T
        (globalArcEndPoint (k out).1 (k out).2) out t)
    (hFred : (stripConstantPrincipal I₁ 0 (trineSpatialHeightImagePlanes u T G) 4).IsFredholm) :
    ∃ M : Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ,
      (∀ᵐ z ∂μ, ∀ q : Fibre × Fibre × Fibre,
        M z q = q.2.1 + (C (b₀ z)).1 q.2.2 + (C (b₀ z)).2 q.1) ∧
      (stripJetOperator 0 P 4 M).IsFredholm ∧
      (stripJetOperator 0 P 4 M).index =
        (stripConstantPrincipal I₁ 0 (trineSpatialHeightImagePlanes u T G) 4).index := by
  let a (out : Bool) := globalArcEndPoint (k out).1 (k out).2
  obtain ⟨b,hb,hB⟩ := exists_trineSpatialJetBackground u T hCert hγ hDecay a ha
  obtain ⟨hCont,B,hBound⟩ := trineSpatialHeight_coefficients_continuous_bounded u T b hb hB
  let Jn (z : Point) := (C (b₀ z)).1
  let Sn (z : Point) := (C (b₀ z)).2
  let Slimit (out : Bool) (t : ℝ) := (C (b∞ out t)).2
  have hJ : ContinuousOn Jn K := hCont.fst
  have hS : ContinuousOn Sn K := hCont.snd
  have hSub : Floer.openStrip ⊆ K := fun _ h ↦ Ioo_subset_Icc_self h
  obtain ⟨Mn,hMn⟩ := exists_stripCRJetCoefficient_lp Jn Sn (hJ.mono hSub) (hS.mono hSub)
    (fun z hz ↦ (norm_fst_le (C (b₀ z))).trans (hBound z (hSub hz)))
    (fun z hz ↦ (norm_snd_le (C (b₀ z))).trans (hBound z (hSub hz)))
  let A (z : Point) := G (param z)
  let E (out : Bool) := trineSpatialHeightGaugeEnd D u.map T (a out) out
  let Q := trineSpatialHeightImagePlanes u T G
  let ca (z : Point) := (A z).toContinuousLinearMap
  let cb (z : Point) := (A z).symm.toContinuousLinearMap
  have hE (out : Bool) : ContDiff ℝ ∞ (fun t ↦ (E out t).toContinuousLinearMap) :=
    contDiff_trineSpatialHeightGaugeEnd u T (a out) out (trineSpatialHeightChords_rest D ε hHeight (k out).1 (k out).2)
  have hEb (out : Bool) : ContDiff ℝ ∞ (fun t ↦ (E out t).symm.toContinuousLinearMap) :=
    contDiff_trineSpatial_inverseEnd (hE out)
  have hAb : ContDiffOn ℝ ∞ cb K := contDiffOn_trineSpatial_inverseGauge hG
  have hAe (out : Bool) : ∀ᶠ s in tail out, ∀ t ∈ Width, ca (s,t) = (E out t).toContinuousLinearMap :=
    (hGend out).mono fun _ hs t ht ↦ congrArg ContinuousLinearEquiv.toContinuousLinearMap (hs t ht)
  have hBe (out : Bool) : ∀ᶠ s in tail out, ∀ t ∈ Width, cb (s,t) = (E out t).symm.toContinuousLinearMap :=
    (hGend out).mono fun _ hs t ht ↦ congrArg (fun e : Fibre ≃L[ℝ] H ↦ e.symm.toContinuousLinearMap) (hs t ht)
  obtain ⟨hAv,hAj⟩ := trineSpatial_plateau_memLp ca (hG.of_le (by simp))
    (fun o t ↦ (E o t).toContinuousLinearMap) (fun o ↦ (hE o).of_le (by simp)) hAe
  obtain ⟨hBv,hBj⟩ := trineSpatial_plateau_memLp cb (hAb.of_le (by simp))
    (fun o t ↦ (E o t).symm.toContinuousLinearMap) (fun o ↦ (hEb o).of_le (by simp)) hBe
  have hPlan (b : Bool) (s : ℝ) :
      Q b s = (P b s).map (A (s,if b then 1 else 0)).toLinearMap := by
    unfold Q trineSpatialHeightImagePlanes A
    rw [trineSpatialHeightGauge_at_boundaries G b s]
  have hMapA (b : Bool) (s : ℝ) : MapsTo (A (s,if b then 1 else 0)) (P b s) (Q b s) := by
    rw [hPlan b s]
    intro x hx
    exact Submodule.mem_map.2 ⟨x,hx,rfl⟩
  have hMapB (b : Bool) (s : ℝ) : MapsTo (A (s,if b then 1 else 0)).symm (Q b s) (P b s) := by
    rw [hPlan b s]
    intro y hy
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.1 hy
    change A (s,if b then 1 else 0) x = y at he
    rw [← he, ContinuousLinearEquiv.symm_apply_apply]
    exact hx
  let fa : StripTypedFibreMap P Q := ⟨ca,hG,hAj,hAv,fun s ↦ ⟨hMapA false s,hMapA true s⟩⟩
  let fb : StripTypedFibreMap Q P := ⟨cb,hAb,hBj,hBv,fun s ↦ ⟨hMapB false s,hMapB true s⟩⟩
  have hAB : ∀ᵐ z ∂μ, ∀ v, fa.toFun z (fb.toFun z v) = v :=
    Eventually.of_forall fun z ↦ (A z).apply_symm_apply
  have hBA : ∀ᵐ z ∂μ, ∀ v, fb.toFun z (fa.toFun z v) = v :=
    Eventually.of_forall fun z ↦ (A z).symm_apply_apply
  have hAi (z : Point) (hz : z ∈ K) (v : Fibre) : A z (Jn z v) = I₁ (A z v) := by
    change A z (trineSpatialResidualPrincipal u.map D (b₀ z,0) v) = _
    rw [trineSpatialResidualPrincipal_at_center u T z hz]
    change A z (J (param z) v) = (AlmostComplexStructure.ofComplexModule H) (A z v)
    rw [AlmostComplexStructure.ofComplexModule_apply]
    exact hGi (param z) v
  have hBi : ∀ᵐ z ∂μ, ∀ v, Jn z (fb.toFun z v) = fb.toFun z (I₁ v) := by
    filter_upwards [stripOpen_ae] with z hz
    intro v
    apply (A z).injective
    have hh := hAi z (hSub hz) ((A z).symm v)
    change A z (Jn z ((A z).symm v)) = A z ((A z).symm (I₁ v))
    rw [(A z).apply_symm_apply]
    rwa [(A z).apply_symm_apply] at hh
  have hCancel (out : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (E out t).toContinuousLinearMap.comp (Slimit out t) =
        (stripEuclideanPrincipal 3).comp (fderiv ℝ (fun r ↦ (E out r).toContinuousLinearMap) t 1) :=
    trineSpatialHeightGaugeEnd_cancels_potential u T ε hHeight hCert hγ hDecay out (k out)
      (ha out) (hRound out) t ht
  have hExp (out : Bool) : ∃ N ≥ (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖Sn (s,t) - Slimit out t‖ ≤ N * Real.exp (-γ * |s|) := by
    obtain ⟨N,hN,h⟩ := exists_trineSpatialResidualLinearCoefficients_exp_limit u T hCert hγ hDecay a ha out
    refine ⟨N,hN.le, ?_⟩
    filter_upwards [h] with s hs
    intro t ht
    exact (norm_snd_le (C (b₀ (s,t)) - C (b∞ out t))).trans (hs t ht)
  obtain ⟨M,hM,hDef,hDefDecay⟩ :=
    exists_trineSpatial_reverseGaugeDefectBound Jn Sn I₁ A E hG hE hGend hJ hS hAi Slimit hCancel hγ hExp
  have hFred₀ : (stripJetOperator 0 Q (4 : ℝ≥0∞) (constantPrincipalSymbol I₁)).IsFredholm := by
    rw [← stripConstantPrincipal_eq_jetOperator]
    exact hFred
  have hFred' : (stripJetOperator 0 Q (4 : ℝ≥0) (constantPrincipalSymbol I₁)).IsFredholm := by
    simpa only [ENNReal.coe_ofNat] using hFred₀
  obtain ⟨hFn,hIn⟩ := fredholm_index_stripJetOperator_of_typedFibreGauge 0 le_rfl Q P
    (p := 4) (by norm_num) fb fa hAB hBA (fun _ ↦ I₁) Jn 0 Sn
    (constantPrincipalSymbol I₁) Mn (constantPrincipalSymbol_ae I₁) hMn hBi hDef hM hγ hDefDecay hFred'
  refine ⟨Mn, hMn, ?_, ?_⟩
  · simpa only [ENNReal.coe_ofNat] using hFn
  · have hh : (stripJetOperator 0 P (4 : ℝ≥0∞) Mn).index =
        (stripJetOperator 0 Q (4 : ℝ≥0∞) (constantPrincipalSymbol I₁)).index := by
      simpa only [ENNReal.coe_ofNat] using hIn
    rw [hh, ← stripConstantPrincipal_eq_jetOperator]

/-- Regularity of the actual positive-weight nonlinear chart gives
surjectivity of its literal first-jet coefficient operator, irrespective
of the bounded representative used to construct that operator. -/
theorem trineSpatial_heightCoefficient_surjective
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate (trineSpatialIndexedMap u.map) i)
      (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    {δ : ℝ} (hδ : 0 < δ) (hReg : TrineSpatialRegularity u T δ)
    (M : Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ)
    (hM : ∀ᵐ z ∂μ, ∀ q : Fibre × Fibre × Fibre,
      M z q = q.2.1 + (C (b₀ z)).1 q.2.2 + (C (b₀ z)).2 q.1) :
    Surjective (stripJetOperator δ P 4 M) := by
  obtain ⟨b,hb,hB⟩ := exists_trineSpatialJetBackground u T hCert hγ hDecay a ha
  obtain ⟨S,U,hU,hG,hF,hDomain,_,_,_,_,_,hFormula⟩ :=
    exists_trineSpatial_spatialSectionChart_of_jetBackground u T δ hδ b hb hB
  have hL : S.spatialLinearization b U hU G₀ F₀ hG hF = stripJetOperator δ P 4 M := by
    ext1 x
    apply Lp.ext
    filter_upwards [hFormula x, stripJetOperator_ae δ P 4 M x, hM, stripOpen_ae]
      with z hL hN hM hz
    rw [hL, hN, hM, hb z (Ioo_subset_Icc_self hz)]
    rfl
  rw [← hL]
  exact hReg b S U hU hG hF hb hDomain

end JainFirst.Pairwise.TrineAmbient
