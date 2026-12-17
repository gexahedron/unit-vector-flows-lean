module

public import JainFirst.Pairwise.TrineSpatialSectionHeightCancellation
public import JainFirst.Pairwise.TrineSpatialSectionEndDefect
public import JainFirst.Pairwise.TrineSpatialSectionCoefficientConvergence
public import JainFirst.Pairwise.TrineSpatialSection
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import all JainFirst.Native.StripAnalysis.StripConstantGaugeIndex
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.NativeInterface.Ends
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Application

/-!
# The actual native derivative has the normalized Fredholm index

The same chosen square gauge determines both the normalized trace planes
and the comparison with the derivative of the actual weighted nonlinear
section. The reverse defect is compact, not asserted to vanish.
-/

@[expose] public noncomputable section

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

/-- The actual weighted spatial-chart derivative, on the full native
boundary carrier, is Fredholm with the declared index. -/
def TrineSpatialSectionHasIndex (δ : ℝ) (index : ℤ) : Prop :=
  ∃ background : Point →ᵇ Jets,
  ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ P,
  ∃ U : Set Jets, ∃ hU : IsOpen U,
  ∃ hG : ContDiffOn ℝ ∞ G₀ (U ×ˢ ball (0 : Fibre) S.radius),
  ∃ hF : ContDiffOn ℝ ∞ F₀ (U ×ˢ ball (0 : Fibre) S.radius),
    (∀ z ∈ K, background z = b₀ z) ∧
    background ∈ boundedCompositionDomain U ∧
    S.compactTube = trineSpatialCompactTube u.map T ∧ S.map 0 = u.map ∧
    (∀ (b : StripW1p δ P 4) (t : ChordInterval),
      S.map b (chordStart,t) = u.map (chordStart,t) ∧
      S.map b (chordFinish,t) = u.map (chordFinish,t)) ∧
    let c : StripSectionChart (I := I₃) (M := TrineProduct) D input output 4 δ :=
      S.spatialSectionChart background U hU G₀ F₀ hG hF D input output
    let L := S.spatialLinearization background U hU G₀ F₀ hG hF
    c.SectionRealized D input output (trineArcBrane false) (trineArcBrane true) ∧
    HasFDerivAt c.sectionMap L 0 ∧ L.IsFredholm ∧ L.index = index

/-- The normalized boundary plane is the image of the original spatial
trace plane through exactly the same chosen square gauge. -/
def trineSpatialHeightImagePlanes (G : Square → Fibre ≃L[ℝ] H) (b : Bool) (s : ℝ) :
    Submodule ℝ H :=
  (P b s).map (G (trineSpatialEdge b s)).toLinearMap

private theorem trineSpatialHeight_coefficients_continuous_bounded
    (background : Point →ᵇ Jets) (hb : ∀ z ∈ K, background z = b₀ z)
    (hB : closure (range background) ⊆ Prod.fst ⁻¹' range (trineSpatialFeatures u.map T)) :
    ContinuousOn (C ∘ b₀) K ∧
    ∃ B, ∀ z ∈ K, ‖(C ∘ b₀) z‖ ≤ B := by
  obtain ⟨U, r, _, hr, hRange, hDom⟩ := exists_trineSpatialResidualDomain u.map T
  have hc : ContinuousOn C (closure (range background)) :=
    (contDiffOn_trineSpatialResidualLinearCoefficients u.map D).continuousOn.mono
      fun _ hz ↦ hDom ⟨hRange (hB hz), mem_ball_self hr⟩
  have hbb : MapsTo background K (closure (range background)) := fun z _ ↦
    subset_closure (mem_range_self z)
  refine ⟨(hc.comp (background.continuous.continuousOn) hbb).congr ?_, ?_⟩
  · intro z hz
    exact congrArg C (hb z hz).symm
  obtain ⟨B,hBound⟩ := background.isBounded_range.isCompact_closure.exists_bound_of_continuousOn hc
  refine ⟨B, fun z hz ↦ ?_⟩
  rw [Function.comp_apply, ← hb z hz]
  exact hBound (background z) (hbb hz)

private theorem trineSpatialHeightGauge_at_boundaries
    (G : Square → Fibre ≃L[ℝ] H) (b : Bool) (s : ℝ) :
    G (param ((s,if b then 1 else 0) : Point)) = G (trineSpatialEdge b s) := by
  have h0 : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one (by simp)
  have h1 : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one (by simp)
  cases b
  · change G (stripParameter s,chordParameter 0) = G (stripParameter s,chordStart)
    rw [h0]
  · change G (stripParameter s,chordParameter 1) = G (stripParameter s,chordFinish)
    rw [h1]

/-- Every actual direct round-height strip has a Fredholm realization whose
index is exactly that of its concrete normalized zero-potential operator.
This takes the very same chosen gauge used to read its normalized boundary
planes, not an independently chosen chart. -/
theorem trineSpatial_heightSection_has_normalizedIndex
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
    {δ : ℝ} (hδ : 0 < δ)
    (hFred : (stripConstantPrincipal I₁ δ (trineSpatialHeightImagePlanes u T G) 4).IsFredholm) :
    TrineSpatialSectionHasIndex u T δ
      (stripConstantPrincipal I₁ δ (trineSpatialHeightImagePlanes u T G) 4).index := by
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
  have hFred₀ : (stripJetOperator δ Q (4 : ℝ≥0∞) (constantPrincipalSymbol I₁)).IsFredholm := by
    rw [← stripConstantPrincipal_eq_jetOperator]
    exact hFred
  have hFred' : (stripJetOperator δ Q (4 : ℝ≥0) (constantPrincipalSymbol I₁)).IsFredholm := by
    simpa only [ENNReal.coe_ofNat] using hFred₀
  obtain ⟨hFn,hIn⟩ := fredholm_index_stripJetOperator_of_typedFibreGauge δ hδ.le Q P
    (p := 4) (by norm_num) fb fa hAB hBA (fun _ ↦ I₁) Jn 0 Sn
    (constantPrincipalSymbol I₁) Mn (constantPrincipalSymbol_ae I₁) hMn hBi hDef hM hγ hDefDecay hFred'
  obtain ⟨S,U,hU,hG₀,hF₀,hDomain,hTube,hMap,hEnd,hReal,hDer,hFormula⟩ :=
    exists_trineSpatial_spatialSectionChart_of_jetBackground u T δ hδ b hb hB
  let L := S.spatialLinearization b U hU G₀ F₀ hG₀ hF₀
  have hL : L = stripJetOperator δ P (4 : ℝ≥0∞) Mn := by
    ext1 x
    apply Lp.ext
    filter_upwards [hFormula x, stripJetOperator_ae δ P 4 Mn x, hMn, stripOpen_ae]
      with z hL hN hM hz
    change L x z = _ at hL
    rw [hL, hN, hM, hb z (hSub hz)]
    rfl
  refine ⟨b,S,U,hU,hG₀,hF₀,hb,hDomain,hTube,hMap,hEnd,hReal,hDer, ?_, ?_⟩
  · change L.IsFredholm
    rw [hL]
    simpa only [ENNReal.coe_ofNat] using hFn
  · have hh : (stripJetOperator δ P (4 : ℝ≥0∞) Mn).index =
        (stripJetOperator δ Q (4 : ℝ≥0∞) (constantPrincipalSymbol I₁)).index := by
      simpa only [ENNReal.coe_ofNat] using hIn
    change L.index = _
    rw [hL, hh, ← stripConstantPrincipal_eq_jetOperator]

end JainFirst.Pairwise.TrineAmbient
