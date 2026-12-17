module

public import JainFirst.Floer.RoundTrineDiscOffShellChart
public import JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient
import all JainFirst.Floer.RoundTrineDiscMarkedReturnQuotient
public import JainFirst.Floer.RoundTrineDiscAmbientMarkedQuotient
public import JainFirst.Floer.RoundTrineDiscPhysicalOrbit
public import JainFirst.Floer.RoundTrineDiscAmbientFredholm
public import JainFirst.Floer.RoundTrineDiscLiftedEvaluation
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundTrineDiscLiftedEvaluation
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.Floer.RoundTrineDiscAmbientSlice
import all JainFirst.Floer.RoundTrineDiscNativeMarkedCoverage
import all JainFirst.Native.CompactDiscTrineKernel
import all JainFirst.Native.CompactDiscTrineSlice
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoWeakChart
import all JainFirst.Native.CompactDiscTrineRegularity
import all JainFirst.Native.TrineDiscEvaluationHomeomorph
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Floer.DiscPotential

/-!
# Native standalone trine disc endpoint acceptance

Place any actual round Maslov-two marked orbit in its normalized
diagonal class. The same genuine physical tube, current native raw
norm, inverse differential frame, cyclic chart and marker realize all
analytic and actual-quotient clauses of the endpoint predicate.
This is the standalone trine factor, not its product or Hamiltonian lift.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 5400000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The actual smooth embedded trine, with its native regular-level model. -/
@[expose] def roundTrineEndpointBrane : BraneData triangleModel TrineProduct where
  modelSpace := Fin 3 → ℝ
  chartSpace := Fin 3 → ℝ
  model := Iₜ
  carrier := TrineLevel
  embedding := Subtype.val

private theorem roundTrineEndpointBrane_support : roundTrineEndpointBrane.support = triangle := by
  ext p
  change (∃ y : TrineLevel, y.val = p) ↔ p ∈ triangle
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

private theorem roundTrineEndpointBrane_tangent (p : TrineLevel) (v : TangentSpace triangleModel p.val) :
    v ∈ (mfderiv Iₜ triangleModel (Subtype.val : TrineLevel → TrineProduct) p).range ↔
      roundTrineEndpointBrane.TangentAt p.val v := by
  constructor
  · intro hv
    exact ⟨p, rfl, ⟨v, hv, rfl⟩⟩
  · rintro ⟨y, hy, w, hw, he⟩
    have H : y = p := Subtype.ext hy
    subst y
    change w = v at he
    rwa [← he]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private theorem roundTrineDiscEndpoint_sameFirstTrace (hq : 2 < q) (i : Fin 3) :
    roundTrineDiscAffineTraceFromWeakL hq i (roundTrineDiscAmbientWeakEquiv hq i).toContinuousLinearMap
      (roundTrineDiscAmbientSlice hq i).ker = roundTrineDiscAmbientSlicedEvaluation hq i := by
  apply ContinuousLinearMap.ext
  intro x
  let G := roundTrineDiscAmbientNativeEquiv (q := q) i
  let K' := (compactTrineSlice (triangleFactorRotation i) hq (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i)).ker
  let w := representativeL hq (roundTrineDiscAmbientWeakEquiv hq i x.val).val (circleInclusion 1)
  let a := compactTrineEvaluation (triangleFactorRotation i) hq (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i) (G x.val)
  have H := ContinuousLinearEquiv.ofSubmodule'_apply G K' x
  have H' : (roundTrineDiscAmbientSliceEquiv hq i x).val = G x.val := H
  change markedBoundaryReadout i w = compactTrineEvaluation (triangleFactorRotation i) hq
    (roundTrineNativePlanes i) (roundTrineNativePlanes_circle i) (roundTrineDiscAmbientSliceEquiv hq i x).val
  rw [H']
  change splitPlaneProjection (markedBoundaryShear i w) = a
  have h := compactTrineEvaluation_value (triangleFactorRotation i) hq (roundTrineNativePlanes i)
    (roundTrineNativePlanes_circle i) (G x.val)
  change a.val = triangleShear 1 ((triangleFactorRotation i).symm w) at h
  have hM : markedBoundaryShear i w = a.val := (markedBoundaryShear_apply i w).trans h.symm
  rw [hM, splitPlaneProjection_subtype]

private theorem roundDiscEndpointOperatorAssembly {X Y E : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → Y) (F : X →L[ℝ] Y) (S : Submodule ℝ X) (eval : S → E)
    (o₀ o₁ : X) (n : ℤ)
    (hf : HasFDerivAt f F 0) (heval : HasFDerivAt eval (fderiv ℝ eval 0) 0)
    (ho₀ : F o₀ = 0) (ho₁ : F o₁ = 0) (hF : F.IsFredholm) (hIdx : F.index = n + 2)
    (hSF : ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := S) (F := Y) (F.comp S.subtypeL))
    (hSIdx : ContinuousLinearMap.index (𝕜 := ℝ) (E := S) (F := Y) (F.comp S.subtypeL) = n)
    (hOnto : Surjective (F.comp S.subtypeL))
    (hTrace : ∀ a, ∃ x : S, (F.comp S.subtypeL) x = 0 ∧ fderiv ℝ eval 0 x = a) :
    let fixed := fderiv ℝ f 0
    let A := fixed.comp S.subtypeL
    let evaluation := fderiv ℝ eval 0
    HasFDerivAt f fixed 0 ∧ HasFDerivAt eval evaluation 0 ∧
      fixed o₀ = 0 ∧ fixed o₁ = 0 ∧ fixed.IsFredholm ∧ fixed.index = n + 2 ∧
      ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := S) (F := Y) A ∧
      ContinuousLinearMap.index (𝕜 := ℝ) (E := S) (F := Y) A = n ∧
      Surjective A ∧ ∀ a, ∃ x : S, A x = 0 ∧ evaluation x = a := by
  dsimp only
  rw [hf.fderiv]
  exact ⟨hf, heval, ho₀, ho₁, hF, hIdx, hSF, hSIdx, hOnto, hTrace⟩

set_option backward.isDefEq.respectTransparency true in
/-- Standalone exact native endpoint acceptance for every actual
Maslov-two round trine marked disc and every evaluation point. -/
theorem roundTrineDiscEndpointAcceptance (hq : 2 < q) (p : triangle) :
    DiscEndpointAcceptance (L := triangle) roundTrineEndpointBrane triangleProductStructure
      trineRelativeMaslov p (q : ℝ≥0∞) := by
  have hqA : JainFirst.NativeInterface.AdmissibleExponent (q : ℝ≥0∞) :=
    ⟨by exact_mod_cast hq, ENNReal.coe_lt_top⟩
  refine ⟨roundTrineEndpointBrane_support, hqA, ?_⟩
  rintro ⟨⟨B,hB⟩,v⟩
  obtain ⟨w, hw⟩ := Quotient.exists_rep v.val
  have hμ : trineRelativeMaslov w.map.val.relClass = 2 := by
    rw [w.class_eq]
    exact hB
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support w.map hμ
  have heq : B = trineDiagonalBasis i := w.class_eq.symm.trans hi
  subst B
  let _ : TopologicalSpace (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)) :=
    discModuliTopology (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)
  let g := trineEvaluationRotation i p
  let u := triangleRotatedReference i g
  have hp : roundTrineReferenceEvaluation i g = p := triangleClassMarkedSection_eval i p
  have hqrep : (Quotient.mk _ u : DiscModuli (L := triangle) triangleProductStructure 1
      (trineDiagonalBasis i)) = v.val := by
    apply (triangleClassEvaluation_bijective i).1
    exact hp.trans v.property.symm
  have humark : u.mark 0 = ⟨1, by simp [discBoundary]⟩ :=
    Subtype.ext (triangleRotatedReference_mark i g)
  let D : RoundTrineDiscOffShellChart hq i g :=
    Classical.choice (@exists_roundTrineDiscOffShellChart q ‹Fact (1 ≤ (q : ℝ≥0∞))› hq i g)
  have hU₀ := D.core_subset D.zero_core
  let f := roundTrineDiscAmbientResidual hq i D.e
  let A := roundTrineDiscAmbientSlicedResidualL hq i
  let slice := roundTrineDiscAmbientSlice hq i
  let o₀ := roundTrineDiscAmbientOrbit hq i 0
  let o₁ := roundTrineDiscAmbientOrbit hq i 1
  have hReg := @roundTrineAmbientResidualL_regular q ‹Fact (1 ≤ (q : ℝ≥0∞))› hq i
  have hSReg := @roundTrineDiscAmbientSliced_regular q ‹Fact (1 ≤ (q : ℝ≥0∞))› hq i
  have hFred := hReg.1
  have hIdx := hReg.2.1
  have hSFred := hSReg.1
  have hSonto := hSReg.2.1
  have hTr := hSReg.2.2.1
  have hSidx := hSReg.2.2.2
  let G := (roundTrineDiscAmbientWeakEquiv hq i).toContinuousLinearMap
  have hL : ∀ a : TrineSplitPlane, ∃ x : slice.ker,
      A x = 0 ∧ roundTrineDiscAffineTraceFromWeakL hq i G slice.ker x = a := by
    intro a
    obtain ⟨x, hx, ha⟩ := hTr a
    exact ⟨x, hx, (congrArg (fun E ↦ E x) (roundTrineDiscEndpoint_sameFirstTrace hq i)).trans ha⟩
  have hLift := exists_roundTrineDiscLiftedEvaluation_of_weakReadout
    (X := RoundTrineDiscAmbientGraph (q := q) i) (Y := Lp T q μ)
    hq i g D.e D.e_smooth D.e_derivative D.open_U hU₀ G D.region_mapsTo D.map D.map_readout slice.ker A hL
  obtain ⟨U', y, eval, hU', hU'₀, hUU, hY, _, hEval, hEvalD, hEvalOnto⟩ := hLift
  have hChart := @exists_roundTrineDiscMarkedReturnQuotientChart q ‹Fact (1 ≤ (q : ℝ≥0∞))›
    hq i g D.e D.e_zero_mem D.e_zero D.e_flat
  obtain ⟨hzero, Q, hQ₀, hQ, hQR⟩ := hChart
  have hNativeChart := exists_roundTrineDiscAmbientMarkedQuotient_of_weakChart
    (Y := Lp T q μ) hq i g D.e f D.residual_zero hzero
    U' hU' hU'₀ D.map (fun x hx ↦ D.residual_zero_iff x (hUU hx))
    (fun x hx ↦ D.map_readout x (hUU hx)) Q hQ₀ hQ (fun x hx ↦ (hQR x hx).2)
  obtain ⟨W, C, hWo, hW₀, hWV, hCS, hC₀, hClose⟩ := hNativeChart
  have hWU : W ⊆ D.U := hWV.trans hUU
  have hWCore : W ⊆ closure (W ∩ D.core) := fun x hx ↦ hWo.inter_closure ⟨hx, D.core_dense (hWU hx)⟩
  have hTube := roundTrineNativeTube_restrict i hWU D.map D.tube
  have hm₀ : D.map 0 = u.map.val.toFun :=
    D.map_zero.trans (funext fun z ↦ (triangleRotatedReference_apply i g z).symm)
  have hevalp : y.val = p.val := hY.trans
    ((congrArg (fun m : ℂ → TrineProduct ↦ m 1) hm₀).trans (roundTrineSection_map_mark i p))
  refine ⟨u, hqrep, humark, roundTrineAmbientPlanes i, W, W ∩ D.core, D.map, D.frame, f,
    slice, o₀, o₁, hWo, ⟨hW₀, D.zero_core⟩, inter_subset_left, hWCore, hm₀,
    D.residual_smooth.mono hWU, D.residual_zero, hTube, ?_, ?_, ?_, ?_, ?_, ?_,
    roundTrineDiscAmbientSlice_orbit_zero hq i, roundTrineDiscAmbientSlice_orbit_one hq i,
    ?_, ?_⟩
  · exact fun x hx ↦ ⟨D.core_smooth x hx.2, D.residual_physical x hx.2⟩
  · intro x hx z hz v'
    let z' : Circle := ⟨z, hz⟩
    obtain ⟨hp', hFr⟩ := D.frame_tangent x (hWU hx.1) z'
    exact (hFr v').trans (roundTrineEndpointBrane_tangent ⟨D.map x z, hp'⟩ v')
  · exact fun x hx ↦ D.frame_variation x (hWU hx.1)
  · obtain ⟨M, hM, hBound⟩ := D.frame_bounds
    exact ⟨M, hM, fun x hx ↦ hBound x (hWU hx)⟩
  · exact roundTrineDiscAmbientOrbit_raw_physical hq i g (D.map 0)
      (D.core_smooth 0 D.zero_core) (congrFun D.map_zero) (D.frame 0) D.frame_reference 0
  · exact roundTrineDiscAmbientOrbit_raw_physical hq i g (D.map 0)
      (D.core_smooth 0 D.zero_core) (congrFun D.map_zero) (D.frame 0) D.frame_reference 1
  · have hCmem : (⟨0, D.residual_zero⟩ : {x : slice.ker // f x.val = 0}) ∈ C.source := by
      rw [hCS]
      exact hW₀
    refine ⟨C, hCS, ?_, ?_⟩
    · have h := C.map_source hCmem
      rwa [hC₀] at h
    · intro x hx hf
      have hxC : (⟨x, hf⟩ : {x : slice.ker // f x.val = 0}) ∈ C.source := by
        rw [hCS]
        exact hx
      obtain ⟨w, hw, hEq, hClass⟩ := hClose ⟨x, hf⟩ hxC
      exact ⟨w, Subtype.ext hw, hEq, hClass⟩
  · refine ⟨y, eval, hevalp, (fun x hx ↦ hEval x (hWV hx)), ?_⟩
    have hDim : Module.finrank ℝ roundTrineEndpointBrane.modelSpace = 3 := by
      change Module.finrank ℝ (Fin 3 → ℝ) = 3
      simp
    have hIdx' : (roundTrineAmbientResidualL (q := q) i).index =
        (Module.finrank ℝ roundTrineEndpointBrane.modelSpace : ℤ) + 2 := by
      rw [hDim]
      exact hIdx
    have hSIdx' : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := Lp T q μ) A =
        (Module.finrank ℝ roundTrineEndpointBrane.modelSpace : ℤ) := by
      rw [hDim]
      exact hSidx
    exact roundDiscEndpointOperatorAssembly
      (X := RoundTrineDiscAmbientGraph (q := q) i) (Y := Lp T q μ) (E := Fin 3 → ℝ)
      f (roundTrineAmbientResidualL i) slice.ker eval o₀ o₁
      (Module.finrank ℝ roundTrineEndpointBrane.modelSpace) D.residual_derivative hEvalD
      (roundTrineAmbientResidualL_orbit_zero hq i 0) (roundTrineAmbientResidualL_orbit_zero hq i 1)
      hFred hIdx' hSFred hSIdx' hSonto hEvalOnto

end JainFirst.NativeInterface.V2
