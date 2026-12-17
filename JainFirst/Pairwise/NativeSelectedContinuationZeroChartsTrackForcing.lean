module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsWeakTrack
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-! Regularity of the fully inhomogeneous graph forcing in any original
adapted chart. The target Hamiltonian is never frozen in time or length. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Point" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ, ℂ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}

local notation "IG" => (ModelWithCorners.prod Ic I)
local notation "IV" => 𝓘(ℝ, V)

omit [FiniteDimensional ℝ V] in
/-- The actual term (Dψ(0, k JX)), read at the inverse chart value,
is smooth in the original source variables and in the chart target. -/
theorem continuationTrackForcing_contDiffOn
    (D : ContinuationData form) (hω : form.IsNondegenerate) (side : Bool)
    (ψ : PartialDiffeomorph IG IV (ℂ × M) V ∞) :
    ContDiffOn ℝ ∞ (fun q : ℂ × V ↦ continuationTrackForcing D side ψ q.1 q.2)
      (univ ×ˢ ψ.target) := by
  let U : Set (ℂ × V) := univ ×ˢ ψ.target
  let S := 𝓘(ℝ, Point)
  let X (q : Point × M) : TangentBundle I M :=
    ⟨q.2, form.hamiltonianVectorField (fun x ↦ D.hamiltonian (q.1,x)) q.2⟩
  have hK : ContMDiff (S.prod I) 𝓘(ℝ) ((∞ : ℕ∞ω) + 1)
      (Function.uncurry (fun t x ↦ D.hamiltonian (t,x))) := D.hamiltonian.contMDiff
  have hX : ContMDiff (S.prod I) I.tangent ∞ X :=
    hω.contMDiff_hamiltonianVectorField_uncurry (J := S) (n := ∞) (by simp) hK
  let Z (q : Point × M) : TangentBundle I M :=
    ⟨q.2, stripBoundarySign side • D.complexStructure.tangentEndomorphism q (X q).2⟩
  have hY := D.complexStructure.contMDiff_tangentEndomorphism.clm_bundle_apply hX
  have hZ : ContMDiff (S.prod I) I.tangent ∞ Z := by
    exact ContMDiff.smul_totalSpace (a := fun _ : Point × M ↦ stripBoundarySign side) contMDiff_const hY
  let a (q : ℂ × V) : Point × M := (stripBoundaryPoint side q.1, (ψ.symm q.2).2)
  have hSndE : ContDiff ℝ ∞ (Prod.snd : ℂ × V → V) := contDiff_snd
  have hSnd : ContMDiffOn 𝓘(ℝ, ℂ × V) IV ∞ (Prod.snd : ℂ × V → V) U :=
    hSndE.contMDiff.contMDiffOn
  have hψinv : ContMDiffOn 𝓘(ℝ, ℂ × V) IG ∞ (fun q : ℂ × V ↦ ψ.symm q.2) U :=
    ψ.symm.contMDiffOn.comp hSnd (fun _ hq ↦ hq.2)
  have hParamE : ContDiff ℝ ∞ (fun q : ℂ × V ↦ stripBoundaryPoint side q.1) :=
    (contDiff_stripBoundaryPoint side).comp contDiff_fst
  have hParam : ContMDiffOn 𝓘(ℝ, ℂ × V) S ∞ (fun q : ℂ × V ↦ stripBoundaryPoint side q.1) U :=
    hParamE.contMDiff.contMDiffOn
  have ha : ContMDiffOn 𝓘(ℝ, ℂ × V) (S.prod I) ∞ a U :=
    hParam.prodMk (contMDiff_snd.comp_contMDiffOn hψinv)
  let q₁ (q : ℂ × V) : TangentBundle Ic ℂ := ⟨(ψ.symm q.2).1, 0⟩
  let q₂ (q : ℂ × V) : TangentBundle I M := Z (a q)
  have hzero : ContMDiff Ic (ModelWithCorners.tangent Ic) ∞
      (fun z : ℂ ↦ (⟨z,0⟩ : TangentBundle Ic ℂ)) :=
    contMDiff_tangentBundle_mk_zero (contMDiff_id : ContMDiff Ic Ic ∞ (id : ℂ → ℂ))
  have hq₁ : ContMDiffOn 𝓘(ℝ, ℂ × V) (ModelWithCorners.tangent Ic) ∞ q₁ U :=
    hzero.comp_contMDiffOn (contMDiff_fst.comp_contMDiffOn hψinv)
  have hq₂ : ContMDiffOn 𝓘(ℝ, ℂ × V) I.tangent ∞ q₂ U := hZ.comp_contMDiffOn ha
  let lift (q : ℂ × V) : TangentBundle IG (ℂ × M) :=
    (equivTangentBundleProd Ic ℂ I M).symm (q₁ q,q₂ q)
  have hprod : ContMDiff (ModelWithCorners.prod (ModelWithCorners.tangent Ic) I.tangent)
      (ModelWithCorners.tangent IG) ∞ (equivTangentBundleProd Ic ℂ I M).symm :=
    contMDiff_equivTangentBundleProd_symm
  have hlift : ContMDiffOn 𝓘(ℝ, ℂ × V) (ModelWithCorners.tangent IG) ∞ lift U :=
    hprod.comp_contMDiffOn (hq₁.prodMk hq₂)
  have hLiftMem : MapsTo lift U ((π (ℂ × E) (TangentSpace IG)) ⁻¹' ψ.source) :=
    fun q hq ↦ ψ.map_target hq.2
  have hD := ψ.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    ψ.open_source.uniqueMDiffOn
  have hCompose := (contMDiff_snd_tangentBundle_modelSpace V IV (n := ∞)).comp_contMDiffOn
    (hD.comp hlift hLiftMem)
  apply (contMDiffOn_iff_contDiffOn.1 hCompose).congr
  intro q hq
  have hwithin := mfderivWithin_of_mem_nhds
    (ψ.open_source.mem_nhds (ψ.map_target hq.2))
    (I := IG) (I' := IV) (f := ψ)
  change mfderiv IG IV ψ (ψ.symm q.2) _ =
    mfderivWithin IG IV ψ ψ.source (ψ.symm q.2) _
  exact DFunLike.congr_fun hwithin.symm _

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
