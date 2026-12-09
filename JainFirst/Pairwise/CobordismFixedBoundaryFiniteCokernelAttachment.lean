module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelSpan
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteLpDerivative
public import JainFirst.Pairwise.CobordismFixedBoundarySupportedLpDerivative
public import JainFirst.Native.StripRelativeWeightedUniversal
public import JainFirst.Native.StripAnalysis.WeightedComplexTests
import all JainFirst.Floer.StripCore
import all JainFirst.StripComplexRealization
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Conditional finite-rank attachment at the actual fixed-boundary strip

The relative weighted cokernel detector sees the precise scalar columns
constructed from allowed supported native fields. Finite-dimensionality
of the actual state cokernel selects finitely many of the original
fields. Their one jointly smooth finite parameter family then supplies
the entire finite derivative, with the original physical frame and
weight. The permission to use the indicated open set and the analytic
and geometric test hypotheses are explicit, not selected here.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.UREG
open JainFirst.Native.Slice.Block.F3 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Ω" => openComplexStrip
local notation "ν" => Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ)
local notation "ρ" => Complex.equivRealProdCLM
local notation "dt" => ((0, 1) : Point)
local instance finiteCokernelFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundary_four_eq_ofReal : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num

local instance finiteCokernelFactDual : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (4 / 3)) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩

local instance finiteCokernelHolderConj : (ENNReal.ofReal (4 / 3)).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff]
  rw [fixedBoundary_four_eq_ofReal, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹) (by norm_num : (0 : ℝ) ≤ 4⁻¹)]
  norm_num

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun r : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ r →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ r⟯
local notation "State" => StripW1p δ planes 4
local notation "Raw" => StripLp (E := E) 4
local notation "ComplexTarget" => Lp E 4 ν
set_option quotPrecheck false

local notation "absoluteWeight" => (fun w : Point ↦ Real.exp (δ * |w.1|))
local notation "cWeight" => (fun z : ℂ ↦ Real.exp (δ * |z.re|))
local notation "vMap" => (fun z : ℂ ↦ stripMap u.map (ρ z))
local notation "vTime" => (fun z : ℂ ↦ mfderiv 𝓘(ℝ, Point) I (stripMap u.map) (ρ z) dt)
local notation "readP" => (fun w : Point ↦ (F.frame (stripParameter w.1, chordParameter w.2)).symm)
local notation "readC" => (fun z : ℂ ↦ readP (ρ z))

/-- The measured finite parameter derivative fills the cokernel of the
original fixed-boundary state derivative, provided the indicated free
regular patch lies in the allowed open region, the region avoids the
actual chord faces, and the specified CR interior identities hold.
This is the surjective linear attachment at the given strip, not a
choice of a full regular datum or a joint full-state family. -/
theorem exists_cobordismFixedBoundary_finiteCokernelAttachment
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hFred : C.linearization.IsFredholm)
    {Jcr Scr : ℂ → E →L[ℝ] E}
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJcr2 : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (hTest : ∀ φ : 𝓓(Ω, E), ∃ x : State,
      nativeComplexStripLpEquiv 4 (C.linearization x) =ᵐ[ν] fun z ↦ cWeight z •
        (fderiv ℝ (φ : ℂ → E) z 1 + Jcr z (fderiv ℝ (φ : ℂ → E) z Complex.I) + Scr z (φ z)))
    {O : Set (ℝ × M)} (hO : IsOpen O)
    (hOEnd : ∀ (out : Bool) (t : ChordInterval),
      ((t : ℝ), (if out then output else input).val t) ∉ O)
    (hw : ContinuousOn (fun z ↦ (⟨vMap z, vTime z⟩ : TangentBundle I M)) Ω)
    (hFrame : ∀ η : ℂ → E →L[ℝ] ℝ, ContinuousOn η Ω →
      ContinuousOn (fun z ↦ (⟨vMap z, (η z).comp (readC z).toContinuousLinearMap⟩ : CotangentBundle I M)) Ω)
    {patch : Set ℂ} (hPatch : IsOpen patch) (hPatchne : patch.Nonempty) (hPatchΩ : patch ⊆ Ω)
    (hFree : ∀ z ∈ patch, (z.im, vMap z) ∈ O) (hVel : ∀ z ∈ patch, vTime z ≠ 0)
    (hInj : ∀ z ∈ patch, (𝓝 (z.im, vMap z)).comap (fun y ↦ (y.im, vMap y)) ≤ 𝓝 z) :
    ∃ (n : ℕ) (Y : Fin n → Field),
      (∀ j, IsCompact (Y j).tsupport ∧ (Y j).tsupport ⊆ O ∧
        ∀ r : ℝ × M, (Y j r).toLinearMap ∈
          (hform.symplecticFormAt r.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt r)) ∧
      ∃ (B : (Fin n → ℝ) → StripData form) (P : (Fin n → ℝ) → Raw) (L : (Fin n → ℝ) →L[ℝ] Raw),
        (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
        JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
        (∀ a r, (a = 0 ∨ r ∉ O) →
          (B a).complexStructure.tangentEndomorphism r = A.complexStructure.tangentEndomorphism r) ∧
        P 0 = C.sectionMap 0 ∧ ContDiff ℝ ∞ P ∧ HasFDerivAt P L 0 ∧
        (∀ a, P a =ᵐ[μ] fun z ↦ absoluteWeight z • readP z (stripResidual (B a) u.map z)) ∧
        (∀ a, L a =ᵐ[μ] fun z ↦ absoluteWeight z • readP z
          (cobordismFixedBoundary_finiteDirection Y (z.2, stripMap u.map z) a
            (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))) ∧
        Surjective (C.linearization.coprod L) := by
  classical
  let e := (nativeComplexStripLpEquiv (V := E) 4).toContinuousLinearEquiv
  let CL := e.toContinuousLinearMap.comp C.linearization
  have hCL : CL.IsFredholm := hFred.equiv_comp e
  let Admiss := {Y : Field // IsCompact Y.tsupport ∧ Y.tsupport ⊆ O ∧
    ∀ r : ℝ × M, (Y r).toLinearMap ∈
      (hform.symplecticFormAt r.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt r)}
  have hd (Y : Admiss) : ∃ c : Raw, c =ᵐ[μ] fun z ↦ absoluteWeight z • readP z
      (Y.val (z.2, stripMap u.map z) (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt)) := by
    have hEnd (out : Bool) (t : ChordInterval) :
        ((t : ℝ), (if out then output else input).val t) ∉ Y.val.tsupport := fun h ↦ hOEnd out t (Y.property.2.1 h)
    obtain ⟨_, _, _, _, _, c, _, _, _, hc⟩ :=
      exists_cobordismFixedBoundary_supportedVariation_weightedDerivative u C hform hZero Y.val Y.property.2.2 hEnd
    exact ⟨c, hc⟩
  choose col hcol using hd
  let f : Admiss → ComplexTarget := fun Y ↦ e (col Y)
  let S := Submodule.span ℝ (range f)
  have hf (Y : Admiss) : f Y =ᵐ[ν] fun z ↦ cWeight z • readC z (Y.val (z.im, vMap z) (vTime z)) := by
    have hm := stripRealProd_measurePreserving.quasiMeasurePreserving.ae_eq_comp (hcol Y)
    filter_upwards [nativeComplexStripLpEquiv_ae 4 (col Y), hm] with z hz ht
    exact hz.trans ht
  let J₀ (r : ℝ × M) : AlmostComplexStructure E := show AlmostComplexStructure E from
    A.complexStructure.almostComplexStructureAt r
  let ω₀ (r : ℝ × M) : SymplecticForm E := show SymplecticForm E from hform.symplecticFormAt r.2
  have hω (r : ℝ × M) (v w : E) : (ω₀ r) v w = (form.eval₂ r.2 v w : ℝ) :=
    hform.symplecticFormAt_apply r.2 v w
  have hRead (r : ℝ × M) (v : E) : J₀ r v = (A.complexStructure.tangentEndomorphism r v : E) := rfl
  have hA₀ (r : ℝ × M) : (ω₀ r).Compatible (J₀ r) := by
    apply SymplecticForm.Compatible.of_tames
    · apply ((ω₀ r).invariant_iff (J₀ r)).2
      intro v w
      simpa only [hω, hRead] using A.invariant r.1 r.2 v w
    · intro v hv
      simpa only [hω, hRead] using A.tame r.1 r.2 v hv
  have hA (r : ℝ × M) : (hform.symplecticFormAt r.2).Compatible (A.complexStructure.almostComplexStructureAt r) :=
    hA₀ r
  have hc : Continuous cWeight := Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re.abs)
  have hΩ : IsPreconnected (Ω : Set ℂ) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.imCLM.toLinearMap).isPreconnected
  have hq : 1 < ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hSurj : Surjective (CL.coprod S.subtypeL) := by
    apply surjective_stripRelativeWeightedUniversal_of_variationRangeOn (p := 4) (q := ENNReal.ofReal (4 / 3))
      CL S.subtypeL hCL hΩ hJcr hScr hJcr2 hc.continuousOn
      (fun z _ ↦ Real.exp_ne_zero (δ * |z.re|)) (by norm_num) (by norm_num) hq ENNReal.ofReal_ne_top hTest
      hform A.complexStructure hA O hO vMap vTime readC hw hFrame hPatch hPatchne hPatchΩ hFree hVel hInj
    intro Y hYc hYO hYJ
    let Z : Admiss := ⟨Y, hYc, hYO, hYJ⟩
    refine ⟨f Z, subset_closure ?_, hf Z⟩
    exact ⟨⟨f Z, Submodule.subset_span (mem_range_self Z)⟩, rfl⟩
  obtain ⟨n, select, hOn⟩ := exists_cobordismFixedBoundary_finiteCokernelValues_of_span CL hCL f hSurj
  let Y : Fin n → Field := fun j ↦ (select j).val
  let K : Set (ℝ × M) := ⋃ j, (Y j).tsupport
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun j ↦ (Y j).isClosed_tsupport)
  have hKO : K ⊆ O := iUnion_subset (fun j ↦ (select j).property.2.1)
  obtain ⟨B,hBH,hBs,hFreeze,P,L,hP0,hPdiff,hDer,hPae,hLae⟩ :=
    exists_cobordismFixedBoundary_supportedFinite_weightedDerivative u C hform hZero Y hK
      (fun j ↦ subset_iUnion (fun j ↦ (Y j).tsupport) j) (fun j ↦ (select j).property.2.2)
      (fun out t h ↦ hOEnd out t (hKO h))
  refine ⟨n,Y,(fun j ↦ (select j).property),B,P,L,hBH,hBs,?_,hP0,hPdiff,hDer,hPae,hLae,?_⟩
  · intro a r ha
    exact hFreeze a r (ha.imp id (fun hn h ↦ hn (hKO h)))
  have hLj (j : Fin n) : L (Pi.single j (1 : ℝ)) = col (select j) := by
    apply Lp.ext
    filter_upwards [hLae (Pi.single j (1 : ℝ)), hcol (select j)] with z hz hz'
    rw [hz, hz']
    have he : cobordismFixedBoundary_finiteDirection Y (z.2, stripMap u.map z) (Pi.single j (1 : ℝ)) =
        (show E →L[ℝ] E from Y j (z.2, stripMap u.map z)) := by
      simp [Pi.single_apply, ite_smul, eq_comm]
    exact congrArg (fun J : E →L[ℝ] E ↦ absoluteWeight z • readP z
      (J (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))) he
  have hLa (a : Fin n → ℝ) : L a = ∑ j, a j • col (select j) := by
    have he : (∑ j, a j • Pi.single j (1 : ℝ)) = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
    calc
      L a = L (∑ j, a j • Pi.single j (1 : ℝ)) := congrArg L he.symm
      _ = ∑ j, a j • col (select j) := by
        rw [map_sum]
        simp only [map_smul, hLj]
  intro y
  obtain ⟨x,a,ha⟩ := hOn (e y)
  refine ⟨(x, a), e.injective ?_⟩
  change e (C.linearization x + L a) = e y
  rw [hLa, map_add, map_sum]
  simp only [map_smul]
  exact ha.symm

end JainFirst.Pairwise
