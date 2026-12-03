module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelTests
public import JainFirst.Pairwise.CobordismFixedBoundaryFreeRegion
import all JainFirst.Floer.StripCore
import all JainFirst.StripComplexRealization

/-! A genuinely allowed open region is still an input. An actual visit of a
nonstationary strip to that region gives the geometric local detector
witness; the actual section provides all analytic interior witnesses. -/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.UREG

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 90000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Ω" => openComplexStrip
local notation "ρ" => Complex.equivRealProdCLM
local notation "dt" => ((0, 1) : Point)
local instance finiteCokernelAtVisitFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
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
local notation "Raw" => StripLp (E := E) 4
set_option quotPrecheck false in
local notation "readP" => (fun w : Point ↦ (F.frame (stripParameter w.1, chordParameter w.2)).symm)

/-- At any actual visit of a nonstationary zero-H strip to an indicated open
time-target region avoiding its two full chord graphs, finitely many original
supported compatible directions make the exact weighted derivative onto
after adjoining their parameter derivative. Both the exact physical residual
at the original state zero and the parameter derivative are retained. The
admissibility of the indicated region for a particular global perturbation
family, and generic regularity in such a family, are not conclusions. -/
theorem exists_cobordismFixedBoundary_finiteCokernelAttachment_atVisit
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hu : u.Nonstationary) (hFred : C.linearization.IsFredholm)
    {O : Set (ℝ × M)} (hO : IsOpen O)
    (hOEnd : ∀ (out : Bool) (t : ChordInterval),
      ((t : ℝ), (if out then output else input).val t) ∉ O)
    (hHit : ∃ z ∈ openStrip, (z.2, stripMap u.map z) ∈ O) :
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
        (∀ a, P a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • readP z (stripResidual (B a) u.map z)) ∧
        (∀ a, L a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • readP z
          (cobordismFixedBoundary_finiteDirection Y (z.2, stripMap u.map z) a
            (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))) ∧
        Surjective (C.linearization.coprod L) := by
  obtain ⟨Jcr,Scr,hJcr,hScr,hJcr2,hTest⟩ := cobordismFixedBoundary_actualComplexInteriorTests u C
  obtain ⟨U,hU,hUne,hReg⟩ := exists_cobordismFixedBoundary_zeroH_regularVisit u i hZero hu hO hHit
  let V := ρ ⁻¹' U
  have hV : IsOpen V := hU.preimage Complex.equivRealProdCLM.continuous
  have hVne : V.Nonempty := by
    obtain ⟨w,hw⟩ := hUne
    exact ⟨Complex.equivRealProdCLM.symm w, show ρ (Complex.equivRealProdCLM.symm w) ∈ U from by rwa [Complex.equivRealProdCLM.apply_symm_apply]⟩
  have hVΩ : V ⊆ Ω := fun z hz ↦ (hReg (ρ z) hz).1
  have hInj (z : ℂ) (hz : z ∈ V) :
      (𝓝 (z.im, stripMap u.map (ρ z))).comap (fun y ↦ (y.im, stripMap u.map (ρ y))) ≤ 𝓝 z := by
    let φ (w : Point) := (w.2, stripMap u.map w)
    change Filter.comap (φ ∘ ρ) (𝓝 (φ (ρ z))) ≤ 𝓝 z
    calc
      _ = Filter.comap ρ (Filter.comap φ (𝓝 (φ (ρ z)))) := Filter.comap_comap.symm
      _ ≤ Filter.comap ρ (𝓝 (ρ z)) := Filter.comap_mono (hReg (ρ z) hz).2.2.2
      _ = 𝓝 z := by
        have h : Filter.comap ρ (𝓝 (ρ z)) = 𝓝 (Complex.equivRealProdCLM.symm (ρ z)) := by
          simpa using Complex.equivRealProdCLM.toHomeomorph.comap_nhds_eq (ρ z)
        exact h.trans (congrArg nhds (Complex.equivRealProdCLM.symm_apply_apply z))
  exact exists_cobordismFixedBoundary_finiteCokernelAttachment u C hform hZero hFred
    (hJcr.of_le (by norm_num)) (hScr.of_le (by norm_num)) hJcr2 hTest hO hOEnd
    (continuousOn_cobordismFixedBoundary_actualTimeTangent u)
    (continuousOn_cobordismFixedBoundary_actualInverseFrameCotangent u F)
    hV hVne hVΩ (fun z hz ↦ (hReg (ρ z) hz).2.1) (fun z hz ↦ (hReg (ρ z) hz).2.2.1) hInj

end JainFirst.Pairwise
