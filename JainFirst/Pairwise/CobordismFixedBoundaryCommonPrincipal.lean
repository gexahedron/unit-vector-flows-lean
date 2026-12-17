module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd
public import JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail
public import JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# The actual native full-strip principal has a common symplectic fibre

Given the actual product rotation readout of the form, the nonlinear
section's literal principal is a smooth almost-complex family in the
same fixed symplectic model. The exact curved boundary planes are
Lagrangian in that same model. This packages the physical hypotheses for
the compact core, while preserving the separately derived genuine ends.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Analysis Floer
open Floer.V4 (stripTransportMidpoint)
open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
local notation "S" => closedStrip
local notation "side" b => ite (b = true) chordFinish chordStart

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}

local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- The actual original family, conjugated by the very same geometric
centre frame as the declared nonlinear section. -/
def cobordismFixedBoundary_physicalComplex
    (A : StripData form) (F : CobordismFixedBoundaryAmbientFrame i u) (z : Point) : AlmostComplexStructure E :=
  let q := (stripParameter z.1, chordParameter z.2)
  ((A.complexStructure.freezeSmooth z.2).almostComplexStructureAt (u q)).transport (F.frame q).symm.toLinearEquiv

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The pointwise area readout and common native frame identify the
actual transported symplectic form at every source point. -/
theorem cobordismFixedBoundary_transportedForm_eq_common
    (hσ : form.IsNondegenerate) (F : CobordismFixedBoundaryAmbientFrame i u)
    (hF : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) = form.eval₂ (u (mid,mid)) v w)
    (q : Square) :
    (hσ.symplecticFormAt (u q)).transport (F.frame q).symm.toLinearEquiv = hσ.symplecticFormAt (u (mid,mid)) := by
  apply SymplecticForm.toBilinForm_injective
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change ((hσ.symplecticFormAt (u q)).transport (F.frame q).symm.toLinearEquiv) v w =
    (hσ.symplecticFormAt (u (mid,mid))) v w
  rw [SymplecticForm.transport_apply, hσ.symplecticFormAt_apply, hσ.symplecticFormAt_apply]
  exact hF q v w

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- In the same common form as the real trace planes, the actual native
principal is compatible and operator-norm smooth. The equation uses the
section's literal full spatial coefficient at every closed point. -/
theorem cobordismFixedBoundary_actualCommonPrincipal
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hσ : form.IsNondegenerate)
    (hF : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) = form.eval₂ (u (mid,mid)) v w)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) S) :
    let J := cobordismFixedBoundary_physicalComplex A F
    (∀ z, (hσ.symplecticFormAt (u (mid,mid))).Compatible (J z)) ∧
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) S ∧
      ∀ z ∈ S, C.principal (C.background z, 0) = stripAlmostComplexPrincipal J z := by
  let J := cobordismFixedBoundary_physicalComplex A F
  have hComp (z : Point) : (hσ.symplecticFormAt (u (mid,mid))).Compatible (J z) := by
    let q := (stripParameter z.1, chordParameter z.2)
    let x := u q
    let J₀ := (A.complexStructure.freezeSmooth z.2).almostComplexStructureAt x
    have hJ (v : TangentSpace I x) : J₀ v = A.complexStructure.tangentEndomorphism (z.2, x) v :=
      fixedBoundary_frozen_native_apply A z.2 x v
    have H : (hσ.symplecticFormAt x).Compatible J₀ := by
      refine ((hσ.symplecticFormAt x).compatible_iff J₀).mpr
        ⟨((hσ.symplecticFormAt x).invariant_iff J₀).mpr ?_, ?_⟩
      · intro v w
        rw [hJ, hJ, hσ.symplecticFormAt_apply, hσ.symplecticFormAt_apply]
        exact A.invariant z.2 x v w
      · intro v hv
        rw [hJ, hσ.symplecticFormAt_apply]
        exact A.tame z.2 x v hv
    have H' := H.transport (F.frame q).symm.toLinearEquiv
    rw [cobordismFixedBoundary_transportedForm_eq_common hσ F hF q] at H'
    exact H'
  have hExact (z : Point) (hz : z ∈ S) : C.principal (C.background z, 0) = stripAlmostComplexPrincipal J z := by
    apply ContinuousLinearMap.ext
    intro v
    rw [cobordismFixedBoundary_actualPrincipal_eq C z hz]
    let q := (stripParameter z.1, chordParameter z.2)
    change (F.frame q).symm (A.complexStructure.tangentEndomorphism (z.2, u q) (F.frame q v)) =
      (((A.complexStructure.freezeSmooth z.2).almostComplexStructureAt (u q)).transport
        (F.frame q).symm.toLinearEquiv) v
    rw [AlmostComplexStructure.transport_apply]
    exact congrArg (F.frame q).symm (fixedBoundary_frozen_native_apply A z.2 (u q) (F.frame q v)).symm
  have hFeat := contDiffOn_cobordismFixedBoundary_physicalFeatures i u F hu
  have hUD : UniqueDiffOn ℝ S := by
    rw [show S = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 from Set.ext (fun z ↦ by simp [closedStrip])]
    exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hBackground : ContDiffOn ℝ ∞ (fun z ↦ C.background z) S :=
    (hFeat.prodMk (hFeat.fderivWithin (m := ∞) hUD (by simp))).congr C.background_exact
  have hC : MapsTo (fun z : Point ↦ (C.background z, (0 : E))) S (C.U ×ˢ ball 0 C.S.radius) :=
    fun z _ ↦ ⟨C.background_mem (subset_closure (mem_range_self z)), mem_ball_self C.S.radius_pos⟩
  exact ⟨hComp, (C.principal_smooth.comp (hBackground.prodMk contDiffOn_const) hC).congr
    (fun z hz ↦ (hExact z hz).symm), hExact⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The actual Lagrangian condition of either side is read exactly in
the common real symplectic fibre at every longitudinal position. -/
theorem cobordismFixedBoundary_commonTracePlane_isLagrangian
    {B H' N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ B H'} [TopologicalSpace N] [ChartedSpace H' N]
    (hσ : form.IsNondegenerate) (F : CobordismFixedBoundaryAmbientFrame i u)
    (hF : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) = form.eval₂ (u (mid,mid)) v w)
    (j : SmoothEmbedding J I ∞ N M) (hj : hσ.IsLagrangianEmbedding J j)
    (q : Square) (x : N) (hx : j x = u q) :
    (hσ.symplecticFormAt (u (mid,mid))).IsLagrangian
      ((mfderiv J I j x).range.comap (F.frame q).toContinuousLinearMap.toLinearMap) := by
  let L := (mfderiv J I j x).range
  let e := (F.frame q).symm.toLinearEquiv
  have H : (hσ.symplecticFormAt (u q)).IsLagrangian L := by
    rw [← hx]
    have h := hj.isLagrangianMap
    unfold SmoothTwoForm.IsNondegenerate.IsLagrangianMap at h
    exact h x
  have hh := H.map_transport (e := e)
  rw [cobordismFixedBoundary_transportedForm_eq_common hσ F hF q] at hh
  have hE : L.map e.toLinearMap = L.comap (F.frame q).toContinuousLinearMap.toLinearMap := by
    ext v
    change (∃ w ∈ L, (F.frame q).symm w = v) ↔ F.frame q v ∈ L
    constructor
    · rintro ⟨w, hw, he⟩
      exact (by rwa [← he, ContinuousLinearEquiv.apply_symm_apply])
    · intro hv
      exact ⟨F.frame q v, hv, (F.frame q).symm_apply_apply v⟩
  exact hE ▸ hh

end JainFirst.Pairwise
