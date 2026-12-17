module

public import JainFirst.Pairwise.CobordismFixedBoundaryCoefficientTail
public import TauCeti.Geometry.Symplectic.SymplecticTransport
import all TauCeti.Geometry.Symplectic.Lagrangian.Manifold

/-!
# The native time model at one actual fixed-boundary end

For each literal constant chord, transport the actual symplectic
fibre and the original time path by its true constant centre frame.
The two endpoint planes are the actual transverse embedded boundary
tangents. This is a per-end readout, not a common round frame.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (stripTransportMidpoint)
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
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
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
/-- On a constant chord face the actual centre frame, read in the
original model tangent fibre, really is constant. -/
theorem cobordismFixedBoundary_endFrame_eq
    (positive : Bool)
    (hu : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hF : ∀ τ, F.matrix (side positive, τ) = F.matrix (side positive, mid))
    (τ : ChordInterval) :
    (F.frame (side positive, τ) : E ≃L[ℝ] E) = (F.frame (side positive, mid) : E ≃L[ℝ] E) := by
  apply ContinuousLinearEquiv.ext
  funext v
  have H := DFunLike.congr_fun (hF τ) v
  rw [F.matrix_eq, F.matrix_eq] at H
  let L (x : M) : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) i x
  change L (u (side positive, τ)) (F.frame (side positive, τ) v) =
    L (u (side positive, mid)) (F.frame (side positive, mid) v) at H
  rw [hu τ] at H
  exact i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (u (side positive, mid)) H

/-- The actual per-end symplectic form in the same chart centre frame. -/
def cobordismFixedBoundary_timeEndForm
    (hσ : form.IsNondegenerate) (F : CobordismFixedBoundaryAmbientFrame i u) (positive : Bool) :
    SymplecticForm E :=
  (hσ.symplecticFormAt (u (side positive, mid))).transport
    (F.frame (side positive, mid)).symm.toLinearEquiv

/-- The exact original end time dependence in that fixed native frame. -/
def cobordismFixedBoundary_timeEndComplex
    (A : StripData form) (F : CobordismFixedBoundaryAmbientFrame i u) (positive : Bool) (t : ℝ) :
    AlmostComplexStructure E :=
  ((A.complexStructure.freezeSmooth t).almostComplexStructureAt (u (side positive, mid))).transport
    (F.frame (side positive, mid)).symm.toLinearEquiv

omit [FiniteDimensional ℝ E] in
private theorem fixedBoundary_frozen_native_apply (A : StripData form) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    (A.complexStructure.freezeSmooth t).almostComplexStructureAt x v =
      A.complexStructure.tangentEndomorphism (t, x) v := by
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  change ((A.complexStructure.freezeSmooth t).toEndomorphism x) v = _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact A.complexStructure.freeze_apply t x v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The actual end principal is compatible with the transported original
symplectic fibre at the same chord. -/
theorem cobordismFixedBoundary_timeEndComplex_compatible
    (hσ : form.IsNondegenerate) (A : StripData form) (F : CobordismFixedBoundaryAmbientFrame i u)
    (positive : Bool) (t : ℝ) :
    (cobordismFixedBoundary_timeEndForm hσ F positive).Compatible
      (cobordismFixedBoundary_timeEndComplex A F positive t) := by
  let x := u (side positive, mid)
  let J := (A.complexStructure.freezeSmooth t).almostComplexStructureAt x
  have hJ (v : TangentSpace I x) : J v = A.complexStructure.tangentEndomorphism (t, x) v :=
    fixedBoundary_frozen_native_apply A t x v
  have H : (hσ.symplecticFormAt x).Compatible J := by
    refine ((hσ.symplecticFormAt x).compatible_iff J).mpr
      ⟨((hσ.symplecticFormAt x).invariant_iff J).mpr ?_, ?_⟩
    · intro v w
      rw [hJ, hJ, hσ.symplecticFormAt_apply, hσ.symplecticFormAt_apply]
      exact A.invariant t x v w
    · intro v hv
      rw [hJ, hσ.symplecticFormAt_apply]
      exact A.tame t x v hv
  exact H.transport (F.frame (side positive, mid)).symm.toLinearEquiv

/-- The per-end complex model is exactly the existing nonlinear section's
limiting principal, with the original time still free. -/
theorem cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (positive : Bool)
    (hu : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hF : ∀ τ, F.matrix (side positive, τ) = F.matrix (side positive, mid))
    (t : ℝ) (ht : t ∈ Width) :
    (cobordismFixedBoundary_timeEndComplex A F positive t).toLinearMap.toContinuousLinearMap =
      C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0) := by
  apply ContinuousLinearMap.ext
  intro v
  have hh := cobordismFixedBoundary_limitPrincipal_eq C positive t ht hu hF v
  let q := (side positive, chordParameter t)
  let q₀ := (side positive, mid)
  change C.principal (cobordismFixedBoundary_limitBackground i u F positive t, 0) v =
    ((F.frame q : E ≃L[ℝ] E).symm
      (A.complexStructure.tangentEndomorphism (t, u q) ((F.frame q : E ≃L[ℝ] E) v))) at hh
  have he := cobordismFixedBoundary_endFrame_eq (F := F) positive hu hF (chordParameter t)
  rw [show (F.frame q : E ≃L[ℝ] E) = (F.frame q₀ : E ≃L[ℝ] E) from he,
    show u q = u q₀ from hu _] at hh
  refine Eq.trans ?_ hh.symm
  change (((A.complexStructure.freezeSmooth t).almostComplexStructureAt (u q₀)).transport
    (F.frame q₀).symm.toLinearEquiv) v = _
  rw [AlmostComplexStructure.transport_apply]
  change (F.frame q₀).symm
    (((A.complexStructure.freezeSmooth t).almostComplexStructureAt (u q₀)) (F.frame q₀ v)) = _
  exact congrArg (F.frame q₀).symm (fixedBoundary_frozen_native_apply A t (u q₀) (F.frame q₀ v))

/-- The genuine time principal is smooth on the full closed end width.
This follows in operator norm directly from the actual smooth ambient
coefficient; no separate trivialization hypothesis is needed. -/
theorem contDiffOn_cobordismFixedBoundary_timeEndComplex
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (positive : Bool)
    (hu : ∀ τ, u (side positive, τ) = u (side positive, mid))
    (hF : ∀ τ, F.matrix (side positive, τ) = F.matrix (side positive, mid)) :
    ContDiffOn ℝ ∞ (fun t ↦
      (cobordismFixedBoundary_timeEndComplex A F positive t).toLinearMap.toContinuousLinearMap) Width := by
  let Λ := T.smoothReadout
  let g (t : ℝ) := (cobordismFixedBoundary_limitBackground i u F positive t, (0 : E))
  let D := cobordismFixedBoundary_coefficientDomain Λ C.O
  have hJ : ContDiffOn ℝ ∞ C.J (univ ×ˢ C.O) :=
    Floer.V4.contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open i.contMDiff
      C.normalize_smooth
  have hp := (contDiffOn_cobordismFixedBoundary_coefficients T.readout_smooth hJ).1
  have hg : ContDiff ℝ ∞ g :=
    (((contDiff_id.prodMk contDiff_const).prodMk contDiff_const).prodMk contDiff_const)
  have hTo : MapsTo g Width D := by
    intro t ht
    let q := (side positive, chordParameter t)
    have hq : cobordismFixedBoundaryFeature i u F.matrix q =
        (cobordismFixedBoundary_limitBackground i u F positive t).1 :=
      Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one ht))
        (Prod.ext (congrArg i (hu _)) (hF _))
    change (cobordismFixedBoundary_valueFeature (g t)) ∈ cobordismFixedBoundary_readoutDomain Λ ∧
      Λ (cobordismFixedBoundary_valueFeature (g t)) ∈ C.O
    change ((cobordismFixedBoundary_limitBackground i u F positive t).1, (0 : E)) ∈
      cobordismFixedBoundary_readoutDomain Λ ∧
      Λ ((cobordismFixedBoundary_limitBackground i u F positive t).1, (0 : E)) ∈ C.O
    rw [← hq]
    refine ⟨T.readout_deriv_injective q 0 (mem_ball_self T.radius_pos), ?_⟩
    change T.smoothReadout (cobordismFixedBoundaryFeature i u F.matrix q, 0) ∈ C.O
    rw [← T.exact_readout q 0 (mem_ball_self T.radius_pos)]
    exact C.ambientInclusion (mem_range_self _)
  have hh : ContDiffOn ℝ ∞ (C.principal ∘ g) Width := by
    rw [C.principal_eq]
    exact hp.comp hg.contDiffOn hTo
  exact hh.congr fun t ht ↦ cobordismFixedBoundary_timeEndComplex_eq_limitPrincipal C positive hu hF t ht

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- Both transverse end planes are the actual embedded tangent images in
one and the same constant-chord frame. Their Lagrangian and transverse
conditions are inherited without any hypothesis on the comparison frame. -/
theorem cobordismFixedBoundary_timeEndPlanes_lagrangian_disjoint
    (hσ : form.IsNondegenerate) (F : CobordismFixedBoundaryAmbientFrame i u) (positive : Bool)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    {p : N₀} {q : N₁}
    (hp : j₀ p = u (side positive, mid)) (hq : j₁ q = u (side positive, mid))
    (htrans : Disjoint (mfderiv I₀ I j₀ p).range (mfderiv I₁ I j₁ q).range) :
    let e := (F.frame (side positive, mid)).symm.toLinearEquiv.toLinearMap
    let L₀ := (mfderiv I₀ I j₀ p).range.map e
    let L₁ := (mfderiv I₁ I j₁ q).range.map e
    let σ := cobordismFixedBoundary_timeEndForm hσ F positive
    σ.IsLagrangian L₀ ∧ σ.IsLagrangian L₁ ∧ Disjoint L₀ L₁ := by
  let e := (F.frame (side positive, mid)).symm.toLinearEquiv
  let σ₀ := hσ.symplecticFormAt (u (side positive, mid))
  have h0 : σ₀.IsLagrangian (mfderiv I₀ I j₀ p).range := by
    change (hσ.symplecticFormAt (u (side positive, mid))).IsLagrangian (mfderiv I₀ I j₀ p).range
    rw [← hp]
    have h := hL₀.isLagrangianMap
    unfold SmoothTwoForm.IsNondegenerate.IsLagrangianMap at h
    exact h p
  have h1 : σ₀.IsLagrangian (mfderiv I₁ I j₁ q).range := by
    change (hσ.symplecticFormAt (u (side positive, mid))).IsLagrangian (mfderiv I₁ I j₁ q).range
    rw [← hq]
    have h := hL₁.isLagrangianMap
    unfold SmoothTwoForm.IsNondegenerate.IsLagrangianMap at h
    exact h q
  exact ⟨h0.map_transport, h1.map_transport, Submodule.disjoint_map e.injective htrans⟩

end JainFirst.Pairwise
