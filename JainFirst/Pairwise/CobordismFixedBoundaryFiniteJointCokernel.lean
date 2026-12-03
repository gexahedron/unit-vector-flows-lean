module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSection
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteCokernelAtVisit
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Analysis.Fredholm.Stabilization
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# The actual joint fixed-boundary derivative with finite cokernel directions

Shrink the given open support region around a literal visit before choosing
the detector fields. This puts the same finite family inside a closed
allowed subset and attaches its identical parameter derivative to the exact
nearby-state joint equation.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "dt" => ((0, 1) : Point)
local instance finiteJointCokernelFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundary_finiteJoint_ontoFredholm_at_zero
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (A : X →L[ℝ] Y) (L : (Fin n → ℝ) →L[ℝ] Y) (hFred : A.IsFredholm)
    (Q : X × (Fin n → ℝ) → Y)
    (hDer : HasFDerivAt Q (A.coprod L) ((0 : X),(0 : Fin n → ℝ)))
    (hOnto : Surjective (A.coprod L)) :
    let D := fderiv ℝ Q ((0 : X),(0 : Fin n → ℝ))
    D.IsFredholm ∧ Surjective D ∧ D.index = A.index + (n : ℤ) := by
  change (fderiv ℝ Q ((0 : X),(0 : Fin n → ℝ))).IsFredholm ∧
    Surjective (fderiv ℝ Q ((0 : X),(0 : Fin n → ℝ))) ∧
    (fderiv ℝ Q ((0 : X),(0 : Fin n → ℝ))).index = A.index + (n : ℤ)
  rw [hDer.fderiv]
  let _ : FiniteDimensional ℝ A.ker := hFred.finite_ker
  let _ : FiniteDimensional ℝ (Y ⧸ A.range) := hFred.finite_coker
  have hn : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  exact ⟨hFred.coprod_of_finiteDimensional L, hOnto,
    by simpa only [hn] using ContinuousLinearMap.index_coprod A L⟩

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

local notation "State" => StripW1p δ planes 4
local notation "Raw" => StripLp (E := E) 4
local notation "Field" => Cₛ^∞⟮ModelWithCorners.prod (𝓘(ℝ)) I; E →L[ℝ] E,
  fun r : ℝ × M ↦ verticalTangentBundle I M 𝓘(ℝ) ℝ r →L[ℝ]
    verticalTangentBundle I M 𝓘(ℝ) ℝ r⟯

/-- At a visit to a supplied open support region, the finite fields that
kill the actual cokernel give an onto Fredholm derivative of the very same
joint nearby-state equation. The actual field sum, unchanged Hamiltonian,
closed common support subset, and exact index increase are retained.
Neither admissibility of a specific paper family nor unaugmented or generic
regularity is asserted. -/
theorem exists_cobordismFixedBoundary_finiteJointCokernel_atVisit
    (hform : form.IsNondegenerate) (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hu : u.Nonstationary) (hFred : C.linearization.IsFredholm)
    {O : Set (ℝ × M)} (hO : IsOpen O)
    (hOEnd : ∀ (out : Bool) (t : ChordInterval),
      (t.val, (if out then output else input).val t) ∉ O)
    (hHit : ∃ z ∈ openStrip, (z.2, stripMap u.map z) ∈ O)
    {margin : ℝ} (hMargin : 0 < margin) :
    ∃ (n : ℕ) (Y : Fin n → Field) (K : Set (ℝ × M)), IsClosed K ∧ K ⊆ O ∧
      (∀ j, IsCompact (Y j).tsupport ∧ (Y j).tsupport ⊆ K ∧
        ∀ r : ℝ × M, (Y j r).toLinearMap ∈
          (hform.symplecticFormAt r.2).compatibleTangentSpace (A.complexStructure.almostComplexStructureAt r)) ∧
      ∃ (B : (Fin n → ℝ) → StripData form) (P : (Fin n → ℝ) → Raw) (L : (Fin n → ℝ) →L[ℝ] Raw),
        (∀ a, (B a).hamiltonian = A.hamiltonian) ∧
        JointStripComplexSmooth (fun a ↦ (B a).complexStructure) ∧
        (∀ a q, (a = 0 ∨ q ∉ K) →
          (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q) ∧
        HasFDerivAt P L 0 ∧
        (∀ a, L a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
          (F.frame (stripParameter z.1, chordParameter z.2)).symm
            (cobordismFixedBoundary_finiteDirection Y (z.2, stripMap u.map z) a
              (show E from mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z dt))) ∧
        ∃ J : CobordismFixedBoundaryFiniteJointSection u C B P L K margin,
          let D := fderiv ℝ J.sectionMap ((0 : State),(0 : Fin n → ℝ))
          D.IsFredholm ∧ Surjective D ∧ D.index = C.linearization.index + (n : ℤ) := by
  obtain ⟨z,hz,hzO⟩ := hHit
  let x : ℝ × M := (z.2, stripMap u.map z)
  have hx : x ∈ O := hzO
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hx)
  let V : Set (ℝ × M) := ball x (ε / 2)
  let K := closure V
  have hV : IsOpen V := isOpen_ball
  have hKV : K ⊆ O :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hball)
  have hVV : V ⊆ O := subset_closure.trans hKV
  have hKEnd (out : Bool) (t : ChordInterval) :
      (t.val, (if out then output else input).val t) ∉ K :=
    fun h ↦ hOEnd out t (hKV h)
  have hVEnd (out : Bool) (t : ChordInterval) :
      (t.val, (if out then output else input).val t) ∉ V :=
    fun h ↦ hOEnd out t (hVV h)
  have hHitV : ∃ w ∈ openStrip, (w.2, stripMap u.map w) ∈ V :=
    ⟨z,hz,mem_ball_self (by linarith)⟩
  obtain ⟨n,Y,hY,B,P,L,hBH,hBsm,hBfreeze,_,_,hp,hPae,hLae,hOn⟩ :=
    exists_cobordismFixedBoundary_finiteCokernelAttachment_atVisit u C hform hZero hu hFred hV hVEnd hHitV
  have hFreeze (a : (Fin n → ℝ)) (q : ℝ × M) (hq : a = 0 ∨ q ∉ K) :
      (B a).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q :=
    hBfreeze a q (hq.imp id (fun hn hv ↦ hn (subset_closure hv)))
  obtain ⟨J⟩ := exists_cobordismFixedBoundary_supportedFinite_jointSection_of_center
    u C hZero B hBH hBsm isClosed_closure hFreeze hKEnd P L hp hPae hMargin
  have hJ := fixedBoundary_finiteJoint_ontoFredholm_at_zero C.linearization L hFred
    J.sectionMap J.joint_derivative hOn
  exact ⟨n,Y,K,isClosed_closure,hKV,
    fun j ↦ ⟨(hY j).1,(hY j).2.1.trans subset_closure,(hY j).2.2⟩,
    B,P,L,hBH,hBsm,hFreeze,hp,hLae,J,hJ⟩

end JainFirst.Pairwise
