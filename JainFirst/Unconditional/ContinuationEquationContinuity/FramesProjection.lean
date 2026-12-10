module

public import JainFirst.Pairwise.CobordismFixedBoundaryTraceIdempotent
public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube

/-!
# One exact native trace projector for a whole compact carrier

The original trace-projector constructor chooses a side retraction for one
centre. Here the compact side carrier is fixed first. A single retraction and
a single smooth finite-feature readout then work for every actual centre and
frame whose values lie in those carriers. The image is the original pulled
back native tangent plane, and the same projector fixes precisely that plane.
No continuity of a neck-indexed projector is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)

section Geometry

variable {E W B H H' M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace H'] {J : ModelWithCorners ℝ B H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ B] [J.Boundaryless] [IsManifold J ∞ N] in
private theorem ambientRetraction_range
    (e : SmoothEmbedding J 𝓘(ℝ, W) ∞ N W) {U : Set W} (hU : IsOpen U)
    (r : W → N) (hr : ContMDiffOn 𝓘(ℝ, W) J ∞ r U) (hid : ∀ x, r (e x) = x)
    (ρ : W → W) (hρ : ContDiff ℝ ∞ ρ) (hEq : EqOn ρ (e ∘ r) U)
    {x : N} (hx : e x ∈ U) : (fderiv ℝ ρ (e x)).range = (mfderiv J 𝓘(ℝ, W) e x).range := by
  have hR : ρ =ᶠ[𝓝 (e x)] e ∘ r := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hEq hy
  have hD := mfderiv_comp (e x) (e.contMDiff.mdifferentiableAt (by simp))
    (((hr (e x) hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv, hid] at hD
  have hD' : fderiv ℝ ρ (e x) =
      (mfderiv J 𝓘(ℝ, W) e x).comp (mfderiv 𝓘(ℝ, W) J r (e x)) := hR.fderiv_eq.trans hD
  rw [hD']
  refine le_antisymm ?_ ?_
  · rintro w ⟨v, rfl⟩
    exact ⟨mfderiv 𝓘(ℝ, W) J r (e x) v, rfl⟩
  · intro w hw
    obtain ⟨v, rfl⟩ := hw
    let y := mfderiv J 𝓘(ℝ, W) e x v
    refine ⟨y, ?_⟩
    have h := cobordismFixedBoundary_ambientRetraction_tangent e hU r hid ρ hρ hEq hx v
    rw [hD'] at h
    exact h

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- The side retraction is chosen once on a fixed compact carrier, before any
centre, frame, point, or neck length. -/
theorem exists_uniformTraceRetraction
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M)
    {K : Set W} (hK : IsCompact K) (hKi : K ⊆ range (i ∘ j)) [Nonempty N] :
    ∃ ρ : W → W, ContDiff ℝ ∞ ρ ∧
      ∀ (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
        (q : Square) (x : N) (_hx : j x = u q) (_hKq : i (u q) ∈ K),
        let π := cobordismFixedBoundary_traceProjectionReadout ρ (i (u q), F.matrix q)
        let P := (mfderiv J I j x).range.comap (F.frame q).toContinuousLinearMap.toLinearMap
        π.range = P ∧ ∀ v ∈ P, π v = v := by
  let e := cobordismFixedBoundary_compAmbientEmbedding i j
  have hE : ⇑e = i ∘ j := by simp [e, cobordismFixedBoundary_compAmbientEmbedding]
  obtain ⟨U, r, ρ, hU, hKU, hr, hid, hρ, hEq⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e hK (hE.symm ▸ hKi)
  refine ⟨ρ, hρ, fun u F q x hx hKq ↦ ?_⟩
  let A := F.matrix q
  let B := mfderiv J I j x
  let I' := mfderiv I 𝓘(ℝ, W) i (u q)
  let G := fderiv ℝ ρ (i (u q))
  let P := B.range.comap (F.frame q).toContinuousLinearMap.toLinearMap
  let π := cobordismFixedBoundary_traceProjectionReadout ρ (i (u q), A)
  have hA (v : E) : A v = I' (F.frame q v) := F.matrix_eq _ _
  have hI : Injective I' := i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _
  have hAinj : Injective A := by
    intro a b h
    exact (F.frame q).injective (hI ((hA a).symm.trans (h.trans (hA b))))
  have hLeft := cobordismFixedBoundary_smoothLeftInverse_left A hAinj
  have heX : e x = i (u q) := (congrFun hE x).trans (congrArg i hx)
  have hU' : e x ∈ U := heX.symm ▸ hKU hKq
  have hComposite : mfderiv J 𝓘(ℝ, W) e x = I'.comp B := by
    rw [hE, mfderiv_comp _ (i.contMDiff.mdifferentiableAt (by simp))
      (j.contMDiff.mdifferentiableAt (by simp))]
    change (mfderiv I 𝓘(ℝ, W) i (j x)).comp B = I'.comp B
    rw [hx]
  have hRange : G.range = (I'.comp B).range := by
    have H := ambientRetraction_range e hU r hr hid ρ hρ hEq hU'
    rwa [heX, hComposite] at H
  have hOn (w : TangentSpace J x) : G (I' (B w)) = I' (B w) := by
    have h := cobordismFixedBoundary_ambientRetraction_tangent e hU r hid ρ hρ hEq hU' w
    rw [heX, hComposite] at h
    exact h
  have hMaps (v : E) : π v ∈ P := by
    have hv : G (A v) ∈ (I'.comp B).range := hRange ▸ (mem_range_self (A v))
    obtain ⟨w, hw⟩ := hv
    let a := (F.frame q).symm (B w)
    have ha : A a = G (A v) := by
      rw [hA, ContinuousLinearEquiv.apply_symm_apply]
      exact hw
    have hπ : π v = a := by
      change cobordismFixedBoundary_smoothLeftInverse A (G (A v)) = a
      rw [← ha, hLeft]
    rw [hπ]
    change F.frame q a ∈ B.range
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact mem_range_self w
  have hFix (v : E) (hv : v ∈ P) : π v = v := by
    obtain ⟨w, hw⟩ := hv
    have ha : A v = I' (B w) := (hA v).trans (congrArg I' hw.symm)
    have hG : G (A v) = A v := ha.symm ▸ hOn w
    change cobordismFixedBoundary_smoothLeftInverse A (G (A v)) = v
    rw [hG, hLeft]
  refine ⟨le_antisymm ?_ ?_, hFix⟩
  · rintro _ ⟨v, rfl⟩
    exact hMaps v
  · intro v hv
    exact ⟨v, hFix v hv⟩

/-- Compactness of the original actual feature carrier gives a globally smooth
readout equal to the exact native projector at every retained centre/frame.
The cutoff is chosen once and is one on a neighbourhood of the entire carrier. -/
theorem exists_uniformTraceProjectorReadout
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M)
    {KF : Set (CobordismFixedBoundaryFeatures E W)} (hKF : IsCompact KF)
    (hActual : ∀ f ∈ KF, ActualFrameFeature i f)
    {K : Set W} (hK : IsCompact K) (hKi : K ⊆ range (i ∘ j)) [Nonempty N] :
    ∃ projector : CobordismFixedBoundaryFeatures E W → (E →L[ℝ] E),
      ContDiff ℝ ∞ projector ∧
      ∀ (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
        (q : Square) (x : N) (_hx : j x = u q)
        (_hKq : i (u q) ∈ K) (_hFq : cobordismFixedBoundaryFeature i u F.matrix q ∈ KF),
        let π := projector (cobordismFixedBoundaryFeature i u F.matrix q)
        let P := (mfderiv J I j x).range.comap (F.frame q).toContinuousLinearMap.toLinearMap
        π.range = P ∧ (∀ v, π (π v) = π v) ∧ (∀ v, π v = v ↔ v ∈ P) := by
  obtain ⟨ρ, hρ, hExact⟩ := exists_uniformTraceRetraction i j hK hKi
  let Ω : Set (CobordismFixedBoundaryFeatures E W) := {f | Injective f.2.2}
  have hΩ : IsOpen Ω := isOpen_cobordismFixedBoundary_injectiveOperator.preimage
    (continuous_snd.comp continuous_snd)
  have hKFΩ : KF ⊆ Ω := by
    intro f hf
    obtain ⟨x, -, e, he⟩ := hActual f hf
    intro v w h
    apply e.injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x
    rwa [← he, ← he]
  let π (f : CobordismFixedBoundaryFeatures E W) :=
    cobordismFixedBoundary_traceProjectionReadout ρ f.2
  have hπ : ContDiffOn ℝ ∞ π Ω :=
    (contDiffOn_cobordismFixedBoundary_traceProjectionReadout ρ hρ).comp
      contDiff_snd.contDiffOn (fun _ hf ↦ hf)
  obtain ⟨χ, hχ, _, hPlateau, _, hχsupp⟩ := hKF.exists_contDiff_cutoff hΩ hKFΩ
  let projector (f : CobordismFixedBoundaryFeatures E W) := χ f • π f
  have hProjector : ContDiff ℝ ∞ projector :=
    hπ.contDiff_smul_of_tsupport_subset hΩ hχ.contDiffOn hχsupp
  have hProjectorEq (f : CobordismFixedBoundaryFeatures E W) (hf : f ∈ KF) : projector f = π f := by
    change χ f • π f = π f
    rw [show χ f = 1 from interior_subset (hPlateau hf), one_smul]
  refine ⟨projector, hProjector, fun u F q x hx hKq hFq ↦ ?_⟩
  rw [hProjectorEq _ hFq]
  obtain ⟨hRange, hFix⟩ := hExact u F q x hx hKq
  refine ⟨hRange, ?_, ?_⟩
  · intro v
    apply hFix
    rw [← hRange]
    exact mem_range_self v
  · intro v
    constructor
    · intro hv
      rw [← hv, ← hRange]
      exact mem_range_self v
    · exact hFix v

end Geometry

end JainFirst.Unconditional.ContinuationEquationContinuity
