module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube

/-!
# The actual fixed-side projector in the physical centre frame

Differentiate the literal ambient retraction onto the fixed boundary
embedding and recover its image in the original fibre by the smooth
ambient left inverse. The resulting idempotent has exactly the true
native tangent range. It is a smooth function of the same ambient
strip value and physical frame matrix whose quantitative tail profiles
are already known.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local notation "Square" => (ChordInterval × ChordInterval)

section Algebra

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The native projector readout, expressed only in actual finite ambient
features and the fixed retraction. -/
def cobordismFixedBoundary_traceProjectionReadout (ρ : W → W) (p : W × (E →L[ℝ] W)) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse p.2).comp ((fderiv ℝ ρ p.1).comp p.2)

/-- No choices of local boundary coordinates depend on the longitudinal
position when constructing this finite smooth readout. -/
theorem contDiffOn_cobordismFixedBoundary_traceProjectionReadout (ρ : W → W) (hρ : ContDiff ℝ ∞ ρ) :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_traceProjectionReadout (E := E) ρ)
      {p : W × (E →L[ℝ] W) | Injective p.2} := by
  have hL : ContDiffOn ℝ ∞ (fun p : W × (E →L[ℝ] W) ↦ cobordismFixedBoundary_smoothLeftInverse p.2)
      {p : W × (E →L[ℝ] W) | Injective p.2} :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp)
  exact hL.clm_comp ((((contDiff_infty_iff_fderiv.1 hρ).2.comp contDiff_fst).clm_comp contDiff_snd).contDiffOn)

end Algebra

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
/-- The smooth ambient retraction has image differential equal to the exact
embedded tangent range at an embedded point where it reads the retraction. -/
private theorem cobordismFixedBoundary_ambientRetraction_range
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
/-- The first derivative of the same literal side retraction gives an exact
smooth idempotent in the native original fibre along the whole closed edge.
Its range is the pullback of the genuine tangent space of the side embedding. -/
theorem exists_cobordismFixedBoundary_traceProjectionReadout
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (j : SmoothEmbedding J I ∞ N M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u) (t : ChordInterval)
    (hTrace : ∀ s, u (s, t) ∈ range j) :
    ∃ ρ : W → W, ContDiff ℝ ∞ ρ ∧ ∀ (s : ChordInterval) (x : N) (_hx : j x = u (s, t)),
      let π := cobordismFixedBoundary_traceProjectionReadout ρ (i (u (s,t)), F.matrix (s,t))
      let P := (mfderiv J I j x).range.comap (F.frame (s,t)).toContinuousLinearMap.toLinearMap
      π.range = P ∧ ∀ v ∈ P, π v = v := by
  let _ : Nonempty N := ⟨(hTrace chordStart).choose⟩
  let e := cobordismFixedBoundary_compAmbientEmbedding i j
  have hE : ⇑e = i ∘ j := by simp [e, cobordismFixedBoundary_compAmbientEmbedding]
  let c (s : ChordInterval) := i (u (s,t))
  have hc : Continuous c := i.contMDiff.continuous.comp (u.continuous.comp (continuous_id.prodMk continuous_const))
  have hce : range c ⊆ range e := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨x, hx⟩ := hTrace s
    exact ⟨x, (congrFun hE x).trans (congrArg i hx)⟩
  obtain ⟨U, r, ρ, hU, hK, hr, hid, hρ, hEq⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e (isCompact_range hc) hce
  refine ⟨ρ, hρ, fun s x hx ↦ ?_⟩
  let A := F.matrix (s,t)
  let B := mfderiv J I j x
  let I' := mfderiv I 𝓘(ℝ, W) i (u (s,t))
  let G := fderiv ℝ ρ (c s)
  let P := B.range.comap (F.frame (s,t)).toContinuousLinearMap.toLinearMap
  let π := cobordismFixedBoundary_traceProjectionReadout ρ (c s, A)
  have hA (v : E) : A v = I' (F.frame (s,t) v) := F.matrix_eq _ _
  have hI : Injective I' := i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _
  have hAinj : Injective A := by intro a b h; exact (F.frame (s,t)).injective (hI ((hA a).symm.trans (h.trans (hA b))))
  have hLeft := cobordismFixedBoundary_smoothLeftInverse_left A hAinj
  have heX : e x = c s := (congrFun hE x).trans (congrArg i hx)
  have hU' : e x ∈ U := heX.symm ▸ hK (mem_range_self s)
  have hComposite : mfderiv J 𝓘(ℝ, W) e x = I'.comp B := by
    rw [hE, mfderiv_comp _ (i.contMDiff.mdifferentiableAt (by simp)) (j.contMDiff.mdifferentiableAt (by simp))]
    change (mfderiv I 𝓘(ℝ,W) i (j x)).comp B = I'.comp B
    rw [hx]
  have hRange : G.range = (I'.comp B).range := by
    have H := cobordismFixedBoundary_ambientRetraction_range e hU r hr hid ρ hρ hEq hU'
    rwa [heX, hComposite] at H
  have hOn (w : TangentSpace J x) : G (I' (B w)) = I' (B w) := by
    have h := cobordismFixedBoundary_ambientRetraction_tangent e hU r hid ρ hρ hEq hU' w
    rw [heX, hComposite] at h
    change G (I' (B w)) = I' (B w) at h
    exact h
  have hMaps (v : E) : π v ∈ P := by
    have hv : G (A v) ∈ (I'.comp B).range := hRange ▸ (mem_range_self (A v))
    obtain ⟨w, hw⟩ := hv
    let a := (F.frame (s,t)).symm (B w)
    have ha : A a = G (A v) := by
      rw [hA, ContinuousLinearEquiv.apply_symm_apply]
      exact hw
    have hπ : π v = a := by
      change cobordismFixedBoundary_smoothLeftInverse A (G (A v)) = a
      rw [← ha, hLeft]
    rw [hπ]
    change F.frame (s,t) a ∈ B.range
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

end Geometry

end JainFirst.Pairwise
