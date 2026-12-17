module

public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.Native.StripAnalysis.Translation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# The actual translation field on the fixed-boundary cobordism

The closed-strip smooth representative is the true longitudinal
derivative in the selected native frame. Its boundary traces are proved
by differentiating the actual curve within each literal embedded side.
An exponentially decaying instance is a nonzero element of the
completed weighted space with a normalized translation slice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open NativeInterface.V2
open Native.StripAnalysis (exists_strip_translation_slice_of_exp_decay)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem cobordismFixedBoundary_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  have h : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [closedStrip])
  rw [h]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

private theorem cobordismFixedBoundary_contDiffOn_of_readout
    {X E W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set X} {A : X → E →L[ℝ] W} {v : X → W} {ξ : X → E}
    (hA : ContDiffOn ℝ ∞ A K) (hv : ContDiffOn ℝ ∞ v K)
    (hi : ∀ x ∈ K, Injective (A x)) (hξ : ∀ x ∈ K, A x (ξ x) = v x) :
    ContDiffOn ℝ ∞ ξ K := by
  intro x hx
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hi x hx)
  let Q : X → E →L[ℝ] E := fun y ↦ P.comp (A y)
  have hQ : ContDiffWithinAt ℝ ∞ Q K x := contDiffWithinAt_const.clm_comp (hA x hx)
  have hQid : Q x = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    ContinuousLinearMap.ext hP
  have hQi : (Q x).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, hQid.symm⟩
  let R : X → E →L[ℝ] E := fun y ↦ (Q y).inverse
  have hR : ContDiffWithinAt ℝ ∞ R K x := hQi.contDiffAt_map_inverse.comp_contDiffWithinAt x hQ
  have hV : ContDiffWithinAt ℝ ∞ (fun y ↦ P (v y)) K x := P.contDiff.comp_contDiffWithinAt (hv x hx)
  refine (hR.clm_apply hV).congr_of_eventuallyEq_of_mem ?_ hx
  have hnear : ∀ᶠ y in 𝓝[K] x, (Q y).IsInvertible :=
    hQ.continuousWithinAt.eventually hQi.eventually_nhds
  filter_upwards [hnear, self_mem_nhdsWithin] with y hy hyK
  have hQA : Q y (ξ y) = P (v y) := congrArg P (hξ y hyK)
  change ξ y = (Q y).inverse (P (v y))
  rw [← hQA]
  exact (hy.inverse_apply_self _).symm

section Fields

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual smooth representative uses the within-derivative to retain
the genuine derivative up to the two curved strip boundaries. -/
def cobordismFixedBoundary_longitudinalField
    (u : C(Square, M)) (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q)) (z : Point) : E :=
  (e (stripParameter z.1, chordParameter z.2)).symm
    (mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip z ds)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] [IsManifold I ∞ M] in
theorem cobordismFixedBoundary_longitudinalField_eq_open
    (u : C(Square, M)) (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q)) {z : Point} (hz : z ∈ openStrip) :
    cobordismFixedBoundary_longitudinalField u e z =
      (e (stripParameter z.1, chordParameter z.2)).symm (mfderiv 𝓘(ℝ, Point) I (stripMap u) z ds) := by
  have hs : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hy ↦ Ioo_subset_Icc_self hy)
  rw [cobordismFixedBoundary_longitudinalField, mfderivWithin_of_mem_nhds hs]

omit [IsManifold I ∞ M] in
/-- Smoothness is obtained from the smooth genuine ambient derivative
and the actual injective frame, not imposed on the physical orbit. -/
theorem contDiffOn_cobordismFixedBoundary_longitudinalField
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip) :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_longitudinalField u F.frame) closedStrip := by
  let A (z : Point) := F.matrix (stripParameter z.1, chordParameter z.2)
  let v (z : Point) := fderivWithin ℝ (i ∘ stripMap u) closedStrip z ds
  have hv : ContDiffOn ℝ ∞ v closedStrip :=
    (((i.contMDiff.comp_contMDiffOn hu).contDiffOn).fderivWithin (m := ∞)
      cobordismFixedBoundary_uniqueDiff (by simp)).clm_apply contDiffOn_const
  refine cobordismFixedBoundary_contDiffOn_of_readout F.matrix_smooth hv ?_ ?_
  · intro z _ a b h
    change F.matrix (stripParameter z.1, chordParameter z.2) a =
      F.matrix (stripParameter z.1, chordParameter z.2) b at h
    rw [F.matrix_eq, F.matrix_eq] at h
    exact (F.frame _).injective (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ h)
  · intro z hz
    let q : Square := (stripParameter z.1, chordParameter z.2)
    have h := mfderiv_comp_mfderivWithin z (i.contMDiff.mdifferentiableAt (by simp))
      ((hu z hz).mdifferentiableWithinAt (by simp))
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (cobordismFixedBoundary_uniqueDiff z hz))
    rw [mfderivWithin_eq_fderivWithin] at h
    change F.matrix q ((F.frame q).symm (mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip z ds)) =
      fderivWithin ℝ (i ∘ stripMap u) closedStrip z ds
    rw [F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun h ds).symm

variable {B JH N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace JH] {J : ModelWithCorners ℝ B JH}
  [TopologicalSpace N] [ChartedSpace JH N]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The true longitudinal derivative on an actual fixed side belongs to
the image of its actual embedding differential. -/
theorem cobordismFixedBoundary_longitudinal_mem_embeddedSide
    (j : SmoothEmbedding J I ∞ N M) (u : C(Square, M))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (t : ChordInterval) (hside : ∀ q, u (q, t) ∈ range j) (s : ℝ) :
    ∃ a : TangentSpace J (hside (stripParameter s)).choose,
      (mfderiv J I j (hside (stripParameter s)).choose a : E) =
        (mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip ((s, (t : ℝ)) : Point) ds : E) := by
  let ℓ : ℝ → Point := fun r ↦ (r, t.val)
  have hℓ : ContDiff ℝ ∞ ℓ := contDiff_id.prodMk contDiff_const
  have hℓin (r : ℝ) : ℓ r ∈ closedStrip := t.property
  let g : ℝ → M := stripMap u ∘ ℓ
  have hg : ContMDiff 𝓘(ℝ) I ∞ g :=
    contMDiffOn_univ.mp (hu.comp hℓ.contDiffOn.contMDiffOn (fun r _ ↦ hℓin r))
  have hge (r : ℝ) : g r = u (stripParameter r, t) := by
    change u (stripParameter r, chordParameter (t : ℝ)) = _
    exact congrArg (fun q : ChordInterval ↦ u (stripParameter r, q)) (projIcc_val zero_le_one t)
  let x := (hside (stripParameter s)).choose
  have hx : j x = u (stripParameter s, t) := (hside _).choose_spec
  obtain ⟨c, hc, hcx, he⟩ := IsImmersionAt.exists_contMDiffAt_comp_eventuallyEq
    (j.isSmoothEmbedding.isImmersion.isImmersionAt x) j.isSmoothEmbedding.isEmbedding
    ((hg s) : ContMDiffAt 𝓘(ℝ) I ∞ g s) ((hge s).trans hx.symm)
    (Eventually.of_forall fun r ↦ (hge r).symm ▸ hside (stripParameter r))
  have hd := he.mfderiv_eq (I := 𝓘(ℝ)) (I' := I)
  rw [mfderiv_comp _ (j.contMDiff.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)), hcx] at hd
  have hℓd : (mfderiv 𝓘(ℝ) 𝓘(ℝ, Point) ℓ s (1 : ℝ) : Point) = ds := by
    rw [mfderiv_eq_fderiv]
    let L := (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)
    have h : HasFDerivAt ℓ L s := (hasFDerivAt_id s).prodMk (hasFDerivAt_const (t : ℝ) s)
    change fderiv ℝ ℓ s (1 : ℝ) = ds
    rw [h.fderiv]
    rfl
  have hgD := mfderivWithin_comp
    (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, Point)) (I'' := I) (x := s) (s := (univ : Set ℝ))
    ((hu (ℓ s) (hℓin s)).mdifferentiableWithinAt (by simp))
    ((hℓ.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)).mdifferentiableWithinAt)
    (fun r _ ↦ hℓin r) (uniqueMDiffWithinAt_univ 𝓘(ℝ))
  rw [mfderivWithin_univ, mfderivWithin_univ] at hgD
  have hgs := DFunLike.congr_fun hgD (1 : ℝ)
  change (mfderiv 𝓘(ℝ) I g s 1 : E) =
    (mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip (ℓ s)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, Point) ℓ s 1) : E) at hgs
  rw [hℓd] at hgs
  refine ⟨mfderiv 𝓘(ℝ) J c s 1, ?_⟩
  exact (DFunLike.congr_fun hd (1 : ℝ)).trans hgs


variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem cobordismFixedBoundary_longitudinal_at_time
    (u : C(Square, M)) (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q)) (s : ℝ) (t : ChordInterval) :
    (e (stripParameter s, t) (cobordismFixedBoundary_longitudinalField u e (s, (t : ℝ))) : E) =
      (mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip ((s, (t : ℝ)) : Point) ds : E) := by
  let v : E := mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip ((s, (t : ℝ)) : Point) ds
  let E₁ (q : Square) : E ≃L[ℝ] E := e q
  change E₁ (stripParameter s, t) ((E₁ (stripParameter s, chordParameter (t : ℝ))).symm v) = v
  have h : chordParameter (t : ℝ) = t := projIcc_val zero_le_one t
  rw [h, ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At each literal side the true translation field satisfies the exact
native trace condition, without requiring the side to be compact. -/
theorem cobordismFixedBoundary_longitudinal_boundaryTrace
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (e : ∀ q, E ≃L[ℝ] TangentSpace I (u q))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀) (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (s : ℝ) :
    cobordismFixedBoundary_longitudinalField u e (s, 0) ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u e h₀ h₁ false s ∧
    cobordismFixedBoundary_longitudinalField u e (s, 1) ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u e h₀ h₁ true s := by
  obtain ⟨a₀, ha₀⟩ := cobordismFixedBoundary_longitudinal_mem_embeddedSide j₀ u hu chordStart h₀ s
  obtain ⟨a₁, ha₁⟩ := cobordismFixedBoundary_longitudinal_mem_embeddedSide j₁ u hu chordFinish h₁ s
  constructor
  · change ∃ a : TangentSpace I₀ (h₀ (stripParameter s)).choose,
      (mfderiv I₀ I j₀ (h₀ (stripParameter s)).choose a : E) =
        (e (stripParameter s, chordStart) (cobordismFixedBoundary_longitudinalField u e (s, 0)) : E)
    exact ⟨a₀, ha₀.trans (cobordismFixedBoundary_longitudinal_at_time u e s chordStart).symm⟩
  · change ∃ a : TangentSpace I₁ (h₁ (stripParameter s)).choose,
      (mfderiv I₁ I j₁ (h₁ (stripParameter s)).choose a : E) =
        (e (stripParameter s, chordFinish) (cobordismFixedBoundary_longitudinalField u e (s, 1)) : E)
    exact ⟨a₁, ha₁.trans (cobordismFixedBoundary_longitudinal_at_time u e s chordFinish).symm⟩

/-- Sufficient exponential decay of the actual longitudinal jet gives the
nonzero completed physical translate and its normalized slice functional.
The representative and its exact boundary traces are constructed above. -/
theorem exists_cobordismFixedBoundary_weightedTranslation_of_decay
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    {form : SmoothTwoForm I M} {A : StripData form}
    {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hn : u.Nonstationary)
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    (F : CobordismFixedBoundaryAmbientFrame i u.map) {δ rate C R : ℝ}
    (hRate : δ < rate)
    (hDec : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(cobordismFixedBoundary_longitudinalField u.map F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u.map F.frame) closedStrip z dt)‖ ≤
        C * Real.exp (-(rate * |z.1|))) :
    let planes := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
    ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
      (orbit.val : Point → E × E × E) =ᵐ[volume.restrict openStrip]
        stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
          (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z ds)) ∧ orbit ≠ 0 ∧ slice orbit = 1 := by
  exact exists_strip_translation_slice_of_exp_decay u hn hRate _ 4 (by norm_num) _
    _ (contDiffOn_cobordismFixedBoundary_longitudinalField i u.map F u.smooth)
    (fun _ hz ↦ cobordismFixedBoundary_longitudinalField_eq_open u.map F.frame hz)
    (cobordismFixedBoundary_longitudinal_boundaryTrace j₀ j₁ u.map F.frame u.smooth h₀ h₁)
    hDec

end Fields
end JainFirst.Pairwise
