module

public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! A smooth inverse for ambient displacements of the original fixed-boundary tube.
This inverts the literal tube on a common radius; it does not assert that every
nearby ambient point lies in the native target or in the tube image. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative exists_compact_fibreCoordinateInverse)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type*}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]


variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "a" => cobordismFixedBoundaryFeature i center A

/-- A common smooth displacement readout inverts every sufficiently small native fibre
of the very same tube. On small ambient inputs the returned representative has the
same projected displacement; this last conclusion alone is not native point recovery. -/
theorem CobordismFixedBoundaryCompactTube.exists_displacementInverse
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A) :
    ∃ (U : Set Features) (Q : Features × W → E) (ρ r : ℝ),
      IsOpen U ∧ range a ⊆ U ∧ 0 < ρ ∧ 0 < r ∧ r ≤ T.radius ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ q : Square, Q (a q, 0) = 0) ∧
      (∀ (q : Square) (v : E), v ∈ ball (0 : E) r →
        let b := i (T.tube (q, v)) - i (center q)
        b ∈ ball (0 : W) ρ ∧ Q (a q, b) = v) ∧
      ∀ (q : Square) (b : W), b ∈ ball (0 : W) ρ →
        let v := Q (a q, b)
        v ∈ ball (0 : E) T.radius ∧
        cobordismFixedBoundary_smoothLeftInverse (A q) (i (T.tube (q, v)) - i (center q)) =
          cobordismFixedBoundary_smoothLeftInverse (A q) b := by
  let F := T.smoothReadout
  let K := range a
  let U₀ : Set Features := {z | Injective z.2.2}
  let R (p : Features × W) : Features × E :=
    (p.1, cobordismFixedBoundary_smoothLeftInverse p.1.2.2 p.2)
  let d (p : Features × E) : W := F p - F (p.1, 0)
  let H (p : Features × E) : E := (R (p.1, d p)).2
  have hK : IsCompact K := isCompact_range (cobordismFixedBoundaryFeature i center A).continuous
  have hU₀ : IsOpen U₀ := isOpen_cobordismFixedBoundary_injectiveOperator.preimage
    (continuous_snd.comp continuous_snd)
  have hKU₀ : K ⊆ U₀ := by
    rintro _ ⟨q, rfl⟩
    change Injective (A q)
    rw [← T.center_deriv q]
    exact T.readout_deriv_injective q 0 (mem_ball_self T.radius_pos)
  have hd : ContDiff ℝ ∞ d := T.readout_smooth.sub
    (T.readout_smooth.comp (contDiff_fst.prodMk contDiff_const))
  have hR : ContDiffOn ℝ ∞ R (U₀ ×ˢ univ) := by
    have hπ : ContDiff ℝ ∞ (fun p : Features × W ↦ p.1.2.2) := contDiff_fst.snd.snd
    have hL := contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hπ.contDiffOn
      (show MapsTo _ (U₀ ×ˢ (univ : Set W)) {L : E →L[ℝ] W | Injective L} from
        fun _ hp ↦ hp.1)
    exact contDiff_fst.contDiffOn.prodMk (hL.clm_apply contDiff_snd.contDiffOn)
  have hH : ContDiffOn ℝ ∞ H (U₀ ×ˢ univ) :=
    (hR.comp (contDiff_fst.prodMk hd).contDiffOn
      (show MapsTo (fun p : Features × E ↦ (p.1, d p))
        (U₀ ×ˢ univ) (U₀ ×ˢ (univ : Set W)) from fun _ hp ↦ ⟨hp.1, mem_univ _⟩)).snd
  have hzero (z : Features) : H (z, 0) = 0 := by simp [H, R, d]
  have hD (z : Features) (hz : z ∈ K) : fiberDerivative H (z, 0) = 1 := by
    obtain ⟨q, rfl⟩ := hz
    have hF := hasFDerivAt_fiberDerivative F (p := (a q, 0))
      (T.readout_smooth.differentiable (by simp) _)
    have haux : HasFDerivAt (fun v : E ↦ H (a q, v))
        ((cobordismFixedBoundary_smoothLeftInverse (A q)).comp
          (fiberDerivative F (a q, 0))) 0 :=
      (cobordismFixedBoundary_smoothLeftInverse (A q)).hasFDerivAt.comp 0
        (hF.sub_const (F (a q, 0)))
    have hh := hasFDerivAt_fiberDerivative H (p := (a q, 0))
      ((hH.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds
        ⟨hKU₀ (mem_range_self q), mem_univ _⟩)).differentiableAt (by simp))
    rw [hh.unique haux, T.center_deriv q]
    exact ContinuousLinearMap.ext
      (cobordismFixedBoundary_smoothLeftInverse_left (A q) (hKU₀ (mem_range_self q)))
  obtain ⟨e, _, _, _, _, _, _, hsrc, hsmall, he, hsmooth⟩ :=
    exists_compact_fibreCoordinateInverse H hK (hU₀.prod isOpen_univ) hH
      (fun _ hp ↦ ⟨hKU₀ hp.1, mem_univ _⟩) hzero hD T.radius_pos
  let Z := (U₀ ×ˢ univ) ∩ R ⁻¹' e.target
  have hZ : IsOpen Z := hR.continuousOn.isOpen_inter_preimage (hU₀.prod isOpen_univ) e.open_target
  have hZK : K ×ˢ ({0} : Set W) ⊆ Z := by
    rintro ⟨z, b⟩ ⟨hz, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hk : (z, (0 : E)) ∈ K ×ˢ ({0} : Set E) := ⟨hz, mem_singleton _⟩
    have ht := e.map_source (hsrc hk)
    rw [he, hzero] at ht
    exact ⟨⟨hKU₀ hz, mem_univ _⟩, by simpa [R] using ht⟩
  obtain ⟨U, V, hU, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hZ hZK
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (h0V rfl))
  have hUZ : U ×ˢ ball (0 : W) ρ ⊆ Z := fun _ hp ↦ hUV ⟨hp.1, hρV hp.2⟩
  let Q (p : Features × W) : E := (e.symm (R p)).2
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) :=
    (hsmooth.comp (hR.mono (hUZ.trans inter_subset_left)) (fun _ hp ↦ (hUZ hp).2)).snd
  let J := e.source ∩ d ⁻¹' ball (0 : W) ρ
  have hJ : IsOpen J := e.open_source.inter (isOpen_ball.preimage hd.continuous)
  have hJK : K ×ˢ ({0} : Set E) ⊆ J := by
    rintro ⟨z, v⟩ ⟨hz, hv⟩
    have hv' : v = 0 := hv
    subst v
    exact ⟨hsrc ⟨hz, mem_singleton _⟩, by simpa [d] using mem_ball_self (x := (0 : W)) hρ⟩
  obtain ⟨U', V', _, hV', hKU', h0V', hUV'⟩ :=
    generalized_tube_lemma hK isCompact_singleton hJ hJK
  obtain ⟨r', hr', hr'V⟩ := Metric.mem_nhds_iff.1 (hV'.mem_nhds (h0V' rfl))
  let r := min r' T.radius
  have hrr : r ≤ T.radius := min_le_right _ _
  have hsmallJ (q : Square) (v : E) (hv : v ∈ ball (0 : E) r) : (a q, v) ∈ J :=
    hUV' ⟨hKU' (mem_range_self q), hr'V (ball_subset_ball (min_le_left _ _) hv)⟩
  have hdisp (q : Square) (v : E) (hv : v ∈ ball (0 : E) T.radius) :
      d (a q, v) = i (T.tube (q, v)) - i (center q) := by
    change T.smoothReadout (a q, v) - T.smoothReadout (a q, 0) = _
    rw [← T.exact_readout q v hv, ← T.exact_readout q 0 (mem_ball_self T.radius_pos), T.center_eq]
  have hleft (q : Square) (v : E) (hv : (a q, v) ∈ e.source) :
      Q (a q, d (a q, v)) = v := by
    have h := e.left_inv hv
    rw [he] at h
    exact congrArg Prod.snd h
  have hr : 0 < r := lt_min hr' T.radius_pos
  refine ⟨U, Q, ρ, r, hU, hKU, hρ, hr, hrr, hQ, ?_, ?_, ?_⟩
  · intro q
    simpa [d] using hleft q 0 (hsmallJ q 0 (mem_ball_self hr)).1
  · intro q v hv
    rw [← hdisp q v (ball_subset_ball hrr hv)]
    exact ⟨(hsmallJ q v hv).2, hleft q v (hsmallJ q v hv).1⟩
  · intro q b hb
    let x := e.symm (R (a q, b))
    have ht : R (a q, b) ∈ e.target := (hUZ ⟨hKU (mem_range_self q), hb⟩).2
    have hs : x ∈ e.source := e.map_target ht
    have hx : (x.1, H x) = R (a q, b) := (he x).symm.trans (e.right_inv ht)
    have hfst : x.1 = a q := congrArg Prod.fst hx
    have hx' : x = (a q, Q (a q, b)) := Prod.ext hfst rfl
    have hv : Q (a q, b) ∈ ball (0 : E) T.radius := by
      have hh := (hsmall hs).2.2
      rwa [hx'] at hh
    refine ⟨hv, ?_⟩
    have hp := congrArg Prod.snd hx
    rw [hx'] at hp
    change cobordismFixedBoundary_smoothLeftInverse (A q) (d (a q, Q (a q, b))) =
      cobordismFixedBoundary_smoothLeftInverse (A q) b at hp
    rwa [hdisp q _ hv] at hp

end JainFirst.Pairwise
