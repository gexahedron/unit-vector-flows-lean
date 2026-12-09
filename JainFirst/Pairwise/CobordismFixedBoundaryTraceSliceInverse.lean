module

public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! A common inverse over a compact track of moving projected trace planes.
The auxiliary complement makes the vertical derivative exactly the identity
without choosing a trivialization of the side plane. -/

public noncomputable section

open Function Metric Set Topology
open scoped ContDiff

namespace JainFirst.Pairwise

open Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative exists_compact_fibreCoordinateInverse)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {Z E W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Recover a small fibre vector fixed by the exact trace projector, with
the prescribed projected ambient displacement. The source and carrier
are uniform over the original compact boundary features. -/
theorem exists_cobordismFixedBoundary_traceSliceInverse
    (F : Z × E → W) (hF : ContDiff ℝ ∞ F) (π : Z → E →L[ℝ] E)
    (L : Z → W →L[ℝ] E) {U K : Set Z} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hπ : ContDiffOn ℝ ∞ π U) (hL : ContDiffOn ℝ ∞ L U)
    (hππ : ∀ z ∈ K, ∀ v, π z (π z v) = π z v)
    (hle : ∀ z ∈ K, LeftInverse (L z) (fiberDerivative F (z, 0)))
    {r : ℝ} (hr : 0 < r) :
    ∃ (V : Set Z) (Q : Z × W → E) (ρ : ℝ),
      IsOpen V ∧ K ⊆ V ∧ 0 < ρ ∧ ContDiffOn ℝ ∞ Q (V ×ˢ ball (0 : W) ρ) ∧
      (∀ z ∈ K, Q (z, 0) = 0) ∧
      ∀ z ∈ K, ∀ b ∈ ball (0 : W) ρ,
        let v := Q (z, b)
        v ∈ ball (0 : E) r ∧ π z v = v ∧
        π z (L z (F (z, v) - F (z, 0))) = π z (L z b) := by
  let J (p : Z × E) := π p.1 p.2
  let Hd (p : Z × E) := F (p.1, J p) - F (p.1, 0)
  let H (p : Z × E) := p.2 - J p + π p.1 (L p.1 (Hd p))
  have hsπ : ContDiffOn ℝ ∞ (fun p : Z × E ↦ π p.1) (U ×ˢ univ) :=
    hπ.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have hsL : ContDiffOn ℝ ∞ (fun p : Z × E ↦ L p.1) (U ×ˢ univ) :=
    hL.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1)
  have hJ : ContDiffOn ℝ ∞ J (U ×ˢ univ) := hsπ.clm_apply contDiff_snd.contDiffOn
  have hHd : ContDiffOn ℝ ∞ Hd (U ×ˢ univ) :=
    (hF.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hJ)).sub
      (hF.comp (contDiff_fst.prodMk contDiff_const)).contDiffOn
  have hH : ContDiffOn ℝ ∞ H (U ×ˢ univ) :=
    (contDiff_snd.contDiffOn.sub hJ).add (hsπ.clm_apply (hsL.clm_apply hHd))
  have hzero (z : Z) : H (z, 0) = 0 := by simp [H, Hd, J]
  have hId (z : Z) (hz : z ∈ K) : fiberDerivative H (z, 0) = 1 := by
    have hfd := hasFDerivAt_fiberDerivative F (p := (z, 0))
      (hF.differentiable (by simp) _)
    have hfd' : HasFDerivAt (fun v : E ↦ F (z, v))
        (fiberDerivative F (z, 0)) (π z 0) := by
      simpa only [map_zero] using hfd
    have hC : HasFDerivAt (fun v : E ↦ F (z, π z v))
        ((fiberDerivative F (z, 0)).comp (π z)) 0 :=
      hfd'.comp 0 (π z).hasFDerivAt
    have hD : HasFDerivAt (fun v : E ↦ H (z, v))
        (1 - π z + (π z).comp ((L z).comp ((fiberDerivative F (z, 0)).comp (π z)))) 0 :=
      ((hasFDerivAt_id 0).sub (π z).hasFDerivAt).add
        ((π z).hasFDerivAt.comp 0 ((L z).hasFDerivAt.comp 0 (hC.sub_const (F (z, 0)))))
    have hH' := hasFDerivAt_fiberDerivative H (p := (z, 0))
      ((hH.contDiffAt ((hU.prod isOpen_univ).mem_nhds
        ⟨hKU hz, mem_univ _⟩)).differentiableAt (by simp))
    rw [hH'.unique hD]
    ext v
    change v - π z v + π z (L z (fiberDerivative F (z, 0) (π z v))) = v
    rw [hle z hz, hππ z hz, sub_add_cancel]
  obtain ⟨e, _, _, _, _, _, _, hsrc, hsmall, he, hsmooth⟩ :=
    exists_compact_fibreCoordinateInverse H hK (hU.prod isOpen_univ) hH
      (fun _ hp ↦ ⟨hKU hp.1, mem_univ _⟩) hzero hId hr
  let R (p : Z × W) : Z × E := (p.1, π p.1 (L p.1 p.2))
  have hR : ContDiffOn ℝ ∞ R (U ×ˢ univ) := by
    have h1 := hπ.comp (contDiff_fst.contDiffOn (s := U ×ˢ (univ : Set W))) (fun _ hp ↦ hp.1)
    have h2 := hL.comp (contDiff_fst.contDiffOn (s := U ×ˢ (univ : Set W))) (fun _ hp ↦ hp.1)
    exact contDiff_fst.contDiffOn.prodMk (h1.clm_apply (h2.clm_apply contDiff_snd.contDiffOn))
  let D := (U ×ˢ univ) ∩ R ⁻¹' e.target
  have hD : IsOpen D := hR.continuousOn.isOpen_inter_preimage (hU.prod isOpen_univ) e.open_target
  have hDK : K ×ˢ ({0} : Set W) ⊆ D := by
    rintro ⟨z, b⟩ ⟨hz, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hk : (z, (0 : E)) ∈ K ×ˢ ({0} : Set E) := ⟨hz, mem_singleton _⟩
    have ht := e.map_source (hsrc hk)
    rw [he, hzero] at ht
    exact ⟨⟨hKU hz, mem_univ _⟩, by simpa [R] using ht⟩
  obtain ⟨V, Y, hV, hY, hKV, h0Y, hVY⟩ :=
    generalized_tube_lemma hK isCompact_singleton hD hDK
  obtain ⟨ρ, hρ, hρY⟩ := Metric.mem_nhds_iff.1 (hY.mem_nhds (h0Y rfl))
  have hVD : V ×ˢ ball (0 : W) ρ ⊆ D := fun _ hp ↦ hVY ⟨hp.1, hρY hp.2⟩
  let Q (p : Z × W) := (e.symm (R p)).2
  refine ⟨V, Q, ρ, hV, hKV, hρ,
    (hsmooth.comp (hR.mono (hVD.trans inter_subset_left)) (fun _ hp ↦ (hVD hp).2)).snd, ?_, ?_⟩
  · intro z hz
    have hk : (z, (0 : E)) ∈ K ×ˢ ({0} : Set E) := ⟨hz, mem_singleton _⟩
    have h := e.left_inv (hsrc hk)
    rw [he, hzero] at h
    simpa [Q, R] using congrArg (fun p : Z × E ↦ p.2) h
  · intro z hz b hb
    let x := e.symm (R (z,b))
    let v := Q (z,b)
    have ht : R (z,b) ∈ e.target := (hVD ⟨hKV hz, hb⟩).2
    have hc : (x.1, H x) = R (z,b) := (he x).symm.trans (e.right_inv ht)
    have hfst : x.1 = z := congrArg Prod.fst hc
    have hx : x = (z,v) := Prod.ext hfst rfl
    have hv : v ∈ ball (0 : E) r := by
      have hh : x.2 ∈ ball (0 : E) r := (hsmall (e.map_target ht)).2.2
      rwa [hx] at hh
    have hd := congrArg Prod.snd hc
    rw [hx] at hd
    change v - π z v + π z (L z (F (z, π z v) - F (z, 0))) = π z (L z b) at hd
    have hproj : π z (L z (F (z, π z v) - F (z, 0))) = π z (L z b) := by
      have hh := congrArg (π z) hd
      rw [map_add, map_sub, hππ z hz v, sub_self, zero_add, hππ z hz, hππ z hz] at hh
      exact hh
    rw [hproj, add_eq_right] at hd
    have hvp : π z v = v := (sub_eq_zero.mp hd).symm
    rw [hvp] at hproj
    exact ⟨hv, hvp, hproj⟩

end JainFirst.Pairwise
