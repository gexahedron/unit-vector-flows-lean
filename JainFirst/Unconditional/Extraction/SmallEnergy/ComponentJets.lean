module

public import JainFirst.Floer.V4.StructureGaugeJetTransport
public import JainFirst.Floer.V4.SpatialJetConvergence
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V4.Coherence

/-! Compact-uniform jets of the actual component data in a fixed source chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- A smooth representative of a disc automorphism on the closed disc. -/
def componentGaugeExtension (f : DiscAutomorphism) : ℂ → ℂ :=
  (V4.DiscAutomorphism.exists_smooth_closedDisc_extension f).choose

theorem componentGaugeExtension_eqOn (f : DiscAutomorphism) :
    EqOn (componentGaugeExtension f) f.toFun closedDisc :=
  (V4.DiscAutomorphism.exists_smooth_closedDisc_extension f).choose_spec.1

theorem componentGaugeExtension_contDiffAt (f : DiscAutomorphism) {z : ℂ}
    (hz : z ∈ closedDisc) : ContDiffAt ℝ ∞ (componentGaugeExtension f) z :=
  (V4.DiscAutomorphism.exists_smooth_closedDisc_extension f).choose_spec.2 z hz

theorem componentGaugeExtension_fderiv (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ closedDisc) :
    fderiv ℝ (componentGaugeExtension f) z = fderivWithin ℝ f.toFun closedDisc z := by
  have hd := (componentGaugeExtension_contDiffAt f hz).differentiableAt (by simp)
  have hu := DiscAutomorphism.uniqueDiffOn_closedDisc z hz
  exact (hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu).symm.trans
    (fderivWithin_congr' (componentGaugeExtension_eqOn f) hz)

theorem componentGaugeExtension_differentiableAt (f : DiscAutomorphism) {z : ℂ}
    (hz : z ∈ openDisc) : DifferentiableAt ℂ (componentGaugeExtension f) z := by
  apply (f.holomorphic.differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
  exact eventuallyEq_of_mem (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    (componentGaugeExtension_eqOn f)

section Hamiltonian

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

private theorem contDiffOn_polygonHamiltonian_pullback {n : ℕ} {d : PolygonDomain n}
    (P : PolygonData d form) (α : M) (v : ℂ) {g : ℂ → ℂ} {A : Set ℂ}
    (hg : ∀ z ∈ A, ContDiffAt ℝ ∞ g z) (hmap : MapsTo g A d.surface) :
    ContDiffOn ℝ ∞ (fun p : ℂ × E ↦
      (fderiv ℝ g p.1 v).re * P.hamiltonianReal (g p.1) ((extChartAt I α).symm p.2) +
      (fderiv ℝ g p.1 v).im * P.hamiltonianImag (g p.1) ((extChartAt I α).symm p.2))
      (A ×ˢ (extChartAt I α).target) := by
  let W := A ×ˢ (extChartAt I α).target
  let read (p : ℂ × E) := (g p.1, (extChartAt I α).symm p.2)
  have hG : ContDiffOn ℝ ∞ g A := fun z hz ↦ (hg z hz).contDiffWithinAt
  have hread : ContMDiffOn 𝓘(ℝ, ℂ × E) (𝓘(ℝ, ℂ).prod I) ∞ read W :=
    (hG.comp contDiff_fst.contDiffOn fun _ (hp : _ ∈ W) ↦ hp.1).contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) α).comp
        contDiff_snd.contDiffOn.contMDiffOn (fun _ hp ↦ hp.2))
  have hreadMap : MapsTo read W (d.surface ×ˢ univ) :=
    fun p hp ↦ ⟨hmap hp.1, mem_univ _⟩
  have hR := (P.smoothReal.comp hread hreadMap).contDiffOn
  have hI := (P.smoothImag.comp hread hreadMap).contDiffOn
  have hD : ContDiffOn ℝ ∞ (fun z : ℂ ↦ fderiv ℝ g z v) A := fun z hz ↦
    (((hg z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contDiffWithinAt
  have hD' := hD.comp contDiff_fst.contDiffOn (fun p (hp : p ∈ W) ↦ hp.1)
  exact ((Complex.reCLM.contDiff.comp_contDiffOn hD').mul hR).add
    ((Complex.imCLM.contDiff.comp_contDiffOn hD').mul hI)

/-- An actual pulled Hamiltonian is smooth within the limiting disc near every point
whose image avoids a puncture of the original disc. -/
theorem componentHamiltonian_contDiffWithinAt_of_mem {n m : ℕ}
    (D : FloerGeometry (form := form) L) (X : Fin (n + 2) → O) (e : PolygonDomain (n + 1))
    (d : PolygonDomain (m + 1)) (f : DiscAutomorphism) (v : ℂ) (α : M) {p : ℂ × E}
    (hp : p ∈ d.surface ×ˢ (extChartAt I α).target) (hf : f.toFun p.1 ∈ e.surface) :
    ContDiffWithinAt ℝ ∞
      (fun q : ℂ × E ↦ V4.componentHamiltonian D X e f v q.1
        ((extChartAt I α).symm q.2)) (d.surface ×ˢ (extChartAt I α).target) p := by
  let g := componentGaugeExtension f
  let A := d.surface ∩ g ⁻¹' (range e.puncture)ᶜ
  let S := d.surface ×ˢ (extChartAt I α).target
  have hgp : g p.1 = f.toFun p.1 := componentGaugeExtension_eqOn f hp.1.1
  have hA : A ×ˢ (extChartAt I α).target ∈ 𝓝[S] p := by
    have hc : ContinuousAt (fun q : ℂ × E ↦ g q.1) p :=
      (componentGaugeExtension_contDiffAt f hp.1.1).continuousAt.comp continuousAt_fst
    have he : g p.1 ∈ (range e.puncture)ᶜ := by rw [hgp]; exact hf.2
    have hn := hc.preimage_mem_nhds ((finite_range e.puncture).isClosed.isOpen_compl.mem_nhds he)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with q hq hq'
    exact ⟨⟨hq.1, hq'⟩, hq.2⟩
  have hmap : MapsTo g A e.surface := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rw [show g z = f.toFun z from componentGaugeExtension_eqOn f hz.1.1]
    exact f.mapsTo_closed hz.1.1
  have hsm := contDiffOn_polygonHamiltonian_pullback (D.polygonData (n + 1) X e) α v
    (fun z (hz : z ∈ A) ↦ componentGaugeExtension_contDiffAt f hz.1.1) hmap p
    ⟨⟨hp.1, show g p.1 ∈ (range e.puncture)ᶜ by rw [hgp]; exact hf.2⟩, hp.2⟩
  apply (hsm.mono_of_mem_nhdsWithin hA).congr_of_mem ?_ hp
  intro q hq
  have hgq : componentGaugeExtension f q.1 = f.toFun q.1 :=
    componentGaugeExtension_eqOn f hq.1.1
  have hDq : fderiv ℝ (componentGaugeExtension f) q.1 = fderivWithin ℝ f.toFun closedDisc q.1 :=
    componentGaugeExtension_fderiv f hq.1.1
  simp only [V4.componentHamiltonian, hDq, hgq]

theorem componentHamiltonian_smooth_refl {m : ℕ} (D : FloerGeometry (form := form) L)
    (Y : Fin (m + 2) → O) (d : PolygonDomain (m + 1)) (v : ℂ) (α : M) :
    ContDiffOn ℝ ∞
      (fun q : ℂ × E ↦ V4.componentHamiltonian D Y d DiscAutomorphism.refl v q.1
        ((extChartAt I α).symm q.2)) (d.surface ×ˢ (extChartAt I α).target) :=
  fun _ hp ↦ componentHamiltonian_contDiffWithinAt_of_mem D Y d d
    DiscAutomorphism.refl v α hp hp.1

end Hamiltonian

end JainFirst.Unconditional.Extraction.SmallEnergy
