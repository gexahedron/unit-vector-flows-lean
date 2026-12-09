module

public import JainFirst.NativeInterface.V2.HarmonicSourceAmbient
public import JainFirst.Floer.AffineSourceNeckCovectors
public import JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! The actual block masks, angular time and time covectors on an open source domain. -/

open Complex Filter Function Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice DomainTree

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The Cayley pole and all rotated logarithm cuts are avoided. -/
def BlockAmbientSource (d : Domain n) (z : ℂ) : Prop :=
  (outputFrame d).toFun z ≠ 1 ∧ ∀ i : Fin n,
    -I * (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)) ∈ slitPlane

theorem blockAmbientSource_of_surface (d : Domain n) {z : ℂ} (hz : z ∈ d.surface) :
    BlockAmbientSource d z := by
  refine ⟨(outputFrame_on_surface hz).2,fun i ↦ rotated_mem_slitPlane ?_ ?_⟩
  · simpa only [sub_im, ofReal_im, sub_zero] using outputHalfPlaneCoordinate_im_nonneg d hz
  · exact sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d hz i)

theorem BlockAmbientSource.ne_mark {d : Domain n} {z : ℂ} (hz : BlockAmbientSource d z) (i : Fin n) :
    outputHalfPlaneCoordinate d z ≠ (finiteCoordinate d i : ℂ) := by
  intro h
  have hslit := slitPlane_ne_zero (hz.2 i)
  rw [h, sub_self, mul_zero] at hslit
  exact hslit rfl

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {d : A → Domain n} {a : A}

theorem blockAmbientSource_eventually {z : A → ℂ}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) a) (hz : ContDiffAt ℝ ∞ z a)
    (h : BlockAmbientSource (d a) (z a)) : ∀ᶠ p in 𝓝 a, BlockAmbientSource (d p) (z p) := by
  have hFrame := (contDiffAt_outputFrame_map hd hz).continuousAt
  have hFinite := contDiffAt_outputHalfPlaneCoordinate_of_ne_one hd hz h.1
  have hGuard : ∀ i : Fin n, ∀ᶠ p in 𝓝 a,
      -I * (outputHalfPlaneCoordinate (d p) (z p) - (finiteCoordinate (d p) i : ℂ)) ∈ slitPlane := by
    intro i
    have hM := hFinite.sub (ofRealCLM.contDiff.contDiffAt.comp a (contDiffAt_finiteCoordinate hd i))
    have hC : ContinuousAt (fun p ↦ -I *
        (outputHalfPlaneCoordinate (d p) (z p) - (finiteCoordinate (d p) i : ℂ))) a :=
      (contDiffAt_const.mul hM).continuousAt
    exact hC.preimage_mem_nhds (isOpen_slitPlane.mem_nhds (h.2 i))
  filter_upwards [hFrame.eventually_ne h.1, Filter.eventually_all.2 hGuard] with q hq hq'
  exact ⟨hq,hq'⟩

theorem isOpen_setOf_blockAmbientSource (hd : ContDiff ℝ ∞ (fun p ↦ (d p).angle)) :
    IsOpen {q : A × ℂ | BlockAmbientSource (d q.1) q.2} := by
  apply isOpen_iff_mem_nhds.2
  intro q hq
  exact blockAmbientSource_eventually ((hd.comp contDiff_fst).contDiffAt) contDiffAt_snd hq

theorem blockAmbientSource_mask_contDiffAt {z : A → ℂ}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) a) (hz : ContDiffAt ℝ ∞ z a)
    (h : BlockAmbientSource (d a) (z a)) (B : ConsecutiveMarkBlock n) :
    ContDiffAt ℝ ∞ (fun p ↦ blockMask (finiteCoordinate (d p)) B
      (outputHalfPlaneCoordinate (d p) (z p))) a := by
  let F (p : A) := (finiteCoordinate (d p), outputHalfPlaneCoordinate (d p) (z p))
  have hF : ContDiffAt ℝ ∞ F a :=
    (contDiffAt_pi.mpr fun i ↦ contDiffAt_finiteCoordinate hd i).prodMk
      (contDiffAt_outputHalfPlaneCoordinate_of_ne_one hd hz h.1)
  exact (blockMask_contDiffAt B (p := F a) (coordinate_strictMono (d a)) (h.ne_mark B.first)).comp a hF

theorem blockAmbientSource_time_contDiffAt {q : A × ℂ}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) q.1)
    (hq : BlockAmbientSource (d q.1) q.2) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ affineNeckTime (d p.1) i p.2) q := by
  let W (p : A × ℂ) := outputHalfPlaneCoordinate (d p.1) p.2
  let c (p : A) := finiteCoordinate (d p) i
  have hW : ContDiffAt ℝ ∞ W q := contDiffAt_outputHalfPlaneCoordinate_of_ne_one
    (d := d ∘ Prod.fst) (hd.comp q (f := Prod.fst) contDiffAt_fst) contDiffAt_snd hq.1
  change ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ affineNeckTime (d p.1) i p.2) q
  simp only [affineNeckTime_coordinate]
  have hBranch : -I * (W q - (c q.1 : ℂ)) ∈ slitPlane := hq.2 i
  exact affineSourceTime_contDiffAt_of_slitPlane (F := W) (c := c) (p := q)
    hW (contDiffAt_finiteCoordinate hd i) hBranch

theorem blockAmbientSource_timeDifferential_contDiffAt {q : A × ℂ}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) q.1)
    (hq : BlockAmbientSource (d q.1) q.2) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ fderiv ℝ (affineNeckTime (d p.1) i) p.2) q := by
  let U (x : A × ℂ) := affineNeckTime (d x.1) i
  let π (x : (A × ℂ) × ℂ) : A × ℂ := (x.1.1,x.2)
  have hπ : ContDiff ℝ ∞ π := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hT : ContDiffAt ℝ ∞ (fun p : A × ℂ ↦ affineNeckTime (d p.1) i p.2) (π (q,q.2)) :=
    blockAmbientSource_time_contDiffAt hd hq i
  have h := hT.comp (q,q.2) (f := π) hπ.contDiffAt
  have hU : ContDiffAt ℝ ∞ (Function.uncurry U) (q,q.2) := h
  exact ContDiffAt.fderiv (f := U) hU contDiffAt_snd (by simp)

end JainFirst.NativeInterface.V2
