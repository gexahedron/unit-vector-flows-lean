module

public import JainFirst.Floer.CenteredReferenceCovectorSmooth
public import JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.ConsecutiveBlockProjectiveMask
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! A compact family of actual block covectors is smooth in finite projective marks. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n m : ℕ}

private theorem exists_closedBall_prod_property {A B : Type} [PseudoMetricSpace A]
    [TopologicalSpace B] {F : Set B} {R : Set (A × B)} {a : A} (hF : IsCompact F)
    (h : ∀ z ∈ F, R ∈ 𝓝 (a,z)) :
    ∃ ε : ℝ, 0 < ε ∧ closedBall a ε ×ˢ F ⊆ R := by
  have hI : ({a} : Set A) ×ˢ F ⊆ interior R := by
    rintro ⟨b,z⟩ ⟨hb,hz⟩
    change b = a at hb
    subst b
    exact mem_interior_iff_mem_nhds.2 (h z hz)
  obtain ⟨U,V,hU,_,ha,hFV,hUV⟩ := generalized_tube_lemma isCompact_singleton hF isOpen_interior hI
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds (ha (mem_singleton a)))
  refine ⟨δ/2,half_pos hδ,?_⟩
  rintro ⟨b,z⟩ ⟨hb,hz⟩
  have hbU : b ∈ U := hBall (mem_ball.mpr ((mem_closedBall.mp hb).trans_lt (half_lt_self hδ)))
  exact interior_subset (hUV ⟨hbU,hFV hz⟩)

local notation "A" => Fin n → ℂ

/-- The affine real center remains a genuine smooth coordinate of any finite
projective mark near the selected frame. -/
def projectiveBlockCenter (u : Fin n → ℂ) (B : ConsecutiveMarkBlock n) : ℝ :=
  (inverseCayley (u B.first)).re

theorem projectiveBlockCenter_of_first {u : Fin n → ℂ} {B : ConsecutiveMarkBlock n} {c : ℝ}
    (h : u B.first = realBoundaryPoint c) : projectiveBlockCenter u B = c := by
  unfold projectiveBlockCenter
  rw [h,show inverseCayley (realBoundaryPoint c) = (c : ℂ) from
    inverseCayley_cayley (z := (c : ℂ)) (by simp),ofReal_re]

theorem projectiveBlockCenter_real (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) :
    projectiveBlockCenter (fun j ↦ realBoundaryPoint (x j)) B = x B.first :=
  projectiveBlockCenter_of_first rfl

private theorem projectiveBlockCenter_contDiffAt (B : ConsecutiveMarkBlock n) {u : Fin n → ℂ}
    (hu : u B.first ≠ 1) : ContDiffAt ℝ ∞ (fun p ↦ projectiveBlockCenter p B) u := by
  have hX : ContDiff ℝ ∞ (fun p : A ↦ p B.first) := contDiff_apply ℝ _ B.first
  have hn : ContDiffAt ℝ ∞ (fun p : A ↦ Complex.I * (1 + p B.first)) u :=
    contDiffAt_const.mul (contDiffAt_const.add hX.contDiffAt)
  have hd : ContDiffAt ℝ ∞ (fun p : A ↦ 1 - p B.first) u :=
    contDiffAt_const.sub hX.contDiffAt
  unfold projectiveBlockCenter inverseCayley
  exact reCLM.contDiff.contDiffAt.comp u
    (UnaryStrip.contDiffAt_complex_div hn hd (sub_ne_zero.mpr hu.symm))

private theorem outputHalfPlaneCoordinate_contDiffAt_fixed (d : PolygonDomain m)
    {z : ℂ} (hz : z ∈ d.surface) : ContDiffAt ℝ ∞ (outputHalfPlaneCoordinate d) z :=
  contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d) (z := id) contDiffAt_const contDiffAt_id hz

/-- These are the actual geometric nonvanishing conditions for a projective
mask and its real-centered angular covector. -/
def ProjectiveBlockRegular (d : PolygonDomain m) (B : ConsecutiveMarkBlock n)
    (p : (Fin n → ℂ) × ℂ) : Prop :=
  p.1 B.first ≠ 1 ∧ p.1 B.last ≠ 1 ∧
  (∀ j, B.IsNeighbor j → p.1 B.first ≠ p.1 j) ∧
  ProjectiveBlock.radialDiff (outputHalfPlaneCoordinate d p.2) (p.1 B.first) ≠ 0 ∧
  outputHalfPlaneCoordinate d p.2 ≠ (projectiveBlockCenter p.1 B : ℂ)

private theorem projectiveBlockRegular_eventually (d : PolygonDomain m) (B : ConsecutiveMarkBlock n)
    {q : (Fin n → ℂ) × ℂ} (h : ProjectiveBlockRegular d B q) (hz : q.2 ∈ d.surface) :
    ∀ᶠ p in 𝓝 q, ProjectiveBlockRegular d B p := by
  have hX (j : Fin n) : Continuous (fun p : A × ℂ ↦ p.1 j) := (continuous_apply j).comp continuous_fst
  have hW : ContinuousAt (fun p : A × ℂ ↦ outputHalfPlaneCoordinate d p.2) q :=
    (outputHalfPlaneCoordinate_contDiffAt_fixed d hz).continuousAt.comp continuousAt_snd
  have hC : ContinuousAt (fun p : A × ℂ ↦ (projectiveBlockCenter p.1 B : ℂ)) q :=
    continuous_ofReal.continuousAt.comp ((projectiveBlockCenter_contDiffAt B h.1).continuousAt.comp continuousAt_fst)
  have hR := ProjectiveBlock.contDiff_radialDiff.continuous.continuousAt.comp (hW.prodMk (hX B.first).continuousAt)
  have hN (j : Fin n) : ∀ᶠ p in 𝓝 q, B.IsNeighbor j → p.1 B.first ≠ p.1 j := by
    by_cases hj : B.IsNeighbor j
    · exact (((hX B.first).sub (hX j)).continuousAt.eventually_ne
        (sub_ne_zero.mpr (h.2.2.1 j hj))).mono (fun _ hp _ ↦ sub_ne_zero.mp hp)
    · exact Eventually.of_forall fun _ hp ↦ (hj hp).elim
  filter_upwards [(hX B.first).continuousAt.eventually_ne h.1,(hX B.last).continuousAt.eventually_ne h.2.1,
    eventually_all.2 hN,hR.eventually_ne h.2.2.2.1,(hW.sub hC).eventually_ne (sub_ne_zero.mpr h.2.2.2.2)]
    with p hFirst hLast hNear hRad hCenter
  exact ⟨hFirst,hLast,hNear,hRad,sub_ne_zero.mp hCenter⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "Tgt" => ModelWithCorners.prod (𝓘(ℝ,A)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

def projectiveBlockCovector (D : StripData form) (d : PolygonDomain m) (B : ConsecutiveMarkBlock n)
    (u : Fin n → ℂ) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  projectiveBlockMask u B (outputHalfPlaneCoordinate d z) •
    centeredReferenceCovector D.hamiltonian d (projectiveBlockCenter u B) z x

set_option maxHeartbeats 800000 in
private theorem projectiveBlockCovector_contMDiffOn (D : StripData form) (d : PolygonDomain m)
    (B : ConsecutiveMarkBlock n) (v : ℂ) :
    ContMDiffOn Tgt 𝓘(ℝ) ∞ (fun p : A × ℂ × M ↦ projectiveBlockCovector D d B p.1 p.2.1 p.2.2 v)
      {p | p.2.1 ∈ d.surface ∧ ProjectiveBlockRegular d B (p.1,p.2.1)} := by
  let S : Set (A × ℂ × M) := {p | p.2.1 ∈ d.surface ∧ ProjectiveBlockRegular d B (p.1,p.2.1)}
  let T : Set (A × ℂ) := {p | p.2 ∈ d.surface ∧ ProjectiveBlockRegular d B p}
  let src (p : A × ℂ × M) := (p.1,p.2.1)
  have hSrc : ContMDiff Tgt 𝓘(ℝ,A × ℂ) ∞ src :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hMap : MapsTo src S T := fun _ hp ↦ hp
  have hMask : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ projectiveBlockMask p.1 B (outputHalfPlaneCoordinate d p.2)) T := by
    intro p hp
    let read (q : A × ℂ) := (q.1,outputHalfPlaneCoordinate d q.2)
    have hRead : ContDiffAt ℝ ∞ read p := contDiffAt_fst.prodMk
      ((outputHalfPlaneCoordinate_contDiffAt_fixed d hp.1).comp p (f := Prod.snd) contDiffAt_snd)
    have h := projectiveBlockMask_contDiffAt B (p := read p) hp.2.2.2.2.1 hp.2.2.1 hp.2.2.2.1
    exact (h.comp p (f := read) hRead).contDiffWithinAt
  have hCenter : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ projectiveBlockCenter p.1 B) T := by
    intro p hp
    exact ((projectiveBlockCenter_contDiffAt B hp.2.1).comp p (f := Prod.fst) contDiffAt_fst).contDiffWithinAt
  let ev (p : A × ℂ × M) := (projectiveBlockCenter p.1 B,p.2)
  have hEv : ContMDiffOn Tgt (𝓘(ℝ,ℝ).prod (𝓘(ℝ,ℂ).prod I)) ∞ ev S :=
    (hCenter.contMDiffOn.comp hSrc.contMDiffOn hMap).prodMk contMDiff_snd.contMDiffOn
  have hEvMap : MapsTo ev S {p | p.2.1 ∈ d.surface ∧ outputHalfPlaneCoordinate d p.2.1 ≠ (p.1 : ℂ)} :=
    fun _ hp ↦ ⟨hp.1,hp.2.2.2.2.2⟩
  apply ((hMask.contMDiffOn.comp hSrc.contMDiffOn hMap).mul
    ((centeredReferenceCovector_smooth D d v).comp hEv hEvMap)).congr
  intro p _
  rfl

set_option maxHeartbeats 1100000 in
/-- Finite many literal block terms admit one smooth parameter ball over the
entire compact source, uniformly for every target point and basis coefficient. -/
theorem projectiveBlockCovectorSum_compact_smooth {ι : Type} [Fintype ι]
    (D : ι → StripData form) (d : PolygonDomain m) (B : ι → ConsecutiveMarkBlock n)
    {u : Fin n → ℂ} {F : Set ℂ} (hF : IsCompact F) (hFs : F ⊆ d.surface)
    (hReg : ∀ z ∈ F, ∀ i, ProjectiveBlockRegular d (B i) (u,z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v, ContMDiffOn Tgt 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ (∑ i, projectiveBlockCovector (D i) d (B i) p.1 p.2.1 p.2.2) v)
      (closedBall u ε ×ˢ (F ×ˢ univ)) := by
  obtain ⟨ε,hε,hBall⟩ := exists_closedBall_prod_property
    (a := u) (R := {p | ∀ i, ProjectiveBlockRegular d (B i) p}) hF
    (fun z hz ↦ eventually_all.2 fun i ↦ projectiveBlockRegular_eventually d (B i) (hReg z hz i) (hFs hz))
  refine ⟨ε,hε,fun v ↦ ?_⟩
  simp only [sum_apply]
  apply contMDiffOn_finsetSum
  intro i _
  exact (projectiveBlockCovector_contMDiffOn (D i) d (B i) v).mono
    (fun p hp ↦ ⟨hFs hp.2.1,hBall ⟨hp.1,hp.2.1⟩ i⟩)

end JainFirst.NativeInterface.V2
