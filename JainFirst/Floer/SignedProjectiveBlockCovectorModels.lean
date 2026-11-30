module

public import JainFirst.Floer.SignedProjectiveBlockCovectors
import all JainFirst.Floer.ProjectiveBlockHamiltonianModel
import all JainFirst.Floer.SignedProjectiveBlockCovectors
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios

/-! One signed open neighborhood carries the complete finite covector model at a corner. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : ℕ}

/-- The actual nonzero denominators and logarithm branch at a signed source point. -/
structure SignedProjectiveBlockRegular (u : A → Fin n → ℂ) (F : A × ℂ → ℂ)
    (B : ConsecutiveMarkBlock n) (p : A × ℂ) : Prop where
  first_ne_output : u p.1 B.first ≠ 1
  last_ne_output : u p.1 B.last ≠ 1
  radial_ne : ProjectiveBlock.radialDiff (F p) (u p.1 B.first) ≠ 0
  neighbor_ne : ∀ j, B.IsNeighbor j → u p.1 B.first ≠ u p.1 j
  branch : -Complex.I * (F p - (projectiveBlockCenter (u p.1) B : ℂ)) ∈ Complex.slitPlane

omit [NormedSpace ℝ A] in
private theorem SignedProjectiveBlockRegular.eventually {u : A → Fin n → ℂ} {F : A × ℂ → ℂ}
    {B : ConsecutiveMarkBlock n} {p : A × ℂ} (h : SignedProjectiveBlockRegular u F B p)
    (hu : ContinuousAt u p.1) (hF : ContinuousAt F p) :
    ∀ᶠ q in 𝓝 p, SignedProjectiveBlockRegular u F B q := by
  have hX (j : Fin n) : ContinuousAt (fun q : A × ℂ ↦ u q.1 j) p :=
    (continuous_apply j).continuousAt.comp (hu.comp continuousAt_fst)
  have hRad := ProjectiveBlock.contDiff_radialDiff.continuous.continuousAt.comp (hF.prodMk (hX B.first))
  have hCenterParam : ContinuousAt (fun a : A ↦ projectiveBlockCenter (u a) B) p.1 :=
    (projectiveBlockCenter_contDiffAt B h.first_ne_output).continuousAt.comp hu
  have hCenter : ContinuousAt (fun q : A × ℂ ↦ (projectiveBlockCenter (u q.1) B : ℂ)) p :=
    continuous_ofReal.continuousAt.comp (hCenterParam.comp continuousAt_fst)
  have hBranch : ContinuousAt
      (fun q : A × ℂ ↦ -Complex.I * (F q - (projectiveBlockCenter (u q.1) B : ℂ))) p :=
    continuousAt_const.mul (hF.sub hCenter)
  have hNear (j : Fin n) : ∀ᶠ q in 𝓝 p, B.IsNeighbor j → u q.1 B.first ≠ u q.1 j := by
    by_cases hj : B.IsNeighbor j
    · exact ((((hX B.first).sub (hX j)).eventually_ne
        (sub_ne_zero.mpr (h.neighbor_ne j hj))).mono fun _ hN _ ↦ sub_ne_zero.mp hN)
    · exact Eventually.of_forall fun _ hJ ↦ (hj hJ).elim
  filter_upwards [(hX B.first).eventually_ne h.first_ne_output,(hX B.last).eventually_ne h.last_ne_output,
    hRad.eventually_ne h.radial_ne,eventually_all.2 hNear,
    hBranch.eventually (Complex.isOpen_slitPlane.mem_nhds h.branch)] with q hf hl hr hn hb
  exact ⟨hf,hl,hr,hn,hb⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

set_option maxHeartbeats 1300000 in
/-- The same open neighborhood works for all finite summands, all tangent
directions, and every target point. -/
theorem signedProjectiveBlockCovectorSum_exists_open_smooth {ι : Type} [Fintype ι]
    (D : ι → StripData form) (B : ι → ConsecutiveMarkBlock n)
    {u : A → Fin n → ℂ} {F : A × ℂ → ℂ} {S : Set (A × ℂ)} {U : Set A}
    (hS : IsOpen S) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F S) (hu : ContDiffOn ℝ ∞ u U)
    {p : A × ℂ} (hp : p ∈ S) (hpU : p.1 ∈ U)
    (hReg : ∀ i, SignedProjectiveBlockRegular u F (B i) p) :
    ∃ V : Set (A × ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ S ∧ MapsTo Prod.fst V U ∧
      ∀ v, ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : (A × ℂ) × M ↦ (∑ i, signedProjectiveBlockCovector (D i) (B i) u F q.1 q.2) v)
        (V ×ˢ univ) := by
  have hV : {q : A × ℂ | q ∈ S ∧ q.1 ∈ U ∧ ∀ i, SignedProjectiveBlockRegular u F (B i) q} ∈ 𝓝 p := by
    filter_upwards [hS.mem_nhds hp, (hU.preimage continuous_fst).mem_nhds hpU, eventually_all.2 fun i ↦
      (hReg i).eventually ((hu p.1 hpU).continuousWithinAt.continuousAt (hU.mem_nhds hpU))
        ((hF p hp).continuousWithinAt.continuousAt (hS.mem_nhds hp))] with q hq hqU hqReg
    exact ⟨hq,hqU,hqReg⟩
  obtain ⟨V,hVV,hVO,hpV⟩ := mem_nhds_iff.mp hV
  refine ⟨V,hVO,hpV,fun _ h ↦ (hVV h).1,fun _ h ↦ (hVV h).2.1,fun v ↦ ?_⟩
  simp only [sum_apply]
  apply contMDiffOn_finsetSum
  intro i _ q hq
  obtain ⟨hS',hU',hReg'⟩ := hVV hq.1
  have h := hReg' i
  exact (signedProjectiveBlockCovector_contMDiffAt_of_slitPlane (D i) (B i)
    ((hu q.1.1 hU').contDiffAt (hU.mem_nhds hU')) ((hF q.1 hS').contDiffAt (hS.mem_nhds hS'))
    h.first_ne_output h.last_ne_output h.radial_ne h.neighbor_ne h.branch q.2 v).contMDiffWithinAt

end JainFirst.NativeInterface.V2
