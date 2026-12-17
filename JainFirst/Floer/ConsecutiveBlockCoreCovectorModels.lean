module

public import JainFirst.Floer.ConsecutiveBlockFreeWeightModels
public import JainFirst.Floer.ConsecutiveBlockBodyProjective
public import JainFirst.Floer.PolygonFamilyDifferentials
import all JainFirst.NativeInterface.V2.AffineProjectiveBlockRatios

/-! Signed local Hamiltonian models for the interior block variations. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer ProjectiveBlock

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {m n : ℕ}

/-- Denominators of the angular factors and of all noncollapsed body coordinates. -/
structure BlockCoreProjectiveRegular (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n)
    (u : A → Fin n → ℂ) (F : A × ℂ → ℂ) (p : A × ℂ) : Prop where
  radial_ne : ∀ B, radialDiff (F p) (u p.1 (e B).first) ≠ 0
  last_ne_output : ∀ B, u p.1 (e B).last ≠ 1
  neighbor_ne : ∀ B j, (e B).IsNeighbor j → u p.1 (e B).first ≠ u p.1 j
  width_ne : ∀ B, B.first ≠ B.last → u p.1 (e B).first ≠ u p.1 (e B).last

omit [NormedSpace ℝ A] in
private theorem BlockCoreProjectiveRegular.eventually {e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n}
    {u : A → Fin n → ℂ} {F : A × ℂ → ℂ} {p : A × ℂ}
    (h : BlockCoreProjectiveRegular e u F p) (hu : ContinuousAt u p.1) (hF : ContinuousAt F p) :
    ∀ᶠ q in 𝓝 p, BlockCoreProjectiveRegular e u F q := by
  have hX (j : Fin n) : ContinuousAt (fun q : A × ℂ ↦ u q.1 j) p :=
    (continuous_apply j).continuousAt.comp (hu.comp continuousAt_fst)
  have hRad (B : ConsecutiveMarkBlock m) :
      ∀ᶠ q in 𝓝 p, radialDiff (F q) (u q.1 (e B).first) ≠ 0 :=
    (contDiff_radialDiff.continuous.continuousAt.comp (hF.prodMk (hX (e B).first))).eventually_ne (h.radial_ne B)
  have hLast (B : ConsecutiveMarkBlock m) : ∀ᶠ q in 𝓝 p, u q.1 (e B).last ≠ 1 :=
    (hX (e B).last).eventually_ne (h.last_ne_output B)
  have hNeighbor (B : ConsecutiveMarkBlock m) (j : Fin n) :
      ∀ᶠ q in 𝓝 p, (e B).IsNeighbor j → u q.1 (e B).first ≠ u q.1 j := by
    by_cases hj : (e B).IsNeighbor j
    · exact ((((hX (e B).first).sub (hX j)).eventually_ne
        (sub_ne_zero.mpr (h.neighbor_ne B j hj))).mono fun _ hN _ ↦ sub_ne_zero.mp hN)
    · exact Eventually.of_forall fun _ hN ↦ (hj hN).elim
  have hWidth (B : ConsecutiveMarkBlock m) :
      ∀ᶠ q in 𝓝 p, B.first ≠ B.last → u q.1 (e B).first ≠ u q.1 (e B).last := by
    by_cases hB : B.first ≠ B.last
    · exact ((((hX (e B).first).sub (hX (e B).last)).eventually_ne
        (sub_ne_zero.mpr (h.width_ne B hB))).mono fun _ hn _ ↦ sub_ne_zero.mp hn)
    · exact Eventually.of_forall fun _ hN ↦ (hB hN).elim
  filter_upwards [eventually_all.2 hRad,eventually_all.2 hLast,
    eventually_all.2 (fun B ↦ eventually_all.2 (hNeighbor B)),eventually_all.2 hWidth] with q hR hL hN hW
  exact ⟨hR,hL,hN,hW⟩

variable {M : Type}

/-- The fixed target-dependent covector pulled back by a moving source coordinate. -/
def coreSourceCovector (η : ℂ → M → ℂ →L[ℝ] ℝ) (ξ : A × ℂ → ℂ) (p : A × ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (η (ξ p) x).comp (fderiv ℝ (fun z ↦ ξ (p.1,z)) p.2)

/-- Collapsed-body terms vanish locally, leaving the non-singleton observed blocks. -/
def projectiveBlockCoreCovector (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n) (u : A → Fin n → ℂ) (F : A × ℂ → ℂ)
    (p : A × ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  projectiveBlockFreeWeight e (u p.1) (F p) •
    ∑ B ∈ Finset.univ.filter (fun B : ConsecutiveMarkBlock m ↦ B.first ≠ B.last),
      projectiveBlockBodyWeight (u p.1) (e B) (F p) •
        coreSourceCovector η (fun q ↦ projectiveBlockCoreCoordinate (u q.1) (e B) (F q)) p x

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

private theorem coreSourceCovector_contMDiffAt (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2 w))
    {ξ : A × ℂ → ℂ} {p : A × ℂ} (hξ : ContDiffAt ℝ ∞ ξ p) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (A × ℂ) × M ↦ coreSourceCovector η ξ q.1 q.2 v) (p,x) := by
  let V (q : A × ℂ) : ℂ := fderiv ℝ (fun z ↦ ξ (q.1,z)) q.2 v
  let Q := 𝓘(ℝ,A × ℂ).prod I
  have hf : ContMDiffAt Q 𝓘(ℝ,A × ℂ) ∞ (Prod.fst : (A × ℂ) × M → A × ℂ) (p,x) := contMDiffAt_fst
  have hV : ContMDiffAt Q 𝓘(ℝ,ℂ) ∞ (V ∘ Prod.fst) (p,x) :=
    (sourcePartialDerivative_contDiffAt hξ v).contMDiffAt.comp (p,x) hf
  have hArg := (hξ.contMDiffAt.comp (p,x) hf).prodMk
    (contMDiffAt_snd (I := 𝓘(ℝ,A × ℂ)) (J := I))
  have hRead (w : ℂ) := (hη w).contMDiffAt.comp (p,x) hArg
  have hRe := reCLM.contDiff.contMDiff.contMDiffAt.comp (p,x) hV
  have hIm := imCLM.contDiff.contMDiff.contMDiffAt.comp (p,x) hV
  refine (((hRe.mul (hRead 1)).add (hIm.mul (hRead Complex.I))).congr_of_eventuallyEq
    (Eventually.of_forall fun q ↦ ?_))
  let K := η (ξ q.1) q.2
  have he : (V q.1).re • (1 : ℂ) + (V q.1).im • Complex.I = V q.1 := by
    apply Complex.ext <;> simp [Complex.real_smul]
  change K (V q.1) = (V q.1).re * K 1 + (V q.1).im * K Complex.I
  calc
    _ = K ((V q.1).re • (1 : ℂ) + (V q.1).im • Complex.I) := congrArg K he.symm
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

set_option maxHeartbeats 1000000 in
/-- An actual signed smooth representative on one open source neighborhood. -/
theorem projectiveBlockCoreCovector_exists_open_smooth
    (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ η q.1 q.2 w))
    (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n) {u : A → Fin n → ℂ} {F : A × ℂ → ℂ}
    {S : Set (A × ℂ)} {U : Set A} (hS : IsOpen S) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F S) (hu : ContDiffOn ℝ ∞ u U)
    {p : A × ℂ} (hp : p ∈ S) (hpU : p.1 ∈ U) (hReg : BlockCoreProjectiveRegular e u F p) :
    ∃ V : Set (A × ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ S ∧ MapsTo Prod.fst V U ∧
      ∀ v, ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : (A × ℂ) × M ↦ projectiveBlockCoreCovector η e u F q.1 q.2 v) (V ×ˢ univ) := by
  have hV : {q : A × ℂ | q ∈ S ∧ q.1 ∈ U ∧ BlockCoreProjectiveRegular e u F q} ∈ 𝓝 p := by
    filter_upwards [hS.mem_nhds hp,(hU.preimage continuous_fst).mem_nhds hpU,
      hReg.eventually ((hu p.1 hpU).contDiffAt (hU.mem_nhds hpU)).continuousAt
        ((hF p hp).contDiffAt (hS.mem_nhds hp)).continuousAt] with q hQ hUQ hG
    exact ⟨hQ,hUQ,hG⟩
  obtain ⟨V,hVV,hVO,hpV⟩ := mem_nhds_iff.mp hV
  refine ⟨V,hVO,hpV,fun _ h ↦ (hVV h).1,fun _ h ↦ (hVV h).2.1,fun v ↦ ?_⟩
  let read (q : A × ℂ) := (u q.1,F q)
  have hRead (q : A × ℂ) (hq : q ∈ V) : ContDiffAt ℝ ∞ read q := by
    obtain ⟨hQS,hQU,_⟩ := hVV hq
    exact (((hu q.1 hQU).contDiffAt (hU.mem_nhds hQU)).comp q contDiffAt_fst).prodMk
      ((hF q hQS).contDiffAt (hS.mem_nhds hQS))
  have hFree : ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (A × ℂ) × M ↦ projectiveBlockFreeWeight e (u q.1.1) (F q.1)) (V ×ˢ univ) := by
    intro q hq
    have h := (hVV hq.1).2.2
    have hh := (projectiveBlockFreeWeight_contDiffAt e (p := read q.1) h.radial_ne h.last_ne_output
      h.neighbor_ne).comp q.1 (hRead q.1 hq.1)
    exact (hh.contMDiffAt.comp q contMDiffAt_fst).contMDiffWithinAt
  simp only [projectiveBlockCoreCovector,sum_apply,smul_apply,smul_eq_mul]
  apply hFree.mul
  apply contMDiffOn_finsetSum
  intro B hB q hq
  have h := (hVV hq.1).2.2
  have hB' : B.first ≠ B.last := (Finset.mem_filter.mp hB).2
  have hWidth : u q.1.1 (e B).first ≠ u q.1.1 (e B).last := h.width_ne B hB'
  have hW := ((projectiveBlockBodyWeight_contDiffAt (e B) (p := read q.1) hWidth (h.neighbor_ne B)).comp
    q.1 (hRead q.1 hq.1)).contMDiffAt.comp q
      (contMDiffAt_fst (I := 𝓘(ℝ,A × ℂ)) (J := I))
  have hC := (projectiveBlockCoreCoordinate_contDiffAt (e B) (p := read q.1) hWidth).comp q.1 (hRead q.1 hq.1)
  exact (hW.mul (coreSourceCovector_contMDiffAt η hη hC q.2 v)).contMDiffWithinAt

end JainFirst.NativeInterface.V2
