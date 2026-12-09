module

public import JainFirst.Floer.ConsecutiveBlockSeedProjective
public import JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveBlockCoreCovectorModels
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! The actual arity selector can be included in the signed projective covector. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

/-- The interior finite marks and the width needed by one surviving block. -/
structure BlockSeedProjectiveRegular {n : ℕ} (B : ConsecutiveMarkBlock n) (u : Fin n → ℂ) : Prop where
  finite_marks : ∀ i ∈ Icc B.first B.last, u i ≠ 1
  width_ne : B.width (projectiveBlockSeedCoordinates B u) ≠ 0

private theorem BlockSeedProjectiveRegular.eventually {n : ℕ} {B : ConsecutiveMarkBlock n}
    {u : Fin n → ℂ} (h : BlockSeedProjectiveRegular B u) :
    ∀ᶠ q in 𝓝 u, BlockSeedProjectiveRegular B q := by
  have hF (i : Fin n) : ∀ᶠ q : Fin n → ℂ in 𝓝 u, i ∈ Icc B.first B.last → q i ≠ 1 := by
    by_cases hi : i ∈ Icc B.first B.last
    · exact ((continuous_apply i).continuousAt.eventually_ne (h.finite_marks i hi)).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hi h).elim
  let c := projectiveBlockSeedCoordinates B
  have hC : ContinuousAt c u := (projectiveBlockSeedCoordinates_contDiffAt B h.finite_marks).continuousAt
  have hW : ContinuousAt (fun v : Fin n → ℂ ↦ B.width (c v)) u := by
    unfold ConsecutiveMarkBlock.width
    exact ((continuous_apply B.last).continuousAt.comp hC).sub ((continuous_apply B.first).continuousAt.comp hC)
  filter_upwards [eventually_all.2 hF,hW.eventually_ne h.width_ne] with q hq hWq
  exact ⟨hq,hWq⟩

variable {A M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {m n : ℕ}

def projectiveBlockSeedCovector (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n) (u : A → Fin n → ℂ) (F : A × ℂ → ℂ)
    (p : A × ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  projectiveBlockFreeWeight e (u p.1) (F p) •
    ∑ B ∈ Finset.univ.filter (fun B : ConsecutiveMarkBlock m ↦ B.first ≠ B.last),
      (projectiveBlockSeedSelector r (e B) (u p.1) * projectiveBlockBodyWeight (u p.1) (e B) (F p)) •
        coreSourceCovector η (fun p ↦ projectiveBlockCoreCoordinate (u p.1) (e B) (F p)) p x

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

set_option maxHeartbeats 1800000 in
/-- A single open smooth germ holds for every coefficient and target point. -/
theorem projectiveBlockSeedCovector_exists_open_smooth (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 w))
    (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n) {u : A → Fin n → ℂ} {F : A × ℂ → ℂ}
    {S : Set (A × ℂ)} {U : Set A} (hS : IsOpen S) (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F S) (hu : ContDiffOn ℝ ∞ u U) {p : A × ℂ} (hp : p ∈ S) (hpU : p.1 ∈ U)
    (hR : BlockCoreProjectiveRegular e u F p)
    (hSeed : ∀ B, B.first ≠ B.last → BlockSeedProjectiveRegular (e B) (u p.1)) :
    ∃ V : Set (A × ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ S ∧ MapsTo Prod.fst V U ∧
      ∀ v, ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : (A × ℂ) × M ↦ projectiveBlockSeedCovector r η e u F q.1 q.2 v) (V ×ˢ univ) := by
  have hUC := ((hu p.1 hpU).contDiffAt (hU.mem_nhds hpU)).continuousAt
  have hFC := ((hF p hp).contDiffAt (hS.mem_nhds hp)).continuousAt
  have hRead₀ : ContinuousAt (u ∘ (Prod.fst : A × ℂ → A)) p := hUC.comp continuousAt_fst
  have hY (B : ConsecutiveMarkBlock m) :
      ∀ᶠ q in 𝓝 p, B.first ≠ B.last → BlockSeedProjectiveRegular (e B) (u q.1) := by
    by_cases hB : B.first ≠ B.last
    · exact (hRead₀.eventually (hSeed B hB).eventually).mono fun _ h _ ↦ h
    · exact Eventually.of_forall fun _ h ↦ (hB h).elim
  have hV : {q : A × ℂ | q ∈ S ∧ q.1 ∈ U ∧ BlockCoreProjectiveRegular e u F q ∧
      ∀ B, B.first ≠ B.last → BlockSeedProjectiveRegular (e B) (u q.1)} ∈ 𝓝 p := by
    filter_upwards [hS.mem_nhds hp,(hU.preimage continuous_fst).mem_nhds hpU,
      hR.eventually hUC hFC,eventually_all.2 hY] with q hQ hQU hQR hQY
    exact ⟨hQ,hQU,hQR,hQY⟩
  obtain ⟨V,hVV,hVO,hpV⟩ := mem_nhds_iff.mp hV
  refine ⟨V,hVO,hpV,fun _ h ↦ (hVV h).1,fun _ h ↦ (hVV h).2.1,fun v ↦ ?_⟩
  let read (q : A × ℂ) := (u q.1,F q)
  have huAt (q : A × ℂ) (hq : q ∈ V) : ContDiffAt ℝ ∞ (u ∘ Prod.fst) q :=
    ((hu q.1 (hVV hq).2.1).contDiffAt (hU.mem_nhds (hVV hq).2.1)).comp q contDiffAt_fst
  have hRead (q : A × ℂ) (hq : q ∈ V) : ContDiffAt ℝ ∞ read q :=
    (huAt q hq).prodMk ((hF q (hVV hq).1).contDiffAt (hS.mem_nhds (hVV hq).1))
  have hFree : ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (A × ℂ) × M ↦ projectiveBlockFreeWeight e (u q.1.1) (F q.1)) (V ×ˢ univ) := by
    intro q hq
    have h := (hVV hq.1).2.2.1
    have hh := (projectiveBlockFreeWeight_contDiffAt e (p := read q.1) h.radial_ne h.last_ne_output
      h.neighbor_ne).comp q.1 (hRead q.1 hq.1)
    exact (hh.contMDiffAt.comp q contMDiffAt_fst).contMDiffWithinAt
  simp only [projectiveBlockSeedCovector,sum_apply,smul_apply,smul_eq_mul]
  apply hFree.mul
  apply contMDiffOn_finsetSum
  intro B hB q hq
  have h := (hVV hq.1).2.2.1
  have hB' : B.first ≠ B.last := (Finset.mem_filter.mp hB).2
  have hWidth : u q.1.1 (e B).first ≠ u q.1.1 (e B).last := h.width_ne B hB'
  have hSeedB := (hVV hq.1).2.2.2 B hB'
  have hSeedSm := ((projectiveBlockSeedSelector_contDiffAt r (e B) hSeedB.finite_marks hSeedB.width_ne).comp
    q.1 (huAt q.1 hq.1))
  have hWeight := (projectiveBlockBodyWeight_contDiffAt (e B) (p := read q.1) hWidth (h.neighbor_ne B)).comp
    q.1 (hRead q.1 hq.1)
  have hW := (hSeedSm.mul hWeight).contMDiffAt.comp q
    (contMDiffAt_fst (I := 𝓘(ℝ,A × ℂ)) (J := I))
  have hC := (projectiveBlockCoreCoordinate_contDiffAt (e B) (p := read q.1) hWidth).comp q.1 (hRead q.1 hq.1)
  exact (hW.mul (coreSourceCovector_contMDiffAt η hη hC q.2 v)).contMDiffWithinAt

end JainFirst.NativeInterface.V2
