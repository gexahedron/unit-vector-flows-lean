module

public import JainFirst.Native.BlockC2Limit
public import JainFirst.StripBubble2Higher
public import JainFirst.StripBubble4ClosedEdge
import all JainFirst.Native.BlockC2Bubbles
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.Native.BlockF2Branes
import all JainFirst.StripCompactnessRescaling
import all JainFirst.TiltedTorusTransverse

/-!
# Higher convergence on the actual block away from concentration

The native higher-convergence adapters apply to the actual ambient inclusion,
the actual two compact brane presentations, and the fixed product structure.
Interior derivatives and both closed-edge derivatives converge along the same
subsequence. No bounds on higher derivatives or smoothness of an edge limit
are caller hypotheses.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness
open JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem block_higher_interior {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output) (Z : Finset ℂ)
    (v : ℂ → (Fin 3 → UnitSphere))
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip z‖ ≤ C) :
    ∀ (p : Fin 3 → UnitSphere) (K : Set ℂ), IsCompact K →
      K ⊆ ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∩
        v ⁻¹' (extChartAt vertexModel p).source →
      ∀ k : ℕ, TendstoUniformlyOn
        (fun n ↦ iteratedFDeriv ℝ k (extChartAt vertexModel p ∘ (u n).complexMap))
        (iteratedFDeriv ℝ k (extChartAt vertexModel p ∘ v)) atTop K := by
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_im).inter Z.finite_toSet.isClosed.isOpen_compl
  have hΩS : Ω ⊆ complexStrip \ (Z : Set ℂ) :=
    fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  apply JainFirst.Floer.higher_convergence_native_interior
    blockAmbient_isEmbedding blockAmbient_isImmersion u stripData_hamiltonian hΩ
    (fun _ hz ↦ hz.1) (fun z _ ↦ block_freezeSmooth z.im)
    (hv.mono hΩS) (hval.mono hΩS)
  intro K hK hKΩ
  obtain ⟨C, hC⟩ := hgrad K hK (hKΩ.trans hΩS)
  refine ⟨C, fun n z hz ↦ ?_⟩
  have hnhds : complexStrip ∈ 𝓝 z := mem_of_superset
    ((isOpen_Ioo.preimage continuous_im).mem_nhds (hKΩ hz).1)
    (fun _ h ↦ Ioo_subset_Icc_self h)
  simpa only [fderivWithin_of_mem_nhds hnhds] using hC n z hz

private theorem block_interior_smooth {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output) (Z : Finset ℂ)
    (v : ℂ → (Fin 3 → UnitSphere))
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip z‖ ≤ C) :
    ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) := by
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_im).inter Z.finite_toSet.isClosed.isOpen_compl
  have hΩS : Ω ⊆ complexStrip \ (Z : Set ℂ) :=
    fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hvΩ := hv.mono hΩS
  have hvalΩ := hval.mono hΩS
  have hI := block_higher_interior u Z v hv hval hgrad
  apply contMDiffOn_of_locally_contMDiffOn
  intro x hx
  let p := v x
  let χ := extChartAt vertexModel p
  have hχopen : IsOpen (Ω ∩ v ⁻¹' χ.source) :=
    hvΩ.isOpen_inter_preimage hΩ (isOpen_extChartAt_source p)
  obtain ⟨r, hr, hrχ⟩ := Metric.isOpen_iff.1 hχopen x
    ⟨hx, mem_extChartAt_source p⟩
  have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hx hvalΩ (hvΩ x hx)
  obtain ⟨s, hs, hwin⟩ := HigherConvergence.exists_eventual_smooth_chart_window
    (mem_extChartAt_source p)
    (fun n ↦ (u n).complexMap_smoothOn (Ω := Ω) (fun _ (hz : _ ∈ Ω) ↦ hz.1)) hjoint
  let R := ball x (min r s / 2)
  have hR : IsOpen R := isOpen_ball
  have hpos : 0 < min r s / 2 := half_pos (lt_min hr hs)
  have hRr : min r s / 2 < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hRs : min r s / 2 < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hRχ : R ⊆ Ω ∩ v ⁻¹' χ.source := (ball_subset_ball hRr.le).trans hrχ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hwin
  have hshift : StrictMono (fun n : ℕ ↦ n + N) :=
    fun _ _ h ↦ Nat.add_lt_add_right h N
  have hsm (n : ℕ) : ContDiffOn ℝ ∞ (χ ∘ (u (n + N)).complexMap) R :=
    (hN _ (Nat.le_add_left _ _)).2.mono (fun z hz ↦
      ⟨(hRχ hz).1, ball_subset_ball hRs.le hz⟩)
  have hjets (k : ℕ) : TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (χ ∘ (u (n + N)).complexMap))
      (iteratedFDeriv ℝ k (χ ∘ v)) atTop R := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hR).2
    intro K hKR hK U hU
    exact hshift.tendsto_atTop.eventually (hI p K hK (hKR.trans hRχ) k U hU)
  obtain ⟨w, hw, heq⟩ := hR.exists_smooth_of_locallyUniform_jet_limits
    (fun n ↦ χ ∘ (u (n + N)).complexMap) hsm
    (fun k ↦ iteratedFDeriv ℝ k (χ ∘ v)) hjets
  have hweq : EqOn (χ ∘ v) w R := by
    intro z hz
    have h := congrArg (fun q ↦ q (0 : Fin 0 → ℂ)) (heq 0 hz)
    simpa using h.symm
  have hcoord : ContDiffOn ℝ ∞ (χ ∘ v) R := hw.congr hweq
  have hvm := (contMDiffOn_extChartAt_symm (I := vertexModel) (n := ∞) p).comp
    (contMDiffOn_iff_contDiffOn.2 hcoord)
    (fun z hz ↦ χ.map_source (hRχ hz).2)
  have hreg : ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v R :=
    hvm.congr (fun z hz ↦ (χ.left_inv (hRχ hz).2).symm)
  exact ⟨R, hR, mem_ball_self hpos, hreg.mono inter_subset_right⟩

private theorem block_higher_edge {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output) (Z : Finset ℂ)
    (v : ℂ → (Fin 3 → UnitSphere))
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (upper : Bool) (x : ℂ) (hx₀ : x.im = 0)
    (hx : boundaryAffine upper 0 1 x ∈ complexStrip \ ↑Z)
    (p : Fin 3 → UnitSphere)
    (hp : v (boundaryAffine upper 0 1 x) ∈ (extChartAt vertexModel p).source) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞
      (v ∘ boundaryAffine upper 0 1) (boundaryHalfPlane ∩ ball x r) ∧
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt vertexModel p ∘ (u n).complexMap ∘ boundaryAffine upper 0 1)
          boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k
          (extChartAt vertexModel p ∘ v ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
        atTop (boundaryHalfPlane ∩ ball x r) := by
  let g := boundaryAffine upper 0 1
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + I - (1 : ℂ) * z)
      fun_prop
  let Ω := (g ⁻¹' (Z : Set ℂ)ᶜ) ∩ {z : ℂ | z.im < 1 / 2}
  have hΩ : IsOpen Ω :=
    (Z.finite_toSet.isClosed.isOpen_compl.preimage hg.continuous).inter
      (isOpen_lt continuous_im continuous_const)
  have hxΩ : x ∈ Ω := ⟨hx.2, by change x.im < 1 / 2; rw [hx₀]; norm_num⟩
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) (complexStrip \ (Z : Set ℂ)) := by
    intro z hz
    refine ⟨?_, hz.2.1⟩
    have h₀ : 0 ≤ z.im := hz.1
    have h₁ : z.im < 1 / 2 := hz.2.2
    cases upper
    · simpa [g, boundaryAffine, complexStrip] using
        And.intro h₀ (by linarith : z.im ≤ 1)
    · have hz' : 1 - z.im ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
      simpa [g, boundaryAffine, complexStrip] using hz'
  have hve : ContinuousOn (v ∘ g) (boundaryHalfPlane ∩ Ω) :=
    hv.comp hg.continuous.continuousOn hm
  have hvale := (blockAmbient_isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
    hval).comp g hm hg.continuous.continuousOn
  have hb (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane ∩ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip (g z)‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad (g '' K) (hK.image hg.continuous)
      (fun _ ⟨z, hz, he⟩ ↦ he ▸ hm (hKS hz))
    exact ⟨C, fun n z hz ↦ hC n (g z) (mem_image_of_mem g hz)⟩
  cases upper
  · exact HigherConvergence.higher_convergence_native_closed_edge
      blockAmbient_isEmbedding blockAmbient_isImmersion (lowerParam_lagrangian t) u
      stripData_hamiltonian false (range_lowerParam t).symm (block_freezeSmooth 0)
      hΩ (fun _ hz ↦ (hm hz).1) hxΩ hx₀ p hp hve hvale hb
  · exact HigherConvergence.higher_convergence_native_closed_edge
      blockAmbient_isEmbedding blockAmbient_isImmersion upperParam_lagrangian u
      stripData_hamiltonian true range_upperParam.symm (block_freezeSmooth 1)
      hΩ (fun _ hz ↦ (hm hz).1) hxΩ hx₀ p hp hve hvale hb

/-- One finite-concentration subsequence has a smooth interior limit, every canonical
interior jet and every closed-edge jet converging, and smooth edge limits. Classes may vary. -/
theorem exists_block_higher_concentration_subseq (t : ℝ) :
    ∃ ε > 0, ∀ {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
      {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → (Fin 3 → UnitSphere)),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * ε ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          ε ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v
          ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∧
        (∀ (p : Fin 3 → UnitSphere) (K : Set ℂ), IsCompact K →
          K ⊆ ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∩
            v ⁻¹' (extChartAt vertexModel p).source →
          ∀ k : ℕ, TendstoUniformlyOn
            (fun n ↦ iteratedFDeriv ℝ k
              (extChartAt vertexModel p ∘ (u (σ n)).complexMap))
            (iteratedFDeriv ℝ k (extChartAt vertexModel p ∘ v)) atTop K) ∧
        ∀ (upper : Bool) (x : ℂ), x.im = 0 →
          boundaryAffine upper 0 1 x ∈ complexStrip \ ↑Z →
          ∀ p : Fin 3 → UnitSphere,
            v (boundaryAffine upper 0 1 x) ∈ (extChartAt vertexModel p).source →
            ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞
              (v ∘ boundaryAffine upper 0 1) (boundaryHalfPlane ∩ ball x r) ∧
              ∀ k : ℕ, TendstoLocallyUniformlyOn
                (fun n ↦ iteratedFDerivWithin ℝ k
                  (extChartAt vertexModel p ∘ (u (σ n)).complexMap ∘ boundaryAffine upper 0 1)
                  boundaryHalfPlane)
                (iteratedFDerivWithin ℝ k
                  (extChartAt vertexModel p ∘ v ∘ boundaryAffine upper 0 1) boundaryHalfPlane)
                atTop (boundaryHalfPlane ∩ ball x r) := by
  obtain ⟨ε, hε, hsub⟩ := exists_block_native_concentration_subseq t
  refine ⟨ε, hε, ?_⟩
  intro input output u A hA
  obtain ⟨σ, Z, v, hσ, hZS, hcost, hmass, hv, hval, _, _, hgrad⟩ := hsub u hA
  exact ⟨σ, Z, v, hσ, hZS, hcost, hmass, hv, hval,
    block_interior_smooth (fun n ↦ u (σ n)) Z v hv hval hgrad,
    block_higher_interior (fun n ↦ u (σ n)) Z v hv hval hgrad,
    block_higher_edge (fun n ↦ u (σ n)) Z v hv hval hgrad⟩

end JainFirst.Native.Slice.Block
