module

public import JainFirst.Unconditional.CompactRelativeLevels.Chart
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence

/-! A joint limit in the moving compact family. At an edge we use only the
limit from interior points to bound the sequence of densities. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.CompactRelativeLevels

open ContinuationEndWindowPassage Extraction.SmallEnergy Floer StripCompactness ContinuationCentralEquationPassage
  CompactHomotopyEquationPassage Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "Par" => (ℝ × R2)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ) IR)
local notation "Jet" => ((Par × E) × (R2 →L[ℝ] E))

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem family_density_joint (F : SmoothFamily form)
    {a b : ℕ → ℝ} {α β : ℝ} (ha : Tendsto a atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 β))
    {D : ContinuationData form} (hD : ∀ z, AgreesAt D (F.data α) z (z+(β,0)))
    (hω : form.IsNondegenerate)
    {f : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hf : ∀ n, ContMDiffOn IR I 1 (f n) closedStrip)
    (hv : ContMDiffOn IR I 1 v (closedStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn f v atTop (closedStrip ∩ V))
    (hj : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ f n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ V) ∩ v ⁻¹' (extChartAt I p).source))
    {x : R2} (hx : x ∈ closedStrip ∩ V) :
    ∃ B : ℝ, Tendsto (fun q : ℕ × R2 ↦ continuationLimitDensity (translated (F.data (a q.1)) (b q.1)) (f q.1) q.2)
      (atTop ×ˢ 𝓝[(closedStrip ∩ V) ∩ openStrip] x) (𝓝 B) ∧
      (x ∈ openStrip → B = continuationLimitDensity D v x) := by
  let p := v x
  let χ := extChartAt I p
  let S := closedStrip ∩ V
  have hp : v x ∈ χ.source := mem_extChartAt_source p
  obtain ⟨O,hO,hEq⟩ := (_root_.continuousOn_iff'.1 hv.continuousOn) χ.source
    (isOpen_extChartAt_source p)
  let U := V ∩ O
  let T := closedStrip ∩ U
  have hU : IsOpen U := hV.inter hO
  have hT : T = S ∩ v ⁻¹' χ.source := by
    calc T = S ∩ O := by simp only [T,U,S,inter_assoc]
      _ = O ∩ S := inter_comm _ _
      _ = v ⁻¹' χ.source ∩ S := hEq.symm
      _ = _ := inter_comm _ _
  have hxT : x ∈ T := hT.symm ▸ ⟨hx,hp⟩
  have hTsub : T ⊆ S := fun _ hz ↦ ⟨hz.1,hz.2.1⟩
  have hchart : MapsTo v T χ.source := fun z hz ↦ (show z ∈ S ∩ v ⁻¹' χ.source from hT ▸ hz).2
  have hc : ContDiffOn ℝ 1 (χ ∘ v) T := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (I := I) (x := p) (n := 1)).comp (hv.mono hTsub)
      (fun z hz ↦ by simpa only [χ, extChartAt_source, Set.mem_preimage] using hchart hz))
  have hd : ContinuousOn (fderivWithin ℝ (χ ∘ v) closedStrip) T := by
    refine (hc.continuousOn_fderivWithin (uniqueDiffOn_closedStrip.inter hU) le_rfl).congr ?_
    intro z hz
    exact (fderivWithin_inter (hU.mem_nhds hz.2)).symm
  have hm := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hxT (hval.mono hTsub) ((hv.continuousOn.mono hTsub) x hxT)
  have hmv : Tendsto (fun q : ℕ × R2 ↦ χ (f q.1 q.2))
      (atTop ×ˢ 𝓝[T] x) (𝓝 (χ (v x))) :=
    (continuousAt_extChartAt' hp).tendsto.comp hm
  have hmd := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hxT ((hj p).mono (show T ⊆ S ∩ v ⁻¹' χ.source from hT.le)) (hd x hxT)
  have hz : Tendsto (Prod.snd : ℕ × R2 → R2) (atTop ×ˢ 𝓝[T] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hpv : Tendsto (fun q : ℕ × R2 ↦ (a q.1,q.2+(b q.1,0))) (atTop ×ˢ 𝓝[T] x)
      (𝓝 (α,x+(β,0))) :=
    (ha.comp tendsto_fst).prodMk_nhds
      (hz.add ((hb.comp tendsto_fst).prodMk_nhds tendsto_const_nhds))
  let G := familyJet F p
  let Q : Set Jet := (univ ×ˢ χ.target) ×ˢ univ
  have hQ : IsOpen Q := (isOpen_univ.prod (isOpen_extChartAt_target p)).prod isOpen_univ
  have hxQ : (((α,x+(β,0)),χ (v x)),fderivWithin ℝ (χ ∘ v) closedStrip x) ∈ Q :=
    ⟨⟨mem_univ _,χ.map_source hp⟩,mem_univ _⟩
  let B := G (((α,x+(β,0)),χ (v x)),fderivWithin ℝ (χ ∘ v) closedStrip x)
  have ht := ((familyJet_continuous F hω p).continuousAt
    (hQ.mem_nhds hxQ)).tendsto.comp ((hpv.prodMk_nhds hmv).prodMk_nhds hmd)
  have hIncl : 𝓝[S ∩ openStrip] x ≤ 𝓝[T] x := by
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hxT.2)] with z hz hzU
    exact ⟨hz.1.1,hzU⟩
  have hInc := prod_mono_right (atTop : Filter ℕ) hIncl
  refine ⟨B, (ht.mono_left hInc).congr' ?_,?_⟩
  · have hOpen : ∀ᶠ q : ℕ × R2 in atTop ×ˢ 𝓝[S ∩ openStrip] x, q.2 ∈ openStrip :=
      tendsto_snd.eventually (Filter.mem_of_superset self_mem_nhdsWithin inter_subset_right)
    filter_upwards [hOpen, (hm.mono_left hInc).eventually
      ((isOpen_extChartAt_source p).mem_nhds hp)] with q hq hqχ
    have hN : closedStrip ∈ 𝓝 q.2 := Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
      (fun _ hz' ↦ Ioo_subset_Icc_self hz')
    change G (((a q.1,q.2+(b q.1,0)),χ (f q.1 q.2)),fderivWithin ℝ (χ ∘ f q.1) closedStrip q.2) =
      continuationLimitDensity (translated (F.data (a q.1)) (b q.1)) (f q.1) q.2
    rw [fderivWithin_of_mem_nhds hN]
    exact familyJet_agrees F p (translated_agrees _ _ _)
      (((hf q.1).contMDiffAt hN).mdifferentiableAt one_ne_zero) hqχ
  · intro hxO
    have hN : closedStrip ∈ 𝓝 x := Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hxO)
      (fun _ hz' ↦ Ioo_subset_Icc_self hz')
    dsimp only [B]
    rw [fderivWithin_of_mem_nhds hN]
    exact familyJet_agrees F p (hD x)
      ((hv.contMDiffAt (inter_mem hN (hV.mem_nhds hx.2))).mdifferentiableAt one_ne_zero) hp


end JainFirst.Unconditional.CompactRelativeLevels
