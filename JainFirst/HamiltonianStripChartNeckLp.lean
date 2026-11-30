module

public import JainFirst.HamiltonianStripChartEnergy
public import JainFirst.TransverseNeckLpControl
import all JainFirst.Floer.Strip

/-! On each actual simultaneous chart the whole unweighted long-neck
jet is controlled by its original geometric Floer mass. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open NativeCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} (P : StripData form) {L₀ L₁ : Set M}

local notation "Point" => (ℝ × ℝ)

/-- One integral estimate on the whole charted neck is uniform in the
longitudinal cuts. Its right-hand side is the native geometric energy
of the original, Hamiltonian-perturbed map. -/
theorem exists_hamiltonianStrip_chart_neck_rawL4_le
    (hω : form.IsSymplectic) (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    {K : Set V} (hK : IsCompact K) (hKψ : K ⊆ ψ.target)
    {B₀ B₁ : Submodule ℝ V} (hB : Disjoint B₀ B₁)
    (hL : ψ.toOpenPartialHomeomorph.IsImage L₀ B₀)
    (hU : ψ.toOpenPartialHomeomorph.IsImage (chordFlow P 0 1 ⁻¹' L₁) B₁)
    (G : ℝ) :
    ∃ C > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : Strip P input output) (a b : ℝ), a < b →
      let Q := transverseNeckRectangle a b
      let v := stripMap (chordFlowStraightenedStrip hω u).map
      let w := ψ ∘ v
      MapsTo v Q ψ.source → MapsTo w Q K →
      (∀ z ∈ Q, ‖fderivWithin ℝ w Q z‖ ≤ G) →
      (∫ z in Q, (‖w z‖^4+‖fderivWithin ℝ w Q z‖^4)) ≤ C * ∫ z in Q, stripDensity P u.map z := by
  obtain ⟨D,hD,hEnergy⟩ := exists_hamiltonianStrip_chart_energySq_le (L₀ := L₀) (L₁ := L₁) P hω ψ hK hKψ
  obtain ⟨A,hA⟩ := hK.isBounded.exists_norm_le
  obtain ⟨C,hC,hLp⟩ := exists_transverse_neck_rawL4_integral_le hB
  let A₀ := max A 0
  let B := max G 0
  let K₀ := (C*A₀^2+B^2)
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨D*K₀+1,by positivity,?_⟩
  intro i o u a b hab
  dsimp only
  let Q := transverseNeckRectangle a b
  let u' := chordFlowStraightenedStrip hω u
  let v := stripMap u'.map
  let w := ψ ∘ v
  intro hMap hKmap hGrad
  have hS : Q ⊆ closedStrip := fun _ hz ↦ hz.2
  have hSmooth : ContDiffOn ℝ 1 w Q := ((ψ.contMDiffOn.comp (u'.smooth.mono hS) hMap).contDiffOn).of_le (by simp)
  have hAtLo (s : ℝ) (hs : s ∈ Icc a b) : w (s,0) ∈ B₀ := by
    have hz : (s,0) ∈ Q := ⟨hs, by norm_num⟩
    apply (hL.apply_mem_iff (hMap hz)).2
    change u'.map (stripParameter s,chordParameter 0) ∈ L₀
    rw [show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩]
    exact u'.atLower _
  have hAtHi (s : ℝ) (hs : s ∈ Icc a b) : w (s,1) ∈ B₁ := by
    have hz : (s,1) ∈ Q := ⟨hs, by norm_num⟩
    apply (hU.apply_mem_iff (hMap hz)).2
    change u'.map (stripParameter s,chordParameter 1) ∈ chordFlow P 0 1 ⁻¹' L₁
    rw [show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one ⟨zero_le_one,le_rfl⟩]
    exact u'.atUpper _
  have hBdd (z : Point) (hz : z ∈ Q) : ‖w z‖ ≤ A₀ ∧ ‖fderivWithin ℝ w Q z‖ ≤ B :=
    ⟨(hA _ (hKmap hz)).trans (le_max_left _ _),(hGrad z hz).trans (le_max_left _ _)⟩
  have hI := hLp w a b A₀ B hab (le_max_right _ _) (le_max_right _ _) hSmooth hAtLo hAtHi hBdd
  obtain ⟨_,hJ⟩ := hEnergy u a b hMap hKmap
  have hE : 0 ≤ ∫ z in Q, stripDensity P u.map z :=
    nonneg_of_mul_nonneg_right ((integral_nonneg fun _ ↦ sq_nonneg _).trans hJ) hD
  refine hI.trans ((mul_le_mul_of_nonneg_left hJ hK₀).trans ?_)
  calc
    K₀*(D*(∫ z in Q, stripDensity P u.map z)) = (D*K₀)*(∫ z in Q, stripDensity P u.map z) := by ring
    _ ≤ (D*K₀+1)*(∫ z in Q, stripDensity P u.map z) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hE

end JainFirst.Floer.V4
