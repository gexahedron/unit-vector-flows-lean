module

public import JainFirst.Floer.CompactlySupportedPolygonSeeds
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars

/-! The normalized seed source is compactified by its actual smooth affine
embedding into the sphere. Compact support gives a smooth zero germ at infinity. -/

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The finite coordinate is the smooth real affine inclusion of the complex sphere. -/
theorem contMDiff_onePoint_complex_coe :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ ((↑) : ℂ → OnePoint ℂ) := by
  simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le le_top

/-- Extension by zero in the real affine chart of the compactified complex plane. -/
def compactifyComplexSeed (f : ℂ × M → F) (p : OnePoint ℂ × M) : F := by
  classical
  exact if p.1 ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source
    then f (OnePoint.affineChart p.1,p.2) else 0

omit [TopologicalSpace M] [NormedSpace ℝ F] in
@[simp] theorem compactifyComplexSeed_coe (f : ℂ × M → F) (z : ℂ) (x : M) :
    compactifyComplexSeed f ((z : OnePoint ℂ),x) = f (z,x) := by
  simp [compactifyComplexSeed]

/-- Compact support in the finite plane permits a globally smooth extension on
the actual product of the compactified source and the target manifold. -/
theorem compactifyComplexSeed_contMDiff (f : ℂ × M → F) (K : Set ℂ) (hK : IsCompact K)
    (hf : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,F) ∞ f)
    (hSupport : ∀ z ∉ K, ∀ x, f (z,x) = 0) :
    ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,F) ∞ (compactifyComplexSeed f) := by
  let A : OpenPartialHomeomorph (OnePoint ℂ) ℂ := OnePoint.affineChart
  have hA : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ A A.source := by
    simpa [A,OnePoint.chartAt_coe] using
      contMDiffOn_chart (I := 𝓘(ℝ,ℂ)) (n := (∞ : ℕ∞ω)) (x := ((0 : ℂ) : OnePoint ℂ))
  intro p
  by_cases hp : p.1 ∈ A.source
  · have hFac : ContMDiffAt (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,ℂ) ∞
        (fun q : OnePoint ℂ × M ↦ A q.1) p :=
      ((hA p.1 hp).contMDiffAt (A.open_source.mem_nhds hp)).comp p contMDiffAt_fst
    have hSmooth := hf.contMDiffAt.comp p (hFac.prodMk contMDiffAt_snd)
    refine hSmooth.congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (A.open_source.mem_nhds hp)] with q hq
    simp only [compactifyComplexSeed,show q.1 ∈ (OnePoint.affineChart :
      OpenPartialHomeomorph (OnePoint ℂ) ℂ).source from hq,ite_true,A,comp_apply]
  · have hClosed : IsClosed (((↑) : ℂ → OnePoint ℂ) '' K) :=
      (hK.image OnePoint.continuous_coe).isClosed
    have hp' : p.1 ∉ ((↑) : ℂ → OnePoint ℂ) '' K := by
      rintro ⟨z,_,hz⟩
      apply hp
      simp [← hz,A]
    have hNear : ∀ᶠ q : OnePoint ℂ × M in 𝓝 p,
        q.1 ∉ ((↑) : ℂ → OnePoint ℂ) '' K :=
      continuous_fst.continuousAt.preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds hp')
    have hZero : ContMDiffAt (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ,F) ∞ (fun _ : OnePoint ℂ × M ↦ (0 : F)) p :=
      contMDiffAt_const
    refine hZero.congr_of_eventuallyEq ?_
    filter_upwards [hNear] with q hq
    unfold compactifyComplexSeed
    split_ifs with hqA
    · have hOutside : A q.1 ∉ K := by
        intro h
        apply hq
        refine ⟨A q.1,h,?_⟩
        simpa only [A,OnePoint.affineChart_symm_apply] using A.left_inv hqA
      exact hSupport _ hOutside q.2
    · rfl

variable {E₀ H₀ M₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [MetricSpace M₀] [ChartedSpace H₀ M₀]

/-- Every whole supported physical Hamiltonian test is a readback of a smooth
covector on the compactified normalized source. -/
theorem exists_blockSeedHamiltonian_eq_compactified_covector
    {n : ℕ} (d : Floer.PolygonDomain n) (hn : 2 ≤ n)
    (K : ℂ → M₀ → ℂ →L[ℝ] ℝ)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I₀) 𝓘(ℝ) ∞ (fun p : ℂ × M₀ ↦ K p.1 p.2 v))
    (hSupport : ∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) :
    ∃ η : C^∞⟮𝓘(ℝ,ℂ).prod I₀, OnePoint ℂ × M₀; 𝓘(ℝ,ℂ →L[ℝ] ℝ), ℂ →L[ℝ] ℝ⟯,
      ∀ z ∈ d.surface, ∀ x, blockSeedHamiltonian n (fun ζ y ↦ η ((ζ : OnePoint ℂ),y)) d z x = K z x := by
  obtain ⟨η,hη,hηSupp,hEq⟩ :=
    exists_blockSeedHamiltonian_eq_compactlySupported_covector d hn K hK hSupport
  refine ⟨⟨compactifyComplexSeed (fun p : ℂ × M₀ ↦ η p.1 p.2),
      compactifyComplexSeed_contMDiff _ _ (isCompact_closedBall _ _) hη hηSupp⟩,?_⟩
  have hRead : (fun (ζ : ℂ) (y : M₀) ↦ compactifyComplexSeed (fun p : ℂ × M₀ ↦ η p.1 p.2)
      ((ζ : OnePoint ℂ),y)) = η := by funext ζ y; simp
  change ∀ z ∈ d.surface, ∀ x, blockSeedHamiltonian n
    (fun (ζ : ℂ) (y : M₀) ↦ compactifyComplexSeed (fun p : ℂ × M₀ ↦ η p.1 p.2)
      ((ζ : OnePoint ℂ),y)) d z x = K z x
  rw [hRead]
  exact hEq

end JainFirst.NativeInterface.V2

