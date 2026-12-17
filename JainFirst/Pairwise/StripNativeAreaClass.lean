module

public import JainFirst.Pairwise.StripNativeCappedClass
public import JainFirst.Pairwise.StripFullWindowArea

/-!
# Hamiltonian energy is the area of the native labelled class

Actual radial-cap representatives identify the full-window area limit with
symplectic area evaluated on the native integral polygon class. Together with
the full-window Hamiltonian identity, this gives the exact energy correction.
The theorem uses only finite energy, the native continuous compactification,
and centred symplectic charts with linear boundary labels at the constant ends.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M V F H' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace H' (nativeTwoLabels L₀ L₁ j)]
  [∀ j, IsManifold I' ∞ (nativeTwoLabels L₀ L₁ j)]
  [∀ j, SigmaCompactSpace (nativeTwoLabels L₀ L₁ j)]
  {input output : HamiltonianChord D L₀ L₁}

/-- Symplectic area on the actual native integral class, retaining both boundary
labels through the canonical bijective reindexing. -/
@[expose]
def nativeClassArea (hclosed : mextDeriv form.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) →ₗ[ℤ] ℝ :=
  (PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed hSmooth hVan).comp
    (nativeClassUnrelabel L₀ L₁).hom

/-- The native labelled polygon class has symplectic area equal to geometric
energy minus the Hamiltonian end correction. Neither a cap-class equality nor
an area-limit identity is a premise: both are constructed from the actual strip. -/
theorem Strip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian
    (u : Strip D input output) (hω : form.IsNondegenerate)
    (hclosed : mextDeriv form.val = 0)
    (hL : ∀ j, IsSmoothEmbedding I' I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0)
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus)
    {QMinus₀ QMinus₁ QPlus₀ QPlus₁ : Submodule ℝ V}
    (hMinus₀ : ψMinus.toOpenPartialHomeomorph.IsImage L₀ QMinus₀)
    (hMinus₁ : ψMinus.toOpenPartialHomeomorph.IsImage L₁ QMinus₁)
    (hPlus₀ : ψPlus.toOpenPartialHomeomorph.IsImage L₀ QPlus₀)
    (hPlus₁ : ψPlus.toOpenPartialHomeomorph.IsImage L₁ QPlus₁)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
        u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
  obtain ⟨a, b, W, ha, hb, _, _, hclass, hcap⟩ :=
    u.exists_capped_representatives hω hL ψMinus ψPlus hxMinus hxPlus
      hcentreMinus hcentrePlus hendMinus hendPlus hMinus₀ hMinus₁ hPlus₀ hPlus₁
      hformMinus hformPlus
  have harea (n : ℕ) :
      PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
        (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
          ∫ z in unitSquare, planeAreaDensity form.val (W n).map z := by
    rw [← hclass n]
    exact areaEvaluation_polygonClass_eq_setIntegral form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (W n).toLabelledSquare
      (W n).isOpen_domain (W n).unitSquare_subset (W n).contMDiffOn_map (W n).apply_eq
      (W n).isOpen_bottomDomain (W n).Icc_subset_bottomDomain
      (W n).contMDiffOn_bottomCurve (W n).bottomCurve_eq
      (W n).isOpen_topDomain (W n).Icc_subset_topDomain
      (W n).contMDiffOn_topCurve (W n).topCurve_eq
  have hlim := hcap.add (u.tendsto_integral_symplecticArea_full_windows hω ha hb)
  simp only [zero_add] at hlim
  have hconstant : Tendsto (fun _ : ℕ ↦
      PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
        (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass))
      atTop (𝓝 (u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral))) := by
    apply hlim.congr
    intro n
    rw [sub_add_cancel, harea n]
  exact tendsto_nhds_unique tendsto_const_nhds hconstant

end JainFirst.Floer
