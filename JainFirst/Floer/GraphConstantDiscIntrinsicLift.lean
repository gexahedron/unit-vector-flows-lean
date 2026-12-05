module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Intrinsic evaluation through the original smooth brane embedding

An actual smooth boundary evaluation lifts through the original embedding.
Its literal extended-chart derivative is onto on the same operator kernel
when an equal-dimensional ambient-coordinate readout is onto there. The
lift and its differentiability are constructed, rather than assumed.
-/

public noncomputable section

open Filter Function Manifold Module Set
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {X Y E F R H H' M N : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- An onto coordinate readout on the retained kernel gives the actual
intrinsic marked evaluation derivative on that identical kernel. -/
theorem exists_graphConstantDiscIntrinsicLift_of_readout
    (embed : N → M) (hembed : IsSmoothEmbedding I' I ∞ embed) (p₀ : N)
    {U : Set X} (hU : IsOpen U) (h0 : (0 : X) ∈ U)
    (m : X → M) (hm : ContMDiffOn 𝓘(ℝ, X) I ∞ m U)
    (hlevel : MapsTo m U (range embed)) (hcentre : embed p₀ = m 0)
    (read : M → R) (hread : ContMDiffAt I 𝓘(ℝ, R) ∞ read (m 0))
    (A : X →L[ℝ] Y) (Q : X →L[ℝ] R)
    (hQ : HasFDerivAt (read ∘ m) Q 0)
    (honto : ∀ a : R, ∃ x : X, A x = 0 ∧ Q x = a)
    (hdim : finrank ℝ F = finrank ℝ R) :
    ∃ (U' : Set X) (eval : X → F),
      IsOpen U' ∧ 0 ∈ U' ∧ U' ⊆ U ∧ eval 0 = 0 ∧
      (∀ x ∈ U', ∃ z : N, embed z = m x ∧
        z ∈ (extChartAt I' p₀).source ∧
        eval x = extChartAt I' p₀ z - extChartAt I' p₀ p₀) ∧
      HasFDerivAt eval (fderiv ℝ eval 0) 0 ∧
      ∀ a : F, ∃ x : X, A x = 0 ∧ fderiv ℝ eval 0 x = a := by
  classical
  let : Nonempty N := ⟨p₀⟩
  let f : X → N := invFun embed ∘ m
  let χ := extChartAt I' p₀
  have hfval : EqOn (embed ∘ f) m U := fun x hx ↦ invFun_eq (hlevel hx)
  have hf0 : f 0 = p₀ := hembed.isEmbedding.injective ((hfval h0).trans hcentre.symm)
  have hfcomp : ContMDiffOn 𝓘(ℝ, X) I ∞ (embed ∘ f) U := hm.congr hfval
  have hfc : ContinuousOn f U :=
    hembed.isEmbedding.isInducing.continuousOn_iff.2 hfcomp.continuousOn
  have hfs : ContMDiffAt 𝓘(ℝ, X) I' ∞ f 0 :=
    (ContMDiffAt.iff_comp_isImmersionAt (hembed.isImmersion.isImmersionAt (f 0))).2
      ⟨hfc.continuousAt (hU.mem_nhds h0),
        (hfcomp 0 h0).contMDiffAt (hU.mem_nhds h0)⟩
  let U' := U ∩ f ⁻¹' χ.source
  have hU' : IsOpen U' := hfc.isOpen_inter_preimage hU (isOpen_extChartAt_source p₀)
  have h0' : (0 : X) ∈ U' := ⟨h0, by
    change f 0 ∈ (extChartAt I' p₀).source
    rw [hf0]
    exact mem_extChartAt_source p₀⟩
  let eval (x : X) : F := χ (f x) - χ p₀
  have heval0 : eval 0 = 0 := by
    change χ (f 0) - χ p₀ = 0
    rw [hf0, sub_self]
  have hχ : ContMDiffAt I' 𝓘(ℝ, F) ∞ χ (f 0) := by
    rw [hf0]
    exact contMDiffAt_extChartAt
  have heval : ContDiffAt ℝ ∞ eval 0 :=
    (contMDiffAt_iff_contDiffAt.1 (hχ.comp 0 hfs)).sub contDiffAt_const
  let B (r : F) : R := read (embed (χ.symm (r + χ p₀)))
  have hχinv : ContMDiffAt 𝓘(ℝ, F) I' ∞ χ.symm (χ p₀) :=
    (contMDiffWithinAt_extChartAt_symm_target_self p₀).contMDiffAt
      (extChartAt_target_mem_nhds p₀)
  have hadd : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fun r : F ↦ r + χ p₀) 0 :=
    (contDiffAt_id.add contDiffAt_const).contMDiffAt
  have hback : ContMDiffAt 𝓘(ℝ, F) I' ∞ (fun r : F ↦ χ.symm (r + χ p₀)) 0 := by
    apply ContMDiffAt.comp 0 _ hadd
    rwa [zero_add]
  have hemb : ContMDiffAt I' I ∞ embed (χ.symm ((0 : F) + χ p₀)) :=
    hembed.contMDiff.contMDiffAt
  have hr : ContMDiffAt I 𝓘(ℝ, R) ∞ read (embed (χ.symm ((0 : F) + χ p₀))) := by
    rw [zero_add, χ.left_inv (mem_extChartAt_source p₀), hcentre]
    exact hread
  have hB : ContDiffAt ℝ ∞ B 0 :=
    contMDiffAt_iff_contDiffAt.1 (hr.comp 0 (hemb.comp 0 hback))
  have hequal : (B ∘ eval) =ᶠ[𝓝 (0 : X)] (read ∘ m) := by
    filter_upwards [hU'.mem_nhds h0'] with x hx
    change read (embed (χ.symm ((χ (f x) - χ p₀) + χ p₀))) = read (m x)
    rw [sub_add_cancel, χ.left_inv hx.2, show embed (f x) = m x from hfval hx.1]
  let D := fderiv ℝ eval 0
  let L := fderiv ℝ B 0
  have hD : HasFDerivAt eval D 0 := (heval.differentiableAt (by simp)).hasFDerivAt
  have hL : HasFDerivAt B L (eval 0) := by
    rw [heval0]
    exact (hB.differentiableAt (by simp)).hasFDerivAt
  have hfactor : L.comp D = Q :=
    (hL.comp 0 hD).unique (hQ.congr_of_eventuallyEq hequal)
  have hfactor_apply (x : X) : L (D x) = Q x := DFunLike.congr_fun hfactor x
  have hLonto : Surjective L := by
    intro b
    obtain ⟨x, _, hx⟩ := honto b
    exact ⟨D x, (hfactor_apply x).trans hx⟩
  have hLinj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hLonto
  refine ⟨U', eval, hU', h0', inter_subset_left, heval0, ?_, hD, ?_⟩
  · intro x hx
    exact ⟨f x, hfval hx.1, hx.2, rfl⟩
  · intro b
    obtain ⟨x, hx, hr⟩ := honto (L b)
    exact ⟨x, hx, hLinj ((hfactor_apply x).trans hr)⟩

end JainFirst.NativeInterface.V2
