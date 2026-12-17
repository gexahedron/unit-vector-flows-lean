module

public import JainFirst.Floer.AffinePreparedPairStructures
public import JainFirst.Floer.CenteredCayleyTime
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Smooth dependence of the actual affine time and prepared structure on moving components. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.UnaryStrip Floer.CayleyEnds

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {d : A → Domain n} {z : A → ℂ} {u : A}

/-- The affine logarithmic strip time is smooth jointly in the moving marks and source point. -/
theorem affineNeckTime_contDiffAt_comp (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) u)
    (hz : ContDiffAt ℝ ∞ z u) (hS : z u ∈ (d u).surface) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun a ↦ affineNeckTime (d a) i (z a)) u := by
  let F (a : A) := (finiteCoordinate (d a) i, (outputFrame (d a)).toFun (z a))
  have hF : ContDiffAt ℝ ∞ F u := (contDiffAt_finiteCoordinate hd i).prodMk (contDiffAt_outputFrame_map hd hz)
  obtain ⟨hD,h1⟩ := DomainTree.outputFrame_on_surface hS
  have h0 : halfPlaneCoordinate ((outputFrame (d u)).toFun (z u)) - (finiteCoordinate (d u) i : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark (d u) hS i)
  have hc := (centeredTime_joint_contDiffAt (finiteCoordinate (d u) i) hD h1 h0).comp u hF
  simp only [affineNeckTime_coordinate]
  exact hc

/-- Joint smoothness also holds for the source differential of the same strip time. -/
theorem affineNeckTime_differential_contDiffAt_comp (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) u)
    (hz : ContDiffAt ℝ ∞ z u) (hS : z u ∈ (d u).surface) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun a ↦ fderiv ℝ (affineNeckTime (d a) i) (z a)) u := by
  let f (a : A) (w : ℂ) := affineNeckTime (d a) i w
  have hAngle : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).angle) (u,z u) :=
    ContDiffAt.comp (u,z u) (g := fun a : A ↦ (d a).angle) (f := Prod.fst) hd contDiffAt_fst
  have hf : ContDiffAt ℝ ∞ (uncurry f) (u,z u) :=
    affineNeckTime_contDiffAt_comp (d := fun q : A × ℂ ↦ d q.1) (z := Prod.snd) hAngle contDiffAt_snd hS i
  exact ContDiffAt.fderiv (f := f) hf hz (by simp)

namespace AffineEndRadii

variable {hn : 1 ≤ n} (R : ∀ a, AffineEndRadii (d a) hn)

private theorem cap_contDiffAt_comp (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) u)
    (hR : ∀ i, ContDiffAt ℝ ∞ (fun a ↦ (R a).input i) u) (hz : ContDiffAt ℝ ∞ z u)
    (hS : z u ∈ (d u).surface) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun a ↦ (R a).cap i (z a)) u := by
  have hQ := (contDiffAt_outputHalfPlaneCoordinate hd hz hS).sub
    (Complex.ofRealCLM.contDiff.contDiffAt.comp u (contDiffAt_finiteCoordinate hd i))
  exact capBump.contDiffAt.comp u (((hR i).inv (ne_of_gt ((R u).input_pos i))).smul hQ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The prepared compatible structures are jointly smooth in the moving original domain,
its actual radii, the source point, and the target manifold point. -/
theorem preparedStructure_family_contMDiffAt
    (P : Fin (n + 1) → StripData form) (h₀ : form.Compatible J₀) {p : A × M}
    (hd : ContDiffAt ℝ ∞ (fun a ↦ (d a).angle) p.1)
    (hR : ∀ i, ContDiffAt ℝ ∞ (fun a ↦ (R a).input i) p.1)
    (hz : ContDiffAt ℝ ∞ z p.1) (hS : z p.1 ∈ (d p.1).surface) :
    ContMDiffAt (𝓘(ℝ, A).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : A × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        q.2 (((R q.1).preparedStructure P h₀ (z q.1)).toEndomorphism q.2)) p := by
  simp only [preparedStructure]
  refine compatibleStructureBlend_contMDiffAt h₀
    (fun i (q : A × M) ↦ pairAt (d := d q.1) (hn := hn) P i (z q.1))
    (fun i _ ↦ freeze_compatible (P i) _)
    (fun i q ↦ (R q.1).structureWeight i (z q.1))
    (fun i q ↦ (R q.1).structureWeight_nonneg i (z q.1))
    (fun q ↦ (R q.1).structureWeight_sum (z q.1)) contMDiffAt_snd (fun i ↦ ?_) (fun i ↦ ?_)
  · have hw : ContDiffAt ℝ ∞ (fun a ↦ (R a).structureWeight i (z a)) p.1 := by
      cases i using Fin.cases with
      | zero =>
          simp only [structureWeight, Fin.cases_zero]
          exact contDiffAt_const.sub (ContDiffAt.sum fun j _ ↦ cap_contDiffAt_comp R hd hR hz hS j)
      | succ i =>
          exact cap_contDiffAt_comp R hd hR hz hS i
    exact hw.contMDiffAt.comp p contMDiffAt_fst
  · let T := fun a ↦ affineNeckTime (d a) (endReference hn i) (z a)
    have ht : ContMDiffAt (𝓘(ℝ, A).prod I) 𝓘(ℝ) ∞ (fun q : A × M ↦ T q.1) p :=
      (affineNeckTime_contDiffAt_comp hd hz hS _).contMDiffAt.comp p contMDiffAt_fst
    simpa only [pairAt, freezeSmooth_endomorphism, Function.comp_def, T] using
      ((P i).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p (ht.prodMk contMDiffAt_snd))

end AffineEndRadii
end JainFirst.NativeInterface.V2.MarkedAffineSplice

