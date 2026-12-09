module

public import JainFirst.Floer.SecondInputSewingAdapter
public import JainFirst.NativeInterface.V2.CommonOutputSewingPatch
import all JainFirst.Floer.SecondInputHamiltonianModel

/-! The frozen perturbation condition for the actual common-source second sewing. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The repaired second-input patch satisfies the literal frozen sewing condition
when the ambient geometry assigns the constructed parent and triangle data. -/
theorem secondInputSewingCompatible_of_data (G : Geometry (form := form) L)
    (P : O → O → StripData form) (X Y : Fin 3 → O)
    (hleft : X 1 = Y 0) (hright : X 2 = Y 2) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (i : Fin 2)
    (hT : G.polygonData 2 (![X, Y] i) normalizedTriangle = twoInputTrianglePolygonData P (![X, Y] i) J hJ)
    (hQ : ∀ u (hu : SewingPositive u),
      G.polygonData 3 (secondInputParentLabels X Y)
        (secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
          (secondInputSewingRadius_lt u)).val =
        secondInputParentPolygonData P (secondInputParentLabels X Y) J hJ (secondInputSewingRadius u)
          (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu)) :
    SewingCompatible G (secondInputSewingPatch X Y i) := by
  refine secondInputSewingCompatible_of_commonSource_data G P X Y hleft hright J hJ i
    (secondInputSewingPatch X Y i) secondInputSewingRadius secondInputSewingRadius_pos
    (fun u _ ↦ secondInputSewingRadius_lt u) secondInputSewingRadius_dilation
    (by rw [secondInputSewingPatch_parentLabels, secondInputParentLabels])
    (secondInputSewingPatch_componentLabels X Y i) (secondInputSewingPatch_componentDomain X Y i)
    (fun u hu ↦ secondInputSewingPatch_parentDomain_of_positive X Y i u hu)
    (fun _ hw ↦ secondInputSewingPatch_region_surface X Y i hw)
    (fun u z hz hu ↦ (secondInputSewingPatch_region_iff X Y i u hu z).mp hz)
    (fun u hu ↦ secondInputSewingPatch_eq_componentGauge X Y i u hu)
    (secondInputSewingPatch_thin_subset_region X Y i) hT hQ

end JainFirst.NativeInterface.V2.CommonOutputSewing
