module

public import JainFirst.NativeInterface.PolygonTransportedWeakCRClosed

/-! The weak equation on the punctured closed polygon restricts to the
ordinary open disc with the same coefficients and genuine first jet. -/

public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

theorem isWeakCauchyRiemannOn_polygon_openDisc {n : ℕ} {d : Domain n}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {p : ℝ≥0∞}
    {J : ℂ → V → V →L[ℝ] V} {η : ℂ → V → V} {u : ℂ → V}
    (h : IsWeakCauchyRiemannOn p d.surface J η u) :
    IsWeakCauchyRiemannOn p Floer.openDisc J η u := by
  obtain ⟨hc,hm,D,hD,hmD,hEq⟩ := isWeakCauchyRiemannOn_iff.mp h
  have hi := interior_polygonSurface d
  have hSub := DiscBoundaryExpansion.openDisc_subset_surface d
  have he : TopologicalSpace.Opens.interior d.surface = ⟨Floer.openDisc,isOpen_ball⟩ :=
    TopologicalSpace.Opens.ext_iff.2 hi
  rw [he] at hD
  rw [hi] at hEq
  refine isWeakCauchyRiemannOn_iff_of_isOpen.2 ⟨hc.mono hSub,?_,D,hD,?_,hEq⟩
  · exact memLpLoc_iff.2 fun K hK hCompact ↦ memLpLoc_iff.1 hm K (hK.trans hSub) hCompact
  · exact memLpLoc_iff.2 fun K hK hCompact ↦ memLpLoc_iff.1 hmD K (hK.trans hSub) hCompact

end JainFirst.NativeInterface
