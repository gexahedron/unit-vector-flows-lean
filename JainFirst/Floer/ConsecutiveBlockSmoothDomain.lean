module

public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.Floer.V4.Cards.NodesRescaling
public import JainFirst.NativeInterface.Data
import all JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.Floer.ConsecutiveBlockStructures
import all JainFirst.Floer.HarmonicPreparedBoundary
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.V3.Coherence

/-! Joint perturbation smoothness for the one selected block geometry. -/

public noncomputable section

open Bundle Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

local notation "D" => blockFloerGeometry P J hJ degree

set_option maxHeartbeats 1500000 in
theorem blockFloerGeometry_smoothDomainDependence : Floer.V3.SmoothDomainDependence (D) := by
  intro m n X d U hU hd
  rcases n with _ | n
  · have hUnary (a : Fin m → ℝ) : (D).polygonData (0 + 1) X (d a) = UnaryStrip.polygonData (P (X 0) (X 1)) (d a) :=
      blockFloerGeometry_unary P J hJ degree X (d a)
    simp only [hUnary]
    exact UnaryStrip.polygonData_family_smooth (P (X 0) (X 1)) hU hd
  · let hn : 2 ≤ n + 1 + 1 := by omega
    have hK := blockHamiltonianForm_family_smooth P X hU hd
    have hJs := blockStructure_family_smooth P X hJ hU hd
    refine ⟨(hK 1).congr ?_,(hK Complex.I).congr ?_,hJs.congr ?_,
      fun i ↦ (blockPolygonData_chart_family_contDiffOn P X hJ hn hU hd i).congr ?_⟩
    · intro p hp
      rw [← blockFloerGeometry_form (d p.1) hn P X J hJ degree hp.2 p.2.2]
      simp [PolygonData.hamiltonianForm_apply]
    · intro p hp
      rw [← blockFloerGeometry_form (d p.1) hn P X J hJ degree hp.2 p.2.2]
      simp [PolygonData.hamiltonianForm_apply]
    · intro p hp
      rw [blockFloerGeometry_structure (d p.1) hn P X J hJ degree hp.2]
    · intro q hq
      rw [blockFloerGeometry_chart (d q.1) hn P X J hJ degree i hq.2.2,blockPolygonData_chart]

theorem blockFloerGeometry_boundaryNodeConsistency :
    Floer.V3.BoundaryNodeConsistency (D) (Floer.V4.boundaryNodeData (D)) :=
  Floer.V4.boundaryNodeConsistency_of_smoothDomainDependence (D)
    (blockFloerGeometry_smoothDomainDependence P J hJ degree)

/-- The same geometry respects the common brane structure along every actual
labelled side when the ordered strip structures have those endpoint values. -/
theorem blockFloerGeometry_boundaryStructures
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J) :
    BoundaryStructures (D) (fun _ ↦ J) := by
  have hAt (a b : O) (t : ℝ) (ht : t = 0 ∨ t = 1) (x : M) :
      (P a b).complexStructure.tangentEndomorphism (t,x) = J.toEndomorphism x := by
    have h := congrArg (fun J' : SmoothAlmostComplexStructure I M ↦ J'.toEndomorphism x) (hP a b t ht)
    simpa only [UnaryStrip.freezeSmooth_endomorphism] using h
  have hZero (a b : O) (x : M) := hAt a b 0 (Or.inl rfl) x
  have hOne (a b : O) (x : M) := hAt a b 1 (Or.inr rfl) x
  refine ⟨by simpa only [blockFloerGeometry_pairData] using hZero,
    by simpa only [blockFloerGeometry_pairData] using hOne,?_⟩
  intro n X d i z hz
  rcases n with _ | n
  · rw [blockFloerGeometry_zero]
    exact (harmonicPreparedFloerGeometry_boundaryStructures P J hJ degree hZero hOne).2.2 0 X d i z hz
  · rcases n with _ | n
    · rw [blockFloerGeometry_unary]
      simpa only [ite_self] using UnaryStrip.polygonData_boundaryStructure (P (X 0) (X 1)) d J J
        (hZero (X 0) (X 1)) (hOne (X 0) (X 1)) i hz
    · let hn : 2 ≤ n + 1 + 1 := by omega
      have hzS := d.side_subset_surface i hz
      have hzB : z ∈ discBoundary := by
        obtain ⟨θ,_,rfl⟩ := hz
        exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I θ)
      rw [blockFloerGeometry_structure d hn P X J hJ degree hzS]
      exact blockStructure_boundary P X hJ hP d hzS hzB

end JainFirst.NativeInterface.V2
