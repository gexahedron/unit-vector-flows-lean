module

public import JainFirst.Floer.TwoInputFloerGeometry
public import JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.Floer.V4.TwoInputStableConsistency
import JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.Floer.V4.TriangleSewingConsistency
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.Disc

/-! The selected triangle data satisfy the same-arity stable coherence clauses. -/

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

set_option backward.isDefEq.respectTransparency false

/-- The selected unary polygons have the actual strip-end equivariance
required by V4. -/
theorem twoInputFloerGeometry_stripEndGermEquivariance
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form) :
    StripEndGermEquivariance (twoInputFloerGeometry P J hJ degree interior) := by
  apply stripEndGermEquivariance_of_unaryEndCharts
  intro X d i
  change ((UnaryStrip.polygonData (P (X 0) (X 1)) d).endChart i).toFun = _
  rw [UnaryStrip.polygonData_endChart]

/-- The chosen actual triangle data give V4 consistency for any sequence of
marked representatives and any actual triangle rescaling. -/
theorem twoInputFloerGeometry_triangleInteriorConsistency
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X Y : Fin 3 → O) (ds : ℕ → PolygonDomain 2) (d : PolygonDomain 2)
    (φ : ℕ → DiscAutomorphism) (π : Fin 3 → Fin 3) (hφ : ComponentLimit X Y ds d φ π) :
    StableComponentConvergence (twoInputFloerGeometry P J hJ degree interior) X Y ds d φ π := by
  have hXY := componentLimit_same_arity_labels_eq (by decide : 1 ≤ 1) X Y ds d φ π hφ
  have hπ := componentLimit_same_arity_cluster_eq_id X Y ds d φ π hφ
  subst Y
  subst π
  let D := twoInputFloerGeometry P J hJ degree interior
  let T := twoInputTrianglePolygonData P X J hJ
  let f := triangleNormalizer d
  let g (k : ℕ) := triangleNormalizer (ds k)
  let ψ (k : ℕ) := f.trans (g k).symm
  have hD (e : PolygonDomain 2) : D.polygonData 2 X e = preparedTriangleRepresentative T e :=
    twoInputFloerGeometry_triangle P J hJ degree interior X e
  have hψ : ComponentLimit X X ds d ψ id := by
    refine ⟨surjective_id,rfl,?_,?_⟩
    · intro i
      refine tendsto_const_nhds.congr fun k ↦ ?_
      change d.puncture i = f.invFun ((g k).toFun ((ds k).puncture i))
      rw [show (g k).toFun ((ds k).puncture i) = normalizedTriangle.puncture i from
        triangleNormalizer_puncture (ds k) i]
      exact (triangleNormalizer_inv_puncture d i).symm
    · intro i z hz
      refine Eventually.of_forall fun k ↦ ⟨i, ?_, rfl⟩
      change (g k).invFun (f.toFun z) ∈ (ds k).side i
      rw [← triangleNormalizer_inv_image_side (ds k) i]
      exact mem_image_of_mem _ (triangleNormalizer_image_side d i ▸ mem_image_of_mem _ hz)
  constructor
  · refine inheritedEndConsistency_of_canonical_charts (by decide : 1 ≤ 1)
      D X X ds d ψ φ id hψ hφ ?_
    intro i _ _
    refine Eventually.of_forall fun k p hp ↦ ?_
    have hk := preparedTriangleRepresentative_chart T (ds k) i hp
    have hd := preparedTriangleRepresentative_chart T d i hp
    let c := (preparedTriangleRepresentative T (ds k)).endChart i
    have hc : c.toFun p ∈ closedDisc := (c.mapsTo_surface hp).1
    rw [hD (ds k), hD d]
    change c.toFun p = (g k).invFun (f.toFun (((preparedTriangleRepresentative T d).endChart i).toFun p))
    rw [hd, ← hk]
    exact ((g k).inverse.1 hc).symm
  · intro x₀ K hK hKS r
    constructor
    · intro v _
      refine componentHamiltonian_tendsto_of_compact_agreement (by decide : 1 ≤ 1)
        D X X ds d ψ φ id hψ hφ ?_ x₀ K hK hKS r v
      intro F _ hFS
      refine Eventually.of_forall fun k z hz x w ↦ ?_
      have hzs : z ∈ closedDisc := (hFS hz).1
      have hcomp : EqOn ((g k).toFun ∘ (ψ k).toFun) f.toFun closedDisc :=
        fun q hq ↦ (g k).inverse.2 (f.mapsTo_closed hq)
      have hdiff := (ψ k).fderivWithin_closedDisc_comp (g k) hzs
      rw [fderivWithin_congr' hcomp hzs] at hdiff
      have hv := congrArg (fun H : ℂ →L[ℝ] ℂ ↦ H w) hdiff
      rw [ContinuousLinearMap.comp_apply] at hv
      rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hD (ds k), hD d,
        preparedTriangleRepresentative_form T (ds k) ((ψ k).mapsTo_closed hzs),
        preparedTriangleRepresentative_form T d hzs, show (g k).toFun ((ψ k).toFun z) = _ from hcomp hzs,
        ← hv]
    · have hTJ := twoInputTrianglePolygonData_complexStructure P X J hJ
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      refine Eventually.of_forall fun k p _ ↦ ?_
      have he : componentStructure D X (ds k) (φ k) x₀ =
          componentStructure D X d DiscAutomorphism.refl x₀ := by
        funext q
        simp only [componentStructure, hD (ds k), hD d,
          preparedTriangleRepresentative_structure T J hTJ]
      rwa [he, dist_self]

end JainFirst.Floer.V4
