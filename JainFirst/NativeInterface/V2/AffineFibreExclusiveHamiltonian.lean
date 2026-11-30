module

public import JainFirst.NativeInterface.V2.AffineFibreExclusiveEnds
public import JainFirst.NativeInterface.V2.AffineFibreHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineFibreHamiltonianGluing
import all JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.Floer.UnaryStripPerturbations

/-! Exact pullback of the prescribed time-dependent Hamiltonian on an inherited chart. -/

open Function Metric Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {F H M O : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)} {A : AffineContraction T hT keep}
  {C : AffineCutFamily A} {w : Fin (A.contraction.tree.edges + 1)} {j : Fin (A.contraction.tree.arity w + 1)}

/-- The covector on a cut collar recovers the original prescribed time and ordered brane pair. -/
theorem AffineFibreEnd.hamiltonianForm_eq_prescribed (B : AffineFibreEnd C w j)
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (pair : O × O → (ℝ × M) → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hChart : B.sourceChart = ((D B.vertex).endChart B.index).deepen r hr)
    (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (hK : ∀ z ∈ C.region B.vertex, ∀ x v,
      K ((A.gauge B.vertex).toFun z) x (fderivWithin ℝ (A.gauge B.vertex).toFun closedDisc z v) =
        (D B.vertex).hamiltonianForm z x v)
    (hD : let S := endHalfStrip (decide (B.index = 0))
      let G := (D B.vertex).endChart B.index
      ∀ q ∈ S, ∀ x v, (D B.vertex).hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun S q v) =
        v.2 * pair (T.punctureLabels B.vertex B.index) (q.2, x)) :
    let S := endHalfStrip (decide (j = 0))
    ∀ q ∈ S, ∀ x v, K (B.chart.toFun q) x (fderivWithin ℝ B.chart.toFun S q v) =
      v.2 * pair (A.contraction.tree.punctureLabels w j) (q.2, x) := by
  let out := decide (B.index = 0)
  let S := endHalfStrip out
  let f := B.sourceChart.toFun
  let g := A.gauge B.vertex
  have hout : out = decide (j = 0) := decide_eq_decide.mpr B.direction
  dsimp only
  intro q hq x v
  have hqS : q ∈ S := by
    change q ∈ endHalfStrip out
    rwa [hout]
  have hf : MapsTo f S closedDisc := fun _ h ↦ (B.sourceChart.mapsTo_surface h).1
  have hd := ((g.differentiableWithinAt_closedDisc (hf hqS)).hasFDerivWithinAt.comp q
    ((B.sourceChart.smooth q hqS).differentiableWithinAt (by simp)).hasFDerivWithinAt hf).fderivWithin
      (UnaryStrip.uniqueDiffOn_endHalfStrip out q hqS)
  have hfun : B.chart.toFun = g.toFun ∘ f := funext B.chart_apply
  change K (B.chart.toFun q) x (fderivWithin ℝ B.chart.toFun (endHalfStrip (decide (j = 0))) q v) = _
  rw [← hout, hfun, hd]
  change K (g.toFun (f q)) x (fderivWithin ℝ g.toFun closedDisc (f q) (fderivWithin ℝ f S q v)) = _
  rw [hK (f q) (B.source_in_cut hqS)]
  dsimp only [f]
  rw [hChart, StripLikeEnd.deepen_apply, StripLikeEnd.deepen_fderivWithin _ r hr hqS, ← B.labels]
  have ht := hD _ (StripLikeEnd.lengthShift_mem hr hqS) x v
  rwa [StripLikeEnd.lengthShift_snd] at ht

/-- An actual covector that pulls back on the cuts inherits all surviving end profiles. -/
theorem AffineCutFamily.exists_prescribedCollars_of_pullback (C : AffineCutFamily A)
    (hI : C.ExclusiveInputGerms) (hO : C.ExclusiveOutputGerms) (w : Fin (A.contraction.tree.edges + 1))
    (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (pair : O × O → (ℝ × M) → ℝ) (K : ℂ → M → ℂ →L[ℝ] ℝ)
    (hK : ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val → ∀ x v₀,
      K ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z v₀) =
        (D v.val).hamiltonianForm z x v₀)
    (hD : ∀ v i, let S := endHalfStrip (decide (i = 0))
      let G := (D v).endChart i
      ∀ q ∈ S, ∀ x v₀, (D v).hamiltonianForm (G.toFun q) x (fderivWithin ℝ G.toFun S q v₀) =
        v₀.2 * pair (T.punctureLabels v i) (q.2, x)) :
    ∃ B : ∀ j, AffineFibreEnd C w j,
      (Pairwise fun i j ↦ Disjoint ((B i).chart.toFun '' endHalfStrip (decide (i = 0)))
        ((B j).chart.toFun '' endHalfStrip (decide (j = 0)))) ∧
      ∀ j,
        let U := endHalfStrip (decide (j = 0))
        (⟨(B j).vertex, (B j).index⟩ : Σ v : Fin (T.edges + 1), Fin (T.arity v + 1)) =
          A.originalPuncture w j ∧
        ((B j).chart.toFun '' U ⊆ C.exclusiveImage (B j).vertex) ∧
        ∀ q ∈ U, ∀ x v₀, K ((B j).chart.toFun q) x (fderivWithin ℝ (B j).chart.toFun U q v₀) =
          v₀.2 * pair (A.contraction.tree.punctureLabels w j) (q.2, x) := by
  choose B r hr hB using fun j ↦ exists_exclusivePrescribedEnd C (fun v ↦ (D v).endChart) hI hO w j
  refine ⟨B, AffineFibreEnd.pairwise_chart_images B, ?_⟩
  intro j
  refine ⟨(hB j).1, (hB j).2.2, ?_⟩
  exact (B j).hamiltonianForm_eq_prescribed D pair (r j) (hr j) (hB j).2.1 K
    (hK ⟨(B j).vertex, (B j).fibre⟩) (hD (B j).vertex (B j).index)

/-- Assemble Hamiltonian covectors on any actual affine cut family with matching thin overlaps. -/
theorem AffineCutFamily.hamiltonianForm_exists (C : AffineCutFamily A) (hC : C.OpenRegions)
    (w : Fin (A.contraction.tree.edges + 1)) (D : (v : Fin (T.edges + 1)) → PolygonData (T.domain v) form)
    (hmatch : ∀ (u v : {v // A.contraction.vertex v = w}), u.val ≠ v.val → ∀ z : ℂ,
      let f := (A.gauge u.val).trans (A.gauge v.val).symm
      z ∈ C.thin u.val → f.toFun z ∈ C.thin v.val → ∀ x v₀,
        (D v.val).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v₀) =
          (D u.val).hamiltonianForm z x v₀) :
    let S := (A.contraction.tree.domain w).surface
    ∃ K : ℂ → M → ℂ →L[ℝ] ℝ,
      (∀ v, ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ K p.1 p.2 v) (S ×ˢ univ)) ∧
      ∀ (v : {v // A.contraction.vertex v = w}) (z : ℂ), z ∈ C.region v.val → ∀ x v₀,
        K ((A.gauge v.val).toFun z) x (fderivWithin ℝ (A.gauge v.val).toFun closedDisc z v₀) =
          (D v.val).hamiltonianForm z x v₀ := by
  let S := (A.contraction.tree.domain w).surface
  let V := {v : Fin (T.edges + 1) // A.contraction.vertex v = w}
  let g (v : V) := A.gauge v.val
  have hlocal (u v : V) (z : ℂ) (hz : z ∈ C.region u.val)
      (hz' : ((g u).trans (g v).symm).toFun z ∈ C.region v.val) (x : M) (v₀ : ℂ) :
      let f := (g u).trans (g v).symm
      (D v.val).hamiltonianForm (f.toFun z) x (fderivWithin ℝ f.toFun closedDisc z v₀) =
        (D u.val).hamiltonianForm z x v₀ := by
    have hzD := (C.region_subset_surface _ hz).1
    dsimp only
    by_cases h : u.val = v.val
    · have hv : u = v := Subtype.ext h
      subst v
      rw [show ((g u).trans (g u).symm).toFun z = z from (g u).inverse.1 hzD,
        sameGauge_fderivWithin (g u) hzD, ContinuousLinearMap.id_apply]
    · have he : (g u).toFun z = (g v).toFun (((g u).trans (g v).symm).toFun z) :=
        ((g v).inverse.2 ((g u).mapsTo_closed hzD)).symm
      obtain ⟨ht, ht'⟩ := C.overlap_thin h (u.property.trans v.property.symm) hz hz' he
      exact hmatch u v h z ht ht' x v₀
  obtain ⟨K, hK, _, hpull⟩ := glueSewingHamiltonianForm (fun v : V ↦ D v.val) S (fun _ h ↦ h.1)
    (fun v : V ↦ C.region v.val) g (fun v ↦ C.region_subset_surface v.val)
    (fun v ↦ hC v.val) (C.fibre_cover w) hlocal
  exact ⟨K, hK, hpull⟩

end JainFirst.NativeInterface.V2.DomainTree

