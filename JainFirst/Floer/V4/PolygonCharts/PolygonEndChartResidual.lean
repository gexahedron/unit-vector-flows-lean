module

public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFlowEquation
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Exact off-shell covariance in the original polygon end. The two
native strip directions are retained before differentiating in the fibre. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Chart

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The principal coefficient is conjugation by the actual chart differential
at every point in the chart source. -/
theorem partialChartStructure_apply_frame (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞) {x : M} (hx : x ∈ ψ.source)
    (v : TangentSpace I x) :
    J.chartPushforward ψ.toOpenPartialHomeomorph (ψ x) (partialChartFrame ψ x hx v) =
      partialChartFrame ψ x hx (J.toEndomorphism x v) := by
  let y := ψ.symm (ψ x)
  let a : E := mfderiv 𝓘(ℝ,V) I ψ.symm (ψ x) (partialChartFrame ψ x hx v)
  have hy : y = x := ψ.left_inv hx
  have ha : a = (v : E) :=
    (partialChartFrame_symm_apply ψ x hx (partialChartFrame ψ x hx v)).symm.trans
      ((partialChartFrame ψ x hx).symm_apply_apply v)
  change (mfderiv I 𝓘(ℝ,V) ψ y (J.toEndomorphism y a) : V) = _
  calc
    _ = (mfderiv I 𝓘(ℝ,V) ψ y (J.toEndomorphism y v) : V) :=
      congrArg (fun b : E ↦ (mfderiv I 𝓘(ℝ,V) ψ y (J.toEndomorphism y b) : V)) ha
    _ = (mfderiv I 𝓘(ℝ,V) ψ x (J.toEndomorphism x v) : V) :=
      congrArg (fun p : M ↦ (mfderiv I 𝓘(ℝ,V) ψ p (J.toEndomorphism p v) : V)) hy
    _ = _ := (DFunLike.congr_fun (partialChartFrame_toContinuousLinearMap ψ x hx)
      (J.toEndomorphism x v)).symm

end Chart

variable {E H M O V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L) (hD : D.MatchesEnds)
  (hform : form.IsNondegenerate) {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
  (u : ℂ → M) (i : Fin (n+1))

local notation "Point" => (ℝ × ℝ)
local notation "P" => 𝓘(ℝ, Point)
local notation "Z" => 𝓘(ℝ, V)
local notation "Q" => D.polygonData n X d
local notation "B" => D.stripDataAtEnd X i
local notation "e" => StripLikeEnd.toFun (PolygonData.endChart (Q) i)
local notation "v" => chordFlowRawEnd B (u ∘ (e))
local notation "S" => endHalfStrip (decide (i=0))
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

omit [I.Boundaryless] in
include hD hform in
/-- On the true signed end, push forward the same perturbed polygon
residual by its complex structure and then by the flow-off chart. -/
theorem polygonEndFlow_chartResidual_eq_transverse
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ u d.surface) {q : Point} (hq : q ∈ interior (S))
    (J : SmoothAlmostComplexStructure I M) (ψ : PartialDiffeomorph I Z M V ∞)
    (hψ : (v) q ∈ ψ.source)
    (hRound : ∀ a : TangentSpace I ((v) q),
      chordFlowPulledStructure B hform ((v) q) q.2 a = J ((v) q) a) :
    let w := ψ ∘ (v)
    let F := partialChartFrame ψ ((v) q) hψ
    let T := chordFlowTangentTransport B hform ((v) q) q.2
    let Jp := (B).complexStructure.tangentEndomorphism (q.2,u ((e) q))
    fderiv ℝ w q ds + J.chartPushforward ψ.toOpenPartialHomeomorph (w q) (fderiv ℝ w q dt) =
      F (T.symm (Jp ((Q).residualAlong u ((e) q) (fderiv ℝ (e) q ds)))) := by
  dsimp only
  let F := partialChartFrame ψ ((v) q) hψ
  let T := chordFlowTangentTransport B hform ((v) q) q.2
  let Jp := (B).complexStructure.tangentEndomorphism (q.2,u ((e) q))
  let R : E := (Q).residualAlong u ((e) q) (fderiv ℝ (e) q ds)
  let w := ψ ∘ (v)
  change fderiv ℝ w q ds + J.chartPushforward ψ.toOpenPartialHomeomorph (w q) (fderiv ℝ w q dt) =
    F (T.symm (Jp R))
  have hEnd : ContMDiffOn P I ∞ (u ∘ (e)) (S) :=
    hu.comp ((Q).endChart i).smooth.contMDiffOn ((Q).endChart i).mapsTo_surface
  have hN := mem_interior_iff_mem_nhds.mp hq
  have hv := (contMDiffOn_chordFlowRawEnd B hform hEnd).contMDiffAt hN
  have hChart := ψ.mdifferentiableAt (by simp) hψ
  have hDψ (a : Point) : fderiv ℝ w q a = F (mfderiv P I (v) q a) := by
    have hd := mfderiv_comp q hChart (hv.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    have h := DFunLike.congr_fun hd a
    rw [← partialChartFrame_toContinuousLinearMap ψ ((v) q) hψ] at h
    exact h
  have hRec := chordFlowRawEnd_recover B hform (u ∘ (e)) q
  have hJ (a : E) : T (J ((v) q) a) = Jp (T a) := by
    have h := hRound a
    change T.symm ((B).complexStructure.tangentEndomorphism
      (q.2,chordFlow B 0 q.2 ((v) q)) (T a)) = J ((v) q) a at h
    rw [hRec] at h
    change T.symm (Jp (T a)) = J ((v) q) a at h
    rw [← h,T.apply_symm_apply]
  obtain ⟨hs,ht⟩ := chordFlowRawEnd_derivatives B hform (hEnd.contMDiffAt hN)
  have hR : R = Sub.sub (α := E)
      (Sub.sub (α := E) (mfderiv P I (u ∘ (e)) q dt) (chordVectorField B q.2 (u ((e) q))))
      (Jp (mfderiv P I (u ∘ (e)) q ds)) :=
    D.residualAlong_endChart_eq hD X d u hu i hq
  rw [hDψ ds,hDψ dt]
  change F (mfderiv P I (v) q ds) +
    J.chartPushforward ψ.toOpenPartialHomeomorph (ψ ((v) q)) (F (mfderiv P I (v) q dt)) = _
  rw [show J.chartPushforward ψ.toOpenPartialHomeomorph (ψ ((v) q)) (F (mfderiv P I (v) q dt)) =
      F (J ((v) q) (mfderiv P I (v) q dt)) from partialChartStructure_apply_frame J ψ hψ _,
    ← map_add]
  congr 1
  apply T.injective
  rw [map_add,hJ,T.apply_symm_apply]
  change Add.add (α := E) (T (mfderiv P I (v) q ds)) (Jp (T (mfderiv P I (v) q dt))) = Jp R
  rw [hs,ht,hR]
  let a : E := mfderiv P I (u ∘ (e)) q ds
  let b : E := mfderiv P I (u ∘ (e)) q dt
  let c : E := chordVectorField B q.2 (u ((e) q))
  let j : E →L[ℝ] E := Jp
  change a + j (b-c) = j (b-c-j a)
  have hJp (x : E) : j (j x) = -x :=
    (B).complexStructure.tangentEndomorphism_apply_apply (q.2,u ((e) q)) x
  simp only [map_sub,hJp,sub_neg_eq_add]
  exact add_comm _ _

end JainFirst.Floer.V4
