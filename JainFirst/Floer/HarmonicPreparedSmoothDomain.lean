module

public import JainFirst.Floer.HarmonicPreparedMarkedReadback
public import JainFirst.Floer.V4.Cards.NodesRescaling
public import JainFirst.Floer.AffineMovingPreparedStructures
public import JainFirst.Floer.AffineMovingEndCharts
import all JainFirst.Floer.AffineMovingPreparedStructures
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineMovingEndCharts
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.V3.Coherence

/-! Joint smoothness of the actual harmonic base on arbitrary open angle families. -/

public noncomputable section

open Bundle Complex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

variable {m n : ℕ} (hn : 2 ≤ n) {d : (Fin m → ℝ) → PolygonDomain n}
  {U : Set (Fin m → ℝ)} (hU : IsOpen U) (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)

local notation "A" => Fin m → ℝ
local notation "R" => (fun a : A ↦ harmonicAffineEndRadii (d a) hn)
local notation "Rsrc" => (fun a : A × ℂ ↦ harmonicAffineEndRadii (d (Prod.fst a)) hn)
local notation "S" => Set.ofPred (fun p : A × ℂ × M ↦ Prod.fst p ∈ U ∧
  Prod.fst (Prod.snd p) ∈ PolygonDomain.surface (d (Prod.fst p)))
local notation "T" => Set.ofPred (fun p : A × ℂ ↦ Prod.fst p ∈ U ∧
  Prod.snd p ∈ PolygonDomain.surface (d (Prod.fst p)))
local notation "Pm" => ModelWithCorners.prod (𝓘(ℝ,A)) (ModelWithCorners.prod (𝓘(ℝ,ℂ)) I)

include hU hd in
omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
private theorem harmonicPreparedForm_contMDiffOn (P : Fin (n + 1) → StripData form) (w : ℂ) :
    ContMDiffOn Pm 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ ((R) p.1).preparedForm P p.2.1 p.2.2 w) S := by
  let projectSource (p : A × ℂ × M) : A × ℂ := (p.1,p.2.1)
  have hProject : ContMDiff Pm 𝓘(ℝ,A × ℂ) ∞ projectSource :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hMap : MapsTo projectSource S T := fun _ hp ↦ hp
  have hAngle (p : A × ℂ) (hp : p ∈ T) :
      ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).angle) p :=
    ((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst
  have hNeck (D : StripData form) (i : Fin n) : ContMDiffOn Pm 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ affineNeckCovector D.hamiltonian (d p.1) i p.2.1 p.2.2 w) S := by
    have hTime : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ affineNeckTime (d p.1) i p.2) T := by
      intro p hp
      exact (affineNeckTime_contDiffAt_comp (d := d ∘ Prod.fst) (hAngle p hp) contDiffAt_snd hp.2 i).contDiffWithinAt
    have hDTime : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ fderiv ℝ (affineNeckTime (d p.1) i) p.2 w) T := by
      intro p hp
      exact ((affineNeckTime_differential_contDiffAt_comp (d := d ∘ Prod.fst)
        (hAngle p hp) contDiffAt_snd hp.2 i).clm_apply contDiffAt_const).contDiffWithinAt
    have hPair : ContMDiffOn Pm (𝓘(ℝ).prod I) ∞
        (fun p : A × ℂ × M ↦ (affineNeckTime (d p.1) i p.2.1,p.2.2)) S :=
      (hTime.contMDiffOn.comp hProject.contMDiffOn hMap).prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn
    refine ((D.hamiltonian.contMDiff.comp_contMDiffOn hPair).mul
      (hDTime.contMDiffOn.comp hProject.contMDiffOn hMap)).congr ?_
    intro p _
    change affineNeckCovector D.hamiltonian (d p.1) i p.2.1 p.2.2 w =
      D.hamiltonian (affineNeckTime (d p.1) i p.2.1,p.2.2) *
        fderiv ℝ (affineNeckTime (d p.1) i) p.2.1 w
    rw [affineNeckCovector,smul_apply,smul_eq_mul]
  have hBase := hNeck (P 0) ⟨0,(by decide : (1 : ℕ) ≤ 2).trans hn⟩
  simp only [AffineEndRadii.preparedForm, add_apply, sum_apply, smul_apply, sub_apply, smul_eq_mul]
  refine hBase.add (contMDiffOn_finsetSum fun i _ ↦ ?_)
  have hCap : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ ((R) p.1).cap i p.2) T := by
    intro p hp
    have hRadius (j : Fin n) : ContDiffAt ℝ ∞ (fun a : A × ℂ ↦ ((Rsrc) a).input j) p :=
      harmonicAffineEndRadii_input_contDiffAt hn (hAngle p hp) j
    exact (AffineEndRadii.cap_contDiffAt_comp (d := d ∘ Prod.fst) (z := Prod.snd) (Rsrc)
      (hAngle p hp) hRadius contDiffAt_snd hp.2 i).contDiffWithinAt
  exact (hCap.contMDiffOn.comp hProject.contMDiffOn hMap).mul ((hNeck (P i.succ) i).sub hBase)

include hU hd in
set_option maxHeartbeats 800000 in
private theorem harmonicPreparedStructure_contMDiffOn (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) :
    ContMDiffOn Pm (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : A × ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        ((((R) p.1).preparedStructure P hJ p.2.1).toEndomorphism p.2.2)) S := by
  intro p hp
  let regroup (q : A × ℂ × M) : (A × ℂ) × M := ((q.1,q.2.1),q.2.2)
  have hRegroup : ContMDiff Pm (𝓘(ℝ,A × ℂ).prod I) ∞ regroup :=
    (contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)).prodMk (contMDiff_snd.comp contMDiff_snd)
  have ha : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).angle) (regroup p).1 :=
    ContDiffAt.comp (regroup p).1 (g := fun a : A ↦ (d a).angle) (f := Prod.fst)
      ((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)) contDiffAt_fst
  have hJm := AffineEndRadii.preparedStructure_family_contMDiffAt (d := d ∘ Prod.fst) (z := Prod.snd)
    (Rsrc) P hJ (p := regroup p) ha
    (fun i ↦ harmonicAffineEndRadii_input_contDiffAt hn ha i) contDiffAt_snd hp.2
  exact (hJm.comp p hRegroup.contMDiffAt).contMDiffWithinAt

include hU hd in
omit [FiniteDimensional ℝ E] in
private theorem harmonicChart_contDiffOn (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun q : A × (ℝ × ℝ) ↦ (((R) q.1).chart i).toFun q.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  have hCenter : ContDiffOn ℝ ∞ (fun a ↦ ((R) a).center i) U := by
    intro a ha
    have h := (hd a ha).contDiffAt (hU.mem_nhds ha)
    cases i using Fin.cases
    · exact (contDiffAt_finiteCoordinate h ⟨0,(by decide : (1 : ℕ) ≤ 2).trans hn⟩).contDiffWithinAt
    · exact (contDiffAt_finiteCoordinate h _).contDiffWithinAt
  have hRadius : ContDiffOn ℝ ∞ (fun a ↦ ((R) a).radius i) U := by
    intro a ha
    have h := (hd a ha).contDiffAt (hU.mem_nhds ha)
    cases i using Fin.cases
    · exact (harmonicAffineEndRadii_output_contDiffAt hn h).contDiffWithinAt
    · exact (harmonicAffineEndRadii_input_contDiffAt hn h _).contDiffWithinAt
  have hPhase : ContDiffOn ℝ ∞ (fun a ↦ (d a).puncture 0) U := by
    apply (Complex.contDiff_exp (𝕜 := ℝ)).comp_contDiffOn
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hd 0)).mul contDiffOn_const
  have hs := centeredStrip_family_contDiffOn (c := fun a ↦ ((R) a).center i)
    (ρ := fun a ↦ ((R) a).radius i) hCenter hRadius (fun a _ ↦ ((R) a).radius_pos i) (decide (i = 0))
  have hBase : MapsTo (Prod.fst : A × (ℝ × ℝ) → A) (U ×ˢ endHalfStrip (decide (i = 0))) U :=
    fun _ h ↦ h.1
  refine ((hPhase.comp contDiff_fst.contDiffOn hBase).mul hs).congr ?_
  intro q hq
  rw [((R) q.1).chart_apply i hq.2.2]
  unfold AffineEndRadii.strip
  rw [DomainTree.outputFrame_invFun_eq]
  rfl

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

local notation "G" => harmonicPreparedFloerGeometry P J hJ degree

set_option maxHeartbeats 950000 in
/-- The actual base is smoothly dependent on each finite-dimensional marked family. -/
theorem harmonicPreparedFloerGeometry_smoothDomainDependence : Floer.V3.SmoothDomainDependence (G) := by
  intro m k X d U hU hd
  rcases k with _ | k
  · have hUnary (a : Fin m → ℝ) : (G).polygonData (0 + 1) X (d a) = UnaryStrip.polygonData (P (X 0) (X 1)) (d a) :=
      harmonicPreparedFloerGeometry_unary P J hJ degree X (d a)
    simp only [hUnary]
    exact UnaryStrip.polygonData_family_smooth (P (X 0) (X 1)) hU hd
  · let h : 2 ≤ k + 1 + 1 := by omega
    have hStable (a : Fin m → ℝ) : (G).polygonData (k + 1 + 1) X (d a) =
        harmonicPreparedStablePolygonData P J hJ h X (d a) :=
      harmonicPreparedFloerGeometry_stable P J hJ degree h X (d a)
    simp only [hStable]
    let B := pathStripData P X
    have hH (w : ℂ) := harmonicPreparedForm_contMDiffOn h hU hd B w
    refine ⟨(hH 1).congr ?_,(hH Complex.I).congr ?_,(harmonicPreparedStructure_contMDiffOn h hU hd B J hJ).congr ?_,
      fun i ↦ (harmonicChart_contDiffOn h hU hd i).congr ?_⟩
    · intro p hp
      rw [← harmonicPreparedStablePolygonData_form (d p.1) h P X J hJ hp.2 p.2.2]
      simp [PolygonData.hamiltonianForm_apply]
    · intro p hp
      rw [← harmonicPreparedStablePolygonData_form (d p.1) h P X J hJ hp.2 p.2.2]
      simp [PolygonData.hamiltonianForm_apply]
    · intro p hp
      rw [harmonicPreparedStablePolygonData_structure (d p.1) h P X J hJ hp.2]
    · intro p hp
      exact harmonicPreparedStablePolygonData_chart (d p.1) h P X J hJ i hp.2.2

theorem harmonicPreparedFloerGeometry_boundaryNodeConsistency :
    Floer.V3.BoundaryNodeConsistency (G) (Floer.V4.boundaryNodeData (G)) :=
  Floer.V4.boundaryNodeConsistency_of_smoothDomainDependence (G)
    (harmonicPreparedFloerGeometry_smoothDomainDependence P J hJ degree)

end JainFirst.NativeInterface.V2
