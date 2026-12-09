module

public import JainFirst.Floer.V4.SpatialJetConvergence
public import JainFirst.NativeInterface.V2.QuadrilateralAngles
import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence

/-! Joint spatial models for the same-arity quadrilateral convergence. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private abbrev QuadParameter := ℝ × (ℝ × ℂ)

private def quadParameterSet : Set QuadParameter :=
  quadrilateralAngleInterval ×ˢ {a | ‖a.2‖ < 1}

private theorem isOpen_quadParameterSet : IsOpen quadParameterSet :=
  isOpen_quadrilateralAngleInterval.prod (isOpen_lt continuous_snd.norm continuous_const)

private def quadGauge (g : ℂ → ℂ) (q : QuadParameter × ℂ) : ℂ :=
  angularGauge (q.1.2, g q.2)

private theorem quadGauge_smooth {g : ℂ → ℂ} (f : DiscAutomorphism) (he : EqOn g f.toFun closedDisc)
    (hg : ∀ z ∈ closedDisc, ContDiffAt ℝ ∞ g z) {q : QuadParameter × ℂ}
    (hp : q.1 ∈ quadParameterSet) (hz : q.2 ∈ closedDisc) :
    ContDiffAt ℝ ∞ (quadGauge g) q := by
  have hclosed : g q.2 ∈ closedDisc := by
    rw [he hz]
    exact f.mapsTo_closed hz
  have harg : ContDiffAt ℝ ∞ (fun p : QuadParameter × ℂ ↦ (p.1.2, g p.2)) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt.prodMk ((hg q.2 hz).comp q contDiffAt_snd)
  exact (angularGauge_smooth hp.2 hclosed).comp q harg

private theorem quadGauge_fderivWithin {g : ℂ → ℂ} (f : DiscAutomorphism) (he : EqOn g f.toFun closedDisc)
    (hg : ∀ z ∈ closedDisc, ContDiffAt ℝ ∞ g z) {q : QuadParameter} (hp : q ∈ quadParameterSet)
    {z : ℂ} (hz : z ∈ closedDisc) (v : ℂ) :
    fderivWithin ℝ (fun w ↦ quadGauge g (q,w)) closedDisc z v =
      fderiv ℝ (quadGauge g) (q,z) (0,v) := by
  have h := (quadGauge_smooth f he hg (q := (q,z)) hp hz).differentiableAt (by simp)
  have hF := h.hasFDerivAt.comp z ((hasFDerivAt_const q z).prodMk (hasFDerivAt_id z))
  have hEq := hF.hasFDerivWithinAt.fderivWithin (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)
  simpa [Function.comp_def] using congrArg (fun A : ℂ →L[ℝ] ℂ ↦ A v) hEq

private theorem quadGauge_maps_closedDisc {g : ℂ → ℂ} (f : DiscAutomorphism) (he : EqOn g f.toFun closedDisc)
    {q : QuadParameter × ℂ} (hp : q.1 ∈ quadParameterSet) (hz : q.2 ∈ closedDisc) :
    quadGauge g q ∈ closedDisc :=
  angularGauge_closed hp.2 (by rw [he hz]; exact f.mapsTo_closed hz)

private theorem quadGauge_zero_angle {g : ℂ → ℂ} (θ : ℝ) (z : ℂ) :
    quadGauge g ((θ,0),z) = g z :=
  angularGauge_zero _

private theorem quadGauge_near_compact {g : ℂ → ℂ} (f : DiscAutomorphism)
    (he : EqOn g f.toFun closedDisc) (hg : ∀ z ∈ closedDisc, ContDiffAt ℝ ∞ g z)
    (d : PolygonDomain 3) (θ : ℝ) (hθ : θ ∈ quadrilateralAngleInterval)
    (hf : MapsTo f.toFun d.surface (normalizedQuadrilateralAt θ).val.surface)
    {C : Set ℂ} (hC : IsCompact C) (hCS : C ⊆ d.surface) :
    ∃ (U : Set QuadParameter) (W : Set ℂ),
      IsOpen U ∧ IsOpen W ∧ (θ,0) ∈ U ∧ U ⊆ quadParameterSet ∧ C ⊆ W ∧
      W ⊆ (range d.puncture)ᶜ ∧
      ∀ q ∈ U, ∀ z ∈ closedDisc ∩ W, quadGauge g (q,z) ∈ (normalizedQuadrilateralAt q.1).val.surface := by
  let a : QuadParameter := (θ,0)
  let good : Set (QuadParameter × ℂ) :=
    {q | ∀ i, quadGauge g q ≠ (normalizedQuadrilateralAt q.1.1).val.puncture i}
  have ha : a ∈ quadParameterSet := ⟨hθ, by change ‖(0 : ℂ)‖ < 1; simp⟩
  have hGood : ({a} : Set QuadParameter) ×ˢ C ⊆ interior good := by
    rintro ⟨p,z⟩ ⟨hp,hz⟩
    change p = a at hp
    subst p
    apply mem_interior_iff_mem_nhds.mpr
    have hzC := (hCS hz).1
    have hgC := (quadGauge_smooth f he hg (q := (a,z)) ha hzC).continuousAt
    apply Filter.eventually_all.mpr
    intro i
    have hpC := ((normalizedQuadrilateralAt_puncture_continuousOn i) θ hθ).continuousAt
      (isOpen_quadrilateralAngleInterval.mem_nhds hθ)
    have hproj : ContinuousAt (fun q : QuadParameter × ℂ ↦ q.1.1) (a,z) :=
      (continuous_fst.comp continuous_fst).continuousAt
    have hi := hpC.comp' hproj
    apply (hgC.ne_iff_eventually_ne hi).mp
    rw [show quadGauge g (a,z) = g z from quadGauge_zero_angle θ z, he hzC]
    exact fun h ↦ (hf (hCS hz)).2 ⟨i,h.symm⟩
  obtain ⟨U,W,hU,hW,haU,hCW,hUW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := a)) hC isOpen_interior hGood
  have havoid : IsOpen (range d.puncture)ᶜ := ((finite_range d.puncture).isClosed).isOpen_compl
  refine ⟨U ∩ quadParameterSet, W ∩ (range d.puncture)ᶜ,
    hU.inter isOpen_quadParameterSet, hW.inter havoid, ⟨haU (mem_singleton a), ha⟩, inter_subset_right,
    fun z hz ↦ ⟨hCW hz, (hCS hz).2⟩, inter_subset_right, ?_⟩
  intro q hq z hz
  have hm : (q,z) ∈ good := interior_subset (hUW ⟨hq.1,hz.2.1⟩)
  exact ⟨quadGauge_maps_closedDisc f he hq.2 hz.1, fun ⟨i,hi⟩ ↦ hm i hi.symm⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Joint smoothness on the actual normalized moving-angle family. The
Hamiltonian fields are read in the target manifold and the structures in the
same tangent coordinates as V4. -/
def QuadrilateralSmoothDomainDependence (D : FloerGeometry (form := form) L) (X : Fin 4 → O) : Prop :=
  let S : Set (ℝ × ℂ × M) :=
    {p | p.1 ∈ quadrilateralAngleInterval ∧ p.2.1 ∈ (normalizedQuadrilateralAt p.1).val.surface}
  ContMDiffOn ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
    (fun p ↦ (D.polygonData 3 X (normalizedQuadrilateralAt p.1).val).hamiltonianReal p.2.1 p.2.2) S ∧
  ContMDiffOn ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
    (fun p ↦ (D.polygonData 3 X (normalizedQuadrilateralAt p.1).val).hamiltonianImag p.2.1 p.2.2) S ∧
  (∀ x₀ : M, ContDiffOn ℝ ∞
    (fun p : ℝ × (ℂ × E) ↦ componentStructure D X (normalizedQuadrilateralAt p.1).val DiscAutomorphism.refl x₀ p.2)
    {p | p.1 ∈ quadrilateralAngleInterval ∧
      p.2.1 ∈ (normalizedQuadrilateralAt p.1).val.surface ∧ p.2.2 ∈ (extChartAt I x₀).target}) ∧
  ∀ i : Fin 4, ContDiffOn ℝ ∞
    (fun p : ℝ × (ℝ × ℝ) ↦ ((D.polygonData 3 X (normalizedQuadrilateralAt p.1).val).endChart i).toFun p.2)
    (quadrilateralAngleInterval ×ˢ endHalfStrip (decide (i = 0)))

/-- A constant selected target structure supplies its joint coordinate
smoothness once the actual normalized Hamiltonian fields and charts are smooth. -/
theorem quadrilateralSmoothDomainDependence_of_constant_structure
    (D : FloerGeometry (form := form) L) (X : Fin 4 → O) (J : SmoothAlmostComplexStructure I M)
    (hJ : ∀ θ ∈ quadrilateralAngleInterval, ∀ z ∈ (normalizedQuadrilateralAt θ).val.surface,
      (D.polygonData 3 X (normalizedQuadrilateralAt θ).val).complexStructure z = J)
    (hH : let S : Set (ℝ × ℂ × M) :=
      {p | p.1 ∈ quadrilateralAngleInterval ∧ p.2.1 ∈ (normalizedQuadrilateralAt p.1).val.surface}
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
        (fun p ↦ (D.polygonData 3 X (normalizedQuadrilateralAt p.1).val).hamiltonianReal p.2.1 p.2.2) S ∧
      ContMDiffOn ((𝓘(ℝ, ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
        (fun p ↦ (D.polygonData 3 X (normalizedQuadrilateralAt p.1).val).hamiltonianImag p.2.1 p.2.2) S)
    (hE : ∀ i : Fin 4, ContDiffOn ℝ ∞
      (fun p : ℝ × (ℝ × ℝ) ↦ ((D.polygonData 3 X (normalizedQuadrilateralAt p.1).val).endChart i).toFun p.2)
      (quadrilateralAngleInterval ×ˢ endHalfStrip (decide (i = 0)))) :
    QuadrilateralSmoothDomainDependence D X := by
  refine ⟨hH.1,hH.2,?_,hE⟩
  intro x₀
  let S : Set (ℝ × ℂ × E) := {p | p.1 ∈ quadrilateralAngleInterval ∧
    p.2.1 ∈ (normalizedQuadrilateralAt p.1).val.surface ∧ p.2.2 ∈ (extChartAt I x₀).target}
  have hξ : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ × E ↦ p.2.2) S :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hm : MapsTo (fun p : ℝ × ℂ × E ↦ p.2.2) S (extChartAt I x₀).target :=
    fun _ hq ↦ hq.2.2
  refine ((J.contDiffOn_inChart x₀).comp hξ hm).congr ?_
  intro q hq
  change componentStructure D X (normalizedQuadrilateralAt q.1).val DiscAutomorphism.refl x₀ q.2 =
    J.inChart x₀ q.2.2
  unfold componentStructure
  rw [show DiscAutomorphism.refl.toFun q.2.1 = q.2.1 from rfl, hJ _ hq.1 _ hq.2.1, J.inChart_def]
  rfl

private def quadrilateralHamiltonianModel
    (D : FloerGeometry (form := form) L) (X : Fin 4 → O)
    (g : ℂ → ℂ) (x₀ : M) (v : ℂ) (q : QuadParameter × (ℂ × E)) : ℝ :=
  let Q := D.polygonData 3 X (normalizedQuadrilateralAt q.1.1).val
  let z := (q.1,q.2.1)
  Q.hamiltonianForm (quadGauge g z) ((extChartAt I x₀).symm q.2.2)
    (fderiv ℝ (quadGauge g) z (0,v))

private def quadrilateralStructureModel
    (D : FloerGeometry (form := form) L) (X : Fin 4 → O)
    (g : ℂ → ℂ) (x₀ : M) (q : QuadParameter × (ℂ × E)) : E →L[ℝ] E :=
  componentStructure D X (normalizedQuadrilateralAt q.1.1).val DiscAutomorphism.refl x₀
    (quadGauge g (q.1,q.2.1),q.2.2)

private def quadrilateralEndModel (D : FloerGeometry (form := form) L) (X : Fin 4 → O)
    (i : Fin 4) (f : DiscAutomorphism) (q : QuadParameter × (ℝ × ℝ)) : ℂ :=
  f.invFun (angularGauge (q.1.2,
    ((D.polygonData 3 X (normalizedQuadrilateralAt q.1.1).val).endChart i).toFun q.2))

private theorem quadrilateralEndModel_contDiffOn
    (D : FloerGeometry (form := form) L) (X : Fin 4 → O) (hD : QuadrilateralSmoothDomainDependence D X)
    (i : Fin 4) (f : DiscAutomorphism) :
    ContDiffOn ℝ ∞ (quadrilateralEndModel D X i f) (quadParameterSet ×ˢ endHalfStrip (decide (i = 0))) := by
  let S := quadParameterSet ×ˢ endHalfStrip (decide (i = 0))
  let Q : Set ((ℝ × ℂ) × ℂ) := {a | ‖a.1.2‖ < 1 ∧ a.2 ∈ closedDisc}
  let ed (q : QuadParameter × (ℝ × ℝ)) :=
    ((D.polygonData 3 X (normalizedQuadrilateralAt q.1.1).val).endChart i).toFun q.2
  have hadd : ContDiffOn ℝ ∞ ed S :=
    (hD.2.2.2 i).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hp ↦ ⟨hp.1.1,hp.2⟩)
  have hpair : ContDiffOn ℝ ∞ (fun q : QuadParameter × (ℝ × ℝ) ↦ (q.1.2,ed q)) S :=
    (contDiff_snd.comp contDiff_fst).contDiffOn.prodMk hadd
  have he (q : QuadParameter × (ℝ × ℝ)) (hq : q ∈ S) : ed q ∈ closedDisc :=
    (((D.polygonData 3 X (normalizedQuadrilateralAt q.1.1).val).endChart i).mapsTo_surface hq.2).1
  have hA : ContDiffOn ℝ ∞ angularGauge Q := fun _ hp ↦
    (angularGauge_smooth hp.1 hp.2).contDiffWithinAt
  exact f.symm.contDiffOn_closedDisc.comp (hA.comp hpair (fun q hq ↦ ⟨hq.1.2,he q hq⟩))
    (fun q hq ↦ angularGauge_closed hq.1.2 (he q hq))

private theorem quadrilateralInteriorModels_contDiffOn
    (D : FloerGeometry (form := form) L) (X : Fin 4 → O) (hD : QuadrilateralSmoothDomainDependence D X)
    {g : ℂ → ℂ} (f : DiscAutomorphism) (he : EqOn g f.toFun closedDisc)
    (hg : ∀ z ∈ closedDisc, ContDiffAt ℝ ∞ g z) (x₀ : M) (v : ℂ)
    {U : Set QuadParameter} {W : Set ℂ} (hU : U ⊆ quadParameterSet)
    (hmap : ∀ q ∈ U, ∀ z ∈ closedDisc ∩ W, quadGauge g (q,z) ∈ (normalizedQuadrilateralAt q.1).val.surface) :
    let V := U ×ˢ ((closedDisc ∩ W) ×ˢ (extChartAt I x₀).target)
    ContDiffOn ℝ ∞ (quadrilateralHamiltonianModel D X g x₀ v) V ∧
    ContDiffOn ℝ ∞ (quadrilateralStructureModel D X g x₀) V := by
  let V := U ×ˢ ((closedDisc ∩ W) ×ˢ (extChartAt I x₀).target)
  let read (q : QuadParameter × (ℂ × E)) := (q.1,q.2.1)
  let dG (p : QuadParameter × ℂ) := fderiv ℝ (quadGauge g) p (0,v)
  have hread : ContDiff ℝ ∞ read := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hread_mem : MapsTo read V (quadParameterSet ×ˢ closedDisc) := fun _ hq ↦ ⟨hU hq.1,hq.2.1.1⟩
  have hG : ContDiffOn ℝ ∞ (quadGauge g) (quadParameterSet ×ˢ closedDisc) := fun _ hp ↦
    (quadGauge_smooth f he hg hp.1 hp.2).contDiffWithinAt
  have hdG : ContDiffOn ℝ ∞ dG (quadParameterSet ×ˢ closedDisc) := by
    intro q hq
    exact (((quadGauge_smooth f he hg hq.1 hq.2).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hw := hG.comp hread.contDiffOn hread_mem
  have hd := hdG.comp hread.contDiffOn hread_mem
  have hθ : ContDiffOn ℝ ∞ (fun q : QuadParameter × (ℂ × E) ↦ q.1.1) V :=
    (contDiff_fst.comp contDiff_fst).contDiffOn
  have hξ : ContDiffOn ℝ ∞ (fun q : QuadParameter × (ℂ × E) ↦ q.2.2) V :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have hx := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp
    hξ.contMDiffOn (fun _ hq ↦ hq.2.2)
  have hψ := hθ.contMDiffOn.prodMk (hw.contMDiffOn.prodMk hx)
  let S : Set (ℝ × ℂ × M) :=
    {p | p.1 ∈ quadrilateralAngleInterval ∧ p.2.1 ∈ (normalizedQuadrilateralAt p.1).val.surface}
  have hmapS : MapsTo (fun q : QuadParameter × (ℂ × E) ↦
      (q.1.1,quadGauge g (read q),(extChartAt I x₀).symm q.2.2)) V S := fun _ hq ↦
    ⟨(hU hq.1).1,hmap _ hq.1 _ hq.2.1⟩
  have hR := (hD.1.comp hψ hmapS).contDiffOn
  have hI := (hD.2.1.comp hψ hmapS).contDiffOn
  have hre := Complex.reCLM.contDiff.comp_contDiffOn hd
  have him := Complex.imCLM.contDiff.comp_contDiffOn hd
  constructor
  · refine ((hre.mul hR).add (him.mul hI)).congr ?_
    intro q _
    unfold quadrilateralHamiltonianModel
    rw [PolygonData.hamiltonianForm_apply]
    rfl
  · apply (hD.2.2.1 x₀).comp (hθ.prodMk (hw.prodMk hξ))
    exact fun _ hq ↦ ⟨(hU hq.1).1, hmap _ hq.1 _ hq.2.1,hq.2.2⟩

end JainFirst.Floer.V4
