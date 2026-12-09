module

public import JainFirst.Floer.V4.QuadrilateralInteriorModels
public import JainFirst.Floer.V4.QuadrilateralParentRepresentatives
import all JainFirst.Floer.V4.QuadrilateralInteriorModels
import all JainFirst.Floer.V4.QuadrilateralInteriorMotion
import all JainFirst.Floer.V4.QuadrilateralParentRepresentatives
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.TwoInputFloerGeometry
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.Disc
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence

/-! The same-arity four-marked branch of V4 follows from the actual joint family. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

set_option backward.isDefEq.respectTransparency false

private theorem spatialJets_tendstoUniformlyOn_of_local_model
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℕ → QuadParameter} {a : QuadParameter} {U : Set QuadParameter}
    {S V K : Set (ℂ × E)} {W : Set ℂ} {G : QuadParameter × (ℂ × E) → F}
    {P : ℕ → (ℂ × E) → F} {Q : (ℂ × E) → F}
    (hU : IsOpen U) (ha : a ∈ U) (hs : Tendsto s atTop (𝓝 a))
    (hV : UniqueDiffOn ℝ V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hW : IsOpen W) (hVS : V = S ∩ (Prod.fst ⁻¹' W))
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ V))
    (hP : ∀ᶠ k in atTop, EqOn (fun z ↦ G (s k,z)) (P k) V)
    (hQ : EqOn (fun z ↦ G (a,z)) Q V) (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (P k) S)
      (iteratedFDerivWithin ℝ r Q S) atTop K := by
  have h := spatialJets_tendstoUniformlyOn_of_joint hU ha hs hV hK hKV hG r
  have hDeriv (f : ℂ × E → F) {p : ℂ × E} (hp : p ∈ V) :
      iteratedFDerivWithin ℝ r f V p = iteratedFDerivWithin ℝ r f S p := by
    rw [hVS] at hp ⊢
    exact iteratedFDerivWithin_inter_open (hW.preimage continuous_fst) hp.2
  refine (h.congr ?_).congr_right ?_
  · filter_upwards [hP] with k hk p hp
    rw [iteratedFDerivWithin_congr hk (hKV hp) r, hDeriv _ (hKV hp)]
  · intro p hp
    rw [iteratedFDerivWithin_congr hQ (hKV hp) r, hDeriv _ (hKV hp)]

/-- The actual same-arity quadrilateral consistency follows from the joint
smoothness of the normalized polygon family. Parent and limit representatives
and the rescalings are arbitrary. -/
theorem twoInputFloerGeometry_quadrilateralInteriorConsistency
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X Y : Fin 4 → O)
    (hD : QuadrilateralSmoothDomainDependence (twoInputFloerGeometry P J hJ degree interior) X)
    (ds : ℕ → PolygonDomain 3) (d : PolygonDomain 3)
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 4) (hφ : ComponentLimit X Y ds d φ π) :
    StableComponentConvergence (twoInputFloerGeometry P J hJ degree interior) X Y ds d φ π := by
  obtain ⟨hXY,hπ,hθ,⟨a,ha,han,hfa⟩,⟨b,hb,hbn,hfb⟩⟩ := quadrilateralInteriorMotion X Y ds d φ π hφ
  subst Y
  subst π
  let D := twoInputFloerGeometry P J hJ degree interior
  let f := chosenParentGauge d
  let A (k : ℕ) := chosenParentGauge (ds k)
  let es (k : ℕ) := (chosenNormalizedParent (ds k)).val
  let e := (chosenNormalizedParent d).val
  let θ (k : ℕ) := (es k).angle 2
  let θ₀ := e.angle 2
  let Pa (k : ℕ) : QuadParameter := (θ k,a k)
  let Pb (k : ℕ) : QuadParameter := (θ k,b k)
  let P₀ : QuadParameter := (θ₀,0)
  have hp₀ : P₀ ∈ quadParameterSet :=
    ⟨normalizedQuadrilateral_movingAngle_mem (chosenNormalizedParent d), by change ‖(0 : ℂ)‖ < 1; simp⟩
  have hp (k : ℕ) : Pa k ∈ quadParameterSet :=
    ⟨normalizedQuadrilateral_movingAngle_mem (chosenNormalizedParent (ds k)), han k⟩
  have hpθ (k : ℕ) : (normalizedQuadrilateralAt (θ k)).val = es k :=
    congrArg Subtype.val (normalizedQuadrilateralAt_of_normalized (chosenNormalizedParent (ds k)))
  have hpθ₀ : (normalizedQuadrilateralAt θ₀).val = e :=
    congrArg Subtype.val (normalizedQuadrilateralAt_of_normalized (chosenNormalizedParent d))
  have hPa : Tendsto Pa atTop (𝓝 P₀) := hθ.prodMk_nhds ha
  have hPb : Tendsto Pb atTop (𝓝 P₀) := hθ.prodMk_nhds hb
  have hvalue (k : ℕ) := chosenParentData_values P X J hJ (interior X) (ds k)
  have hvalue₀ := chosenParentData_values P X J hJ (interior X) d
  obtain ⟨g,hgEq,hg⟩ := JainFirst.Floer.V4.DiscAutomorphism.exists_smooth_closedDisc_extension f
  let R (k : ℕ) := f.symm.trans ((φ k).trans (A k))
  have hfaAt (k : ℕ) {z : ℂ} (hz : z ∈ closedDisc) : (R k).toFun z = angularGauge (a k,z) :=
    hfa k hz
  have hfbAt (k : ℕ) {z : ℂ} (hz : z ∈ closedDisc) : (R k).invFun z = angularGauge (b k,z) :=
    hfb k hz
  have hforward (k : ℕ) : EqOn (fun z ↦ quadGauge g (Pa k,z)) ((φ k).trans (A k)).toFun closedDisc := by
    intro z hz
    change angularGauge (a k, g z) = _
    rw [hgEq hz, ← hfaAt k (f.mapsTo_closed hz)]
    change (A k).toFun ((φ k).toFun (f.invFun (f.toFun z))) = _
    rw [f.inverse.1 hz]
    rfl
  have hforward₀ : EqOn (fun z ↦ quadGauge g (P₀,z)) f.toFun closedDisc :=
    fun z hz ↦ (quadGauge_zero_angle θ₀ z).trans (hgEq hz)
  have hforwardAt (k : ℕ) {z : ℂ} (hz : z ∈ closedDisc) :
      quadGauge g (Pa k,z) = ((φ k).trans (A k)).toFun z :=
    hforward k hz
  have hforward₀At {z : ℂ} (hz : z ∈ closedDisc) : quadGauge g (P₀,z) = f.toFun z :=
    hforward₀ hz
  constructor
  · intro i _ _
    refine ⟨fun _ ↦ 0, fun K hK hKS ↦ ⟨Eventually.of_forall (fun _ p hpK ↦ ?_), ?_⟩⟩
    · simpa only [add_zero, Prod.eta] using hKS hpK
    · intro r
      have ht := spatialJets_tendstoUniformlyOn_of_joint
        isOpen_quadParameterSet hp₀ hPb (uniqueDiffOn_halfStrip _) hK hKS
        (quadrilateralEndModel_contDiffOn D X hD i f) r
      refine (ht.congr ?_).congr_right ?_
      · apply Eventually.of_forall
        intro k p hpK
        apply iteratedFDerivWithin_congr _ (hKS hpK) r
        intro w hw
        have hz : (((D.polygonData 3 X (es k)).endChart i).toFun w) ∈ closedDisc :=
          (((D.polygonData 3 X (es k)).endChart i).mapsTo_surface hw).1
        have hv := (hvalue k).2.1 i w
        change (((D.polygonData 3 X (ds k)).endChart i).toFun w) =
          (A k).invFun (((D.polygonData 3 X (es k)).endChart i).toFun w) at hv
        change f.invFun (angularGauge (b k,
          ((D.polygonData 3 X (normalizedQuadrilateralAt (θ k)).val).endChart i).toFun w)) =
          (φ k).invFun (((D.polygonData 3 X (ds k)).endChart i).toFun (w.1 + 0,w.2))
        rw [hpθ k, ← hfbAt k hz, add_zero, Prod.eta, hv]
        change f.invFun (f.toFun ((φ k).invFun ((A k).invFun (((D.polygonData 3 X (es k)).endChart i).toFun w)))) = _
        exact f.inverse.1 ((φ k).mapsTo_closed_inv ((A k).mapsTo_closed_inv hz))
      · intro p hpK
        apply iteratedFDerivWithin_congr _ (hKS hpK) r
        intro w _
        have hv := hvalue₀.2.1 i w
        change (((D.polygonData 3 X d).endChart i).toFun w) =
          f.invFun (((D.polygonData 3 X e).endChart i).toFun w) at hv
        change f.invFun (angularGauge ((0 : ℝ × ℂ),
          ((D.polygonData 3 X (normalizedQuadrilateralAt θ₀).val).endChart i).toFun w)) =
          ((D.polygonData 3 X d).endChart i).toFun w
        rw [hpθ₀, angularGauge_zero]
        exact hv.symm
  · intro x₀ K hK hKS r
    let S : Set (ℂ × E) := d.surface ×ˢ (extChartAt I x₀).target
    let C := Prod.fst '' K
    have hC : IsCompact C := hK.image continuous_fst
    have hCS : C ⊆ d.surface := by
      rintro _ ⟨p,hp,rfl⟩
      exact (hKS hp).1
    have hf : MapsTo f.toFun d.surface (normalizedQuadrilateralAt θ₀).val.surface := by
      rw [hpθ₀]
      exact d.mapsTo_surface_of_punctures f (chosenParentGauge_marks d)
    obtain ⟨U,W,hU,hW,h0U,hUp,hCW,hWavoid,hMap⟩ :=
      quadGauge_near_compact f hgEq hg d θ₀ hp₀.1 hf hC hCS
    let V : Set (ℂ × E) := (closedDisc ∩ W) ×ˢ (extChartAt I x₀).target
    have hKV : K ⊆ V := fun p hp ↦ ⟨⟨(hKS hp).1.1,hCW (mem_image_of_mem _ hp)⟩,(hKS hp).2⟩
    have hVS : V = S ∩ (Prod.fst ⁻¹' W) := by
      ext p
      exact ⟨fun hp ↦ ⟨⟨⟨hp.1.1,hWavoid hp.1.2⟩,hp.2⟩,hp.1.2⟩,
        fun hp ↦ ⟨⟨hp.1.1.1,hp.2⟩,hp.1.2⟩⟩
    have hUniq : UniqueDiffOn ℝ V :=
      (DiscAutomorphism.uniqueDiffOn_closedDisc.inter hW).prod (uniqueDiffOn_extChartAt_target x₀)
    have g₀ (v : ℂ) := quadrilateralInteriorModels_contDiffOn D X hD f hgEq hg x₀ v hUp hMap
    constructor
    · intro v _
      refine spatialJets_tendstoUniformlyOn_of_local_model hU h0U hPa hUniq hK hKV hW hVS (g₀ v).1
        (Eventually.of_forall fun k p hpV ↦ ?_) (fun p hpV ↦ ?_) r
      · have hz : p.1 ∈ closedDisc := hpV.1.1
        let x := (extChartAt I x₀).symm p.2
        have hv := (hvalue k).1 ((φ k).toFun p.1) ((φ k).mapsTo_closed hz) x
          (fderivWithin ℝ (φ k).toFun closedDisc p.1 v)
        change (D.polygonData 3 X (normalizedQuadrilateralAt (θ k)).val).hamiltonianForm
          (quadGauge g (Pa k,p.1)) x (fderiv ℝ (quadGauge g) (Pa k,p.1) (0,v)) =
          componentHamiltonian D X (ds k) (φ k) v p.1 x
        rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hpθ k, hforwardAt k hz,
          ← quadGauge_fderivWithin f hgEq hg (hp k) hz v, fderivWithin_congr' (hforward k) hz]
        change (D.polygonData 3 X (es k)).hamiltonianForm ((A k).toFun ((φ k).toFun p.1)) x
          (fderivWithin ℝ ((A k).toFun ∘ (φ k).toFun) closedDisc p.1 v) = _
        rw [(φ k).fderivWithin_closedDisc_comp (A k) hz, ContinuousLinearMap.comp_apply]
        exact hv.symm
      · have hz : p.1 ∈ closedDisc := hpV.1.1
        let x := (extChartAt I x₀).symm p.2
        have hv := hvalue₀.1 p.1 hz x v
        change (D.polygonData 3 X (normalizedQuadrilateralAt θ₀).val).hamiltonianForm
          (quadGauge g (P₀,p.1)) x (fderiv ℝ (quadGauge g) (P₀,p.1) (0,v)) =
          componentHamiltonian D X d DiscAutomorphism.refl v p.1 x
        rw [componentHamiltonian, ← PolygonData.hamiltonianForm_apply, hpθ₀, hforward₀At hz,
          ← quadGauge_fderivWithin f hgEq hg hp₀ hz v, fderivWithin_congr' hforward₀ hz]
        simp only [DiscAutomorphism.refl, id_eq, fderivWithin_id (DiscAutomorphism.uniqueDiffOn_closedDisc p.1 hz),
          ContinuousLinearMap.id_apply]
        exact hv.symm
    · refine spatialJets_tendstoUniformlyOn_of_local_model hU h0U hPa hUniq hK hKV hW hVS (g₀ 0).2
        (Eventually.of_forall fun k p hpV ↦ ?_) (fun p hpV ↦ ?_) r
      · have hv := (hvalue k).2.2 ((φ k).toFun p.1)
        have hz : p.1 ∈ closedDisc := hpV.1.1
        change componentStructure D X (normalizedQuadrilateralAt (θ k)).val DiscAutomorphism.refl x₀
          (quadGauge g (Pa k,p.1),p.2) = componentStructure D X (ds k) (φ k) x₀ p
        rw [hpθ k, hforwardAt k hz]
        unfold componentStructure
        rw [show DiscAutomorphism.refl.toFun (((φ k).trans (A k)).toFun p.1) =
          (A k).toFun ((φ k).toFun p.1) from rfl]
        change (D.polygonData 3 X (ds k)).complexStructure ((φ k).toFun p.1) =
          (D.polygonData 3 X (es k)).complexStructure ((A k).toFun ((φ k).toFun p.1)) at hv
        rw [← hv]
      · have hv := hvalue₀.2.2 p.1
        have hz : p.1 ∈ closedDisc := hpV.1.1
        change componentStructure D X (normalizedQuadrilateralAt θ₀).val DiscAutomorphism.refl x₀
          (quadGauge g (P₀,p.1),p.2) = componentStructure D X d DiscAutomorphism.refl x₀ p
        rw [hpθ₀, hforward₀At hz]
        unfold componentStructure
        change (D.polygonData 3 X d).complexStructure p.1 =
          (D.polygonData 3 X e).complexStructure (f.toFun p.1) at hv
        simp only [DiscAutomorphism.refl, id_eq]
        rw [← hv]

/-- The full stable V4 branch with four-marked parents, including the
triangle limits and the four-marked limits of the same geometry. -/
theorem twoInputFloerGeometry_quadrilateralConsistency {m : ℕ} (hm : 1 ≤ m)
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X : Fin 4 → O) (Y : Fin (m + 2) → O)
    (hD : QuadrilateralSmoothDomainDependence (twoInputFloerGeometry P J hJ degree interior) X)
    (ds : ℕ → PolygonDomain 3) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2)) (hφ : ComponentLimit X Y ds d φ π) :
    StableComponentConvergence (twoInputFloerGeometry P J hJ degree interior) X Y ds d φ π := by
  have hcard : m + 2 ≤ 4 := by simpa using Fintype.card_le_of_surjective π hφ.1
  have hcase : m = 1 ∨ m = 2 := by omega
  rcases hcase with rfl | rfl
  · exact twoInputFloerGeometry_quadrilateralStableConsistency_marked P J hJ degree interior X Y ds d φ π hφ
  · exact twoInputFloerGeometry_quadrilateralInteriorConsistency P J hJ degree interior X Y hD ds d φ π hφ

end JainFirst.Floer.V4
