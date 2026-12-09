module

public import JainFirst.Floer.SignedProjectiveBodyComponents
public import JainFirst.Floer.SignedProjectiveBodyReadback
public import JainFirst.Floer.ConsecutiveBlockCoreCompactModels
public import JainFirst.Floer.V4.BlockStructureComponentLimits
import all JainFirst.Floer.V4.HamiltonianGaugeTransport
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.SignedProjectiveBodyStructures
import all JainFirst.Floer.ConsecutiveBlockCoreTreeReadback
import all JainFirst.Floer.ConsecutiveBlockCalibratedMasks
import all JainFirst.NativeInterface.V2.SingleComponentClusterBlocks
import all JainFirst.Floer.Disc

/-! All-order V4 compatibility for the actual compatible profiles in the full polygon bodies. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n m : ℕ} {d : PolygonDomain m} {ds : ℕ → PolygonDomain n} {φ : ℕ → DiscAutomorphism}
  (L : ProjectiveCoreComponentLayout ds d φ) (P : O → O → StripData form) (X : Fin (n+1) → O)
  (h₀ : form.Compatible J₀) (J : ℂ → SmoothAlmostComplexStructure I M)
  (hJ : ∀ q, form.Compatible (J q))
  (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun p : ℂ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))

local notation "A" => Fin n → ℂ

/-- The literal signed model of this observed component, with its actual ordered parent pairs. -/
def ProjectiveCoreComponentLayout.structureModel (p : A × ℂ) : SmoothAlmostComplexStructure I M :=
  signedBodyStructure h₀ (fun B ↦ blockPairData P X (L.block B)) L.block L.bodyBlock J hJ id
    (fun q : A × ℂ ↦ outputHalfPlaneCoordinate d q.2) p

include hJs in
/-- The model is smooth on a common tube of the actual limiting mark vector and any compact body. -/
theorem ProjectiveCoreComponentLayout.exists_structureModel_smoothNearCompact
    (hFirst : ∀ B, L.marks (L.block B).first = realBoundaryPoint (finiteCoordinate d B.first))
    (C : Set ℂ) (hC : IsCompact C) (hCS : C ⊆ d.surface) (x₀ : M) :
    ∃ (U : Set A) (V : Set ℂ), IsOpen U ∧ IsOpen V ∧ L.marks ∈ U ∧ C ⊆ V ∧
      ContDiffOn ℝ ∞ (fun p : A × (ℂ × E) ↦ inTangentCoordinates I I id id
        ((L.structureModel P X h₀ J hJ (p.1,p.2.1)).toEndomorphism)
        x₀ ((extChartAt I x₀).symm p.2.2)) (U ×ˢ ((d.surface ∩ V) ×ˢ (extChartAt I x₀).target)) := by
  let W (q : A × ℂ) := outputHalfPlaneCoordinate d q.2
  have hW (p : A × ℂ) (hp : p.2 ∈ d.surface) : ContDiffAt ℝ ∞ W p :=
    contDiffAt_outputHalfPlaneCoordinate (d := fun _ : A × ℂ ↦ d) contDiffAt_const contDiffAt_snd hp
  let G : Set (A × ℂ) := {p | signedBodyStructureGuards L.block L.bodyBlock id W p}
  have hAt (z : ℂ) (hz : z ∈ C) : G ∈ 𝓝 (L.marks,z) := by
    have hReg := signedBodyStructure_componentGuards L id W (L.marks,z) (hCS hz) rfl rfl hFirst
    exact signedBodyStructureGuards_eventually L.block L.bodyBlock id W continuousAt_id
      (hW (L.marks,z) (hCS hz)).continuousAt hReg
  have hI : ({L.marks} : Set A) ×ˢ C ⊆ interior G := by
    rintro ⟨q,z⟩ ⟨hq,hz⟩
    change q = L.marks at hq
    subst q
    exact mem_interior_iff_mem_nhds.2 (hAt z hz)
  obtain ⟨U,V,hU,hV,hU₀,hCV,hUV⟩ := generalized_tube_lemma isCompact_singleton hC isOpen_interior hI
  refine ⟨U,V,hU,hV,hU₀ (mem_singleton _),hCV,?_⟩
  let S := U ×ˢ (d.surface ∩ V)
  have hJoint : ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : (A × ℂ) × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) q.2
        ((L.structureModel P X h₀ J hJ q.1).toEndomorphism q.2)) (S ×ˢ univ) := by
    intro q hq
    have hReg : q.1 ∈ G := interior_subset (hUV ⟨hq.1.1,hq.1.2.2⟩)
    exact (signedBodyStructure_contMDiffAt h₀ _ L.block L.bodyBlock J hJ id W hJs contDiffAt_id
      (hW q.1 hq.1.2.1) hReg q.2).contMDiffWithinAt
  have hRead := structureFamily_contDiffOn_inTangentCoordinates (L.structureModel P X h₀ J hJ) S hJoint x₀
  let r (p : A × (ℂ × E)) : (A × ℂ) × E := ((p.1,p.2.1),p.2.2)
  have hr : ContDiff ℝ ∞ r :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  exact hRead.comp hr.contDiffOn (fun _ hp ↦ ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩)

end JainFirst.NativeInterface.V2

namespace JainFirst.Floer.V4

open NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M} {L : O → Set M}
  {n m : ℕ} {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
  {ds : ℕ → PolygonDomain (n+1)} {d : PolygonDomain (m+1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}

set_option maxHeartbeats 2800000 in
/-- The selected interior-compatible profiles satisfy the literal stable V4 condition in
every original component witness gauge. -/
theorem componentStructure_tendsto_of_body_selection
    (D : FloerGeometry (form := form) L) (P : O → O → StripData form) (h₀ : form.Compatible J₀)
    (J : ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ q, form.Compatible (J q))
    (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : ℂ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))
    (hm : 1 ≤ m) (hφ : ComponentLimit X Y ds d φ π)
    (hP : ∀ k, EqOn ((D.polygonData (n+1) X (ds k)).complexStructure)
      (blockBodyStructure P X h₀ J hJ (ds k)) (ds k).surface)
    (hL : EqOn ((D.polygonData (m+1) Y d).complexStructure) (blockBodyStructure P Y h₀ J hJ d) d.surface)
    (x₀ : M) (K : Set (ℂ × E)) (hK : IsCompact K) (hKS : K ⊆ d.surface ×ˢ (extChartAt I x₀).target)
    (r : ℕ) :
    TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r (componentStructure D X (ds k) (φ k) x₀)
      (d.surface ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ r (componentStructure D Y d DiscAutomorphism.refl x₀)
        (d.surface ×ˢ (extChartAt I x₀).target)) atTop K := by
  let a := firstFiniteClusterIndex hφ.1 hφ.2.1 0
  let b := firstFiniteClusterIndex hφ.1 hφ.2.1 (Fin.last m)
  have ha : π a.succ = (0 : Fin (m+1)).succ := cluster_firstFiniteClusterIndex _ _ _
  have hb : π b.succ = (Fin.last m).succ := cluster_firstFiniteClusterIndex _ _ _
  have hab : a < b := (firstFiniteClusterIndex_le hφ.1 hφ.2.1 (cluster_lastFiniteClusterIndex _ _ 0)).trans_lt
    (componentLimit_lastFiniteClusterIndex_lt_first hφ (show (0 : Fin (m+1)) < Fin.last m by change 0 < m; omega))
  let g (k : ℕ) := ComponentCalibration.gauge hm d (ds k) a b hab
  apply componentStructure_tendsto_of_canonical_jets hm D X Y ds d g φ π
    (ComponentCalibration.gauge_componentLimit hm hφ hab ha hb) hφ x₀ ?_ K hK hKS r
  clear K hK hKS r
  intro K hK hKS r
  by_cases hKne : K.Nonempty
  · let S := d.surface ×ˢ (extChartAt I x₀).target
    let Z := Prod.fst '' K
    have hZS : Z ⊆ d.surface := by rintro _ ⟨p,hp,rfl⟩; exact (hKS hp).1
    obtain ⟨V₀,C,ε,hV₀,hZV,hC,hCS,hε,_,hMap⟩ :=
      compact_angularGauge_region d Z (hK.image continuous_fst) (hKne.image _) hZS
    have hVC : d.surface ∩ V₀ ⊆ C := by
      intro z hz
      have h := hMap (show ((0 : ℝ × ℂ),z) ∈ closedBall 0 ε ×ˢ (closedDisc ∩ V₀) from
        ⟨mem_closedBall_self hε.le,hz.1.1,hz.2⟩)
      rwa [angularGauge_zero] at h
    let W := S ∩ Prod.fst ⁻¹' V₀
    have hKW : K ⊆ W := fun _ hp ↦ ⟨hKS hp,hZV ⟨_,hp,rfl⟩⟩
    have hDiff (f : ℂ × E → E →L[ℝ] E) {p : ℂ × E} (hp : p ∈ K) :
        iteratedFDerivWithin ℝ r f W p = iteratedFDerivWithin ℝ r f S p :=
      iteratedFDerivWithin_inter_open (hV₀.preimage continuous_fst) (hKW hp).2
    have hUniq : UniqueDiffOn ℝ W := (d.uniqueDiffOn_surface.prod (uniqueDiffOn_extChartAt_target x₀)).inter
      (hV₀.preimage continuous_fst)
    let ℒ := componentLimit_projectiveBlockCoreLayout hm hφ
    let y (k : ℕ) := ComponentCalibration.coordinate d (ds k) a b
    let u (k : ℕ) (i : Fin (n+1)) := realBoundaryPoint (y k i)
    have hu : Tendsto u atTop (𝓝 ℒ.marks) := by
      rw [show ℒ.marks = componentProjectiveMarks d π from componentLimit_projectiveBlockCoreLayout_marks hm hφ]
      exact calibratedProjectiveMarks_tendsto hm hφ hab ha hb
    have hFirst := componentLimit_projectiveBlockCoreLayout_first hm hφ
    obtain ⟨U,V,hU,_,hMarks,hCV,hSmooth⟩ :=
      ℒ.exists_structureModel_smoothNearCompact P X h₀ J hJ hJs hFirst C hC hCS x₀
    have hWSub : W ⊆ (d.surface ∩ V) ×ˢ (extChartAt I x₀).target := fun _ hp ↦
      ⟨⟨hp.1.1,hCV (hVC ⟨hp.1.1,hp.2⟩)⟩,hp.1.2⟩
    let Q (p : (Fin (n+1) → ℂ) × (ℂ × E)) := inTangentCoordinates I I id id
      ((ℒ.structureModel P X h₀ J hJ (p.1,p.2.1)).toEndomorphism) x₀ ((extChartAt I x₀).symm p.2.2)
    have hJet := spatialJets_tendstoUniformlyOn_of_joint (G := Q) hU hMarks hu hUniq hK hKW
      (hSmooth.mono (prod_mono Subset.rfl hWSub)) r
    have hSurface := eventually_mapsTo_parentSurface_of_pulledPunctures ds d g π
      (ComponentCalibration.gauge_puncture_tendsto hm hφ hab ha hb) hC hCS
    obtain ⟨δ,hδ,hOmit⟩ := ℒ.exists_compact_discard C hC hCS
    have hUev := hu.eventually (closedBall_mem_nhds _ hδ)
    refine (hJet.congr ?_).congr_right ?_
    · filter_upwards [hSurface,hUev] with k hk hkU p hp
      have hEq : EqOn (fun q ↦ Q (u k,q)) (componentStructure D X (ds k) (g k) x₀) W := by
        intro q hq
        have hzC : q.1 ∈ C := hVC ⟨hq.1.1,hq.2⟩
        have hmapped := hk hzC
        let A := ComponentCalibration.affine hm d (ds k) a b hab
        have hFrame : outputHalfPlaneCoordinate (ds k) ((g k).toFun q.1) =
            (A.scale : ℂ) * outputHalfPlaneCoordinate d q.1 + (A.offset : ℂ) :=
          ComponentCalibration.gauge_outputHalfPlaneCoordinate hm d (ds k) a b hab (hCS hzC)
        have hX (i : Fin (n+1)) : finiteCoordinate (ds k) i = A.scale * y k i + A.offset := by
          simpa only [BoundaryAffine.apply,A,y] using (ComponentCalibration.affine_coordinate hm d (ds k) a b hab i).symm
        have hOrd : StrictMono (y k) := ComponentCalibration.coordinate_strictMono hm d (ds k) hab
        have hReal (i : Fin (n+1)) : id (u k) i = realBoundaryPoint (y k i) := rfl
        obtain ⟨hAngle,hBody⟩ := hOmit q.1 hzC (u k) hkU (y k) hOrd (fun _ ↦ rfl)
        have hAvoid : ∀ i, outputHalfPlaneCoordinate d q.1 ≠ (y k i : ℂ) :=
          calibrated_surface_coordinate_ne d (ds k) hm hab (hCS hzC) hmapped
        have hActual := signedBodyStructure_eq_positive h₀ J hJ P X (ds k) hmapped ℒ.block ℒ.bodyBlock id
          (fun q : (Fin (n+1) → ℂ) × ℂ ↦ outputHalfPlaneCoordinate d q.2) (u k,q.1) (y k)
          hOrd hReal A.scale_pos hFrame hX (hAngle hAvoid)
          (fun B hB ↦ hBody B (fun h ↦ hB (ℒ.bodyBlock_mem_range_iff.2 h)))
        change ℒ.structureModel P X h₀ J hJ (u k,q.1) = _ at hActual
        simp only [Q,componentStructure,hActual,hP k hmapped]
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r,hDiff _ hp]
    · intro p hp
      have hEq : EqOn (fun q ↦ Q (ℒ.marks,q)) (componentStructure D Y d DiscAutomorphism.refl x₀) W := by
        intro q hq
        have hActual := signedBodyStructure_eq_component ℒ id
          (fun q : (Fin (n+1) → ℂ) × ℂ ↦ outputHalfPlaneCoordinate d q.2) (ℒ.marks,q.1) hq.1.1
          rfl rfl hFirst P X Y h₀ J hJ (componentLimit_projectiveBlockCoreLayout_labels hm hφ)
        change ℒ.structureModel P X h₀ J hJ (ℒ.marks,q.1) = _ at hActual
        simp only [Q,componentStructure,DiscAutomorphism.refl,id_eq,hActual,hL hq.1.1]
      rw [iteratedFDerivWithin_congr hEq (hKW hp) r,hDiff _ hp]
  · rw [not_nonempty_iff_eq_empty.mp hKne]
    exact tendstoUniformlyOn_empty

end JainFirst.Floer.V4

