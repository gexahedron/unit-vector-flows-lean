module

public import JainFirst.Floer.ConsecutiveBlockBodyFloerCore
public import JainFirst.Floer.V4.BodyStructureComponentLimits
public import JainFirst.Floer.AffineHarmonicBodyStructureGerms
public import JainFirst.Floer.ConsecutiveBlockCoherentData
public import JainFirst.NativeInterface.V2.AffineHarmonicThinBlockFields
public import JainFirst.NativeInterface.V2.AffineHarmonicThinPullbacks
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.Cards.NodesRescaling
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! Install the new compatible field in the same native coherent data. -/

open Complex Filter Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M} {J₀ : SmoothAlmostComplexStructure I M}
  (P : O → O → StripData form) (h₀ : form.Compatible J₀) (J : ℂ → SmoothAlmostComplexStructure I M)
  (hJ : ∀ q, form.Compatible (J q))
  (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun p : ℂ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))
  (D : FloerGeometry (form := form) L)

local notation "F" => blockBodyFloerGeometry P h₀ J hJ hJs D

theorem blockBodyFloerGeometry_seidelConsistency (hD : Floer.V4.SeidelConsistency D) :
    Floer.V4.SeidelConsistency (F) := by
  refine ⟨?_,?_⟩
  · simpa only [Floer.V4.StripEndGermEquivariance,blockBodyFloerGeometry_chart] using hD.1
  · intro n m hn hm X Y ds d φ π hφ
    have h := hD.2 n m hn hm X Y ds d φ π hφ
    refine ⟨?_,?_⟩
    · simpa only [Floer.V4.InheritedEndConsistency,blockBodyFloerGeometry_chart] using h.1
    · intro x₀ K hK hKS r
      refine ⟨?_,Floer.V4.componentStructure_tendsto_of_body_selection (F) P h₀ J hJ hJs hm hφ
        (fun k z _ ↦ congrFun (blockBodyFloerGeometry_structure P h₀ J hJ hJs D (by omega) X (ds k)) z)
        (fun z _ ↦ congrFun (blockBodyFloerGeometry_structure P h₀ J hJ hJs D (by omega) Y d) z)
        x₀ K hK hKS r⟩
      simpa only [Floer.V4.componentHamiltonian,blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag]
        using (h.2 x₀ K hK hKS r).1

private theorem blockBodyFloerGeometry_oneForm {n : ℕ} (X : Fin (n+1) → O) (d : PolygonDomain n)
    (z v : ℂ) (x : M) :
    oneForm ((F).polygonData n X d) z v x = oneForm (D.polygonData n X d) z v x := by
  simp only [oneForm,blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag]

private theorem blockBodyFloerGeometry_sewingPullback {q b n m : ℕ}
    (C : SewingPatch O q b n m) (p : SewingParameters q b) (z v : ℂ) (x : M) :
    sewingPullback (F) C p z v x = sewingPullback D C p z v x := by
  exact blockBodyFloerGeometry_oneForm P h₀ J hJ hJs D _ _ _ _ _

omit [FiniteDimensional ℝ E] in
private theorem bodyTree_stripLabels (T : DomainTree O) (v : Fin (T.edges+1)) :
    (fun i ↦ P (T.punctureLabels v i).1 (T.punctureLabels v i).2) = pathStripData P (T.labels v) := by
  funext i
  cases i using Fin.cases <;> rfl

set_option maxHeartbeats 3600000 in
/-- At every point of the full declared thin region, the selected compatible field
is the same ordered pair in calibrated angular time. -/
theorem blockBodyFloerGeometry_harmonicThin
    (hK : ∀ n (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n),
      (harmonicAffineEndRadii d hn).HamiltonianPlateaus (D.polygonData n X d) (pathStripData P X))
    (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges+1))
    (p : SewingParameters T.edges T.bodyCount) (z : ℂ)
    (hz : (p,z) ∈ (T.affineNormalizedCenteredSewingPatch hT v).thin) (hp : SewingPositive p) :
    sewingPositiveStructure (F) (T.affineNormalizedCenteredSewingPatch hT v) (p,z) =
      sewingNodalStructure (F) (T.affineNormalizedCenteredSewingPatch hT v) (p,z) := by
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  let q := T.affineHarmonicBodyCompressedParameters hT p
  let ds := T.bodyDomains hT q.2
  let X := T.affineParentLabels hT T.bodyCount
  let dP := (T.affineNormalizedBodyParent hT q).val
  let S (a : Fin (T.edges+1)) := (F).polygonData (T.arity a) (T.labels a) (ds a)
  have hArity : ∀ a, 2 ≤ T.arity a := hT.1
  have hH (a : Fin (T.edges+1)) : (R q.2 a).HamiltonianPlateaus (S a)
      (fun i ↦ P (T.punctureLabels a i).1 (T.punctureLabels a i).2) := by
    have h := hK (T.arity a) (hArity a) (T.labels a) (ds a)
    have hProfile : (harmonicAffineEndRadii (ds a) (hArity a)).HamiltonianPlateaus (S a) (pathStripData P (T.labels a)) := by
      refine ⟨?_,?_⟩
      · intro i w hw ht x
        ext u
        simpa only [S,PolygonData.hamiltonianForm_apply,blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag]
          using congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A u) (h.input i hw ht x)
      · intro w hw ht x
        ext u
        simpa only [S,PolygonData.hamiltonianForm_apply,blockBodyFloerGeometry_real,blockBodyFloerGeometry_imag]
          using congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A u) (h.output hw ht x)
    exact (bodyTree_stripLabels P T a).symm ▸ hProfile
  have hS (a : Fin (T.edges+1)) : (R q.2 a).StructurePlateaus (S a)
      (fun i ↦ P (T.punctureLabels a i).1 (T.punctureLabels a i).2) := by
    have hProfile := blockBodyFloerGeometry_structurePlateaus P h₀ J hJ hJs D (hArity a) (T.labels a) (ds a)
    exact (bodyTree_stripLabels P T a).symm ▸ hProfile
  have hQ : ds v = C.componentDomain p := by
    rw [T.affineNormalizedCenteredSewingPatchWith_component hT R v p]
    unfold ds
    rw [T.affineBodyCompressedParametersWith_body hT R p]
  have hy : C.embed p z ∈ dP.surface :=
    (T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp).2.2.2 hz.1
  obtain ⟨e,hContains,_,hComponent⟩ :=
    T.affineNormalizedHarmonicThin_profile hT p hp (fun a : O × O ↦ P a.1 a.2) S hH hS v hz
  let N := T.affineNormalizedHarmonicCollar hT p hp e
  let B := N.blockInterval
  have hOne : blockMask (finiteCoordinate dP) B (outputHalfPlaneCoordinate dP (C.embed p z)) = 1 :=
    T.affineNormalizedHarmonicCollar_blockMask_eq_one hT p hp e hy hContains
  change ((F).polygonData T.sewnArity X dP).complexStructure (C.embed p z) =
    ((F).polygonData (T.arity v) (T.labels v) (C.componentDomain p)).complexStructure z
  rw [blockBodyFloerGeometry_structure P h₀ J hJ hJs D (T.sewnArity_stable hT),
    blockBodyStructure_eq_neck P X h₀ J hJ dP hy B hOne]
  have hPair : blockPairData P X B = P (N.orderedLabels X).1 (N.orderedLabels X).2 := rfl
  have hFirst : B.first = N.first := rfl
  rw [hPair,hFirst]
  exact hComponent.symm.trans (congrArg (fun d : Domain (T.arity v) ↦
    ((F).polygonData (T.arity v) (T.labels v) d).complexStructure z) hQ)

set_option maxHeartbeats 3200000 in
/-- Keep the old covector germs and install the actual compatible body field in the
same full signed patches and their exact thin agreements. -/
theorem blockBodyFloerGeometry_harmonicAtlas_sewingCompatible
    (hD : ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      SewingCompatible D C)
    (hK : ∀ n (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n),
      (harmonicAffineEndRadii d hn).HamiltonianPlateaus (D.polygonData n X d) (pathStripData P X)) :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      SewingCompatible (F) C := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  have hMem : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  obtain ⟨A,B,_,hA,hB,_,hPos,hNode,hThin⟩ := hD _ _ _ _ C hMem
  refine sewingCompatible_of_positiveSignedGerms (F) C h₀ ?_ ?_ ?_ ?_
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨seq,hseq,hpos,_,hRegion⟩ := T.affineNormalizedCenteredSewingPatchWith_fixedBody_positive_sequence
      hT R ((harmonicCenteredRadiiProfile O).regular T hT) v p z hp hz
    exact ⟨fun k ↦ (seq k,z),hseq.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun k ↦ ⟨hRegion k,hpos k⟩⟩
  · intro a ha
    refine ⟨univ,fun p x ↦ (A p x,B p x),isOpen_univ,mem_univ _,?_,?_,?_⟩
    · simpa only [univ_inter] using hA.prodMk_space hB
    · intro p hp
      funext x
      obtain ⟨hR,hI⟩ := (hPos p.1 p.2 hp.2.1 hp.2.2).1 x
      exact Prod.ext (hR.trans (blockBodyFloerGeometry_sewingPullback P h₀ J hJ hJs D C p.1 p.2 1 x).symm)
        (hI.trans (blockBodyFloerGeometry_sewingPullback P h₀ J hJ hJs D C p.1 p.2 Complex.I x).symm)
    · intro h
      funext x
      obtain ⟨hR,hI⟩ := (hNode a.1 a.2 ha.1 h).1 x
      apply Prod.ext
      · exact hR.trans (congrFun (congrFun
          (blockBodyFloerGeometry_real P h₀ J hJ hJs D C.componentLabels (C.componentDomain a.1)) a.2) x).symm
      · exact hI.trans (congrFun (congrFun
          (blockBodyFloerGeometry_imag P h₀ J hJ hJs D C.componentLabels (C.componentDomain a.1)) a.2) x).symm
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    exact T.affineHarmonicBodyStructure_signed_germ hT (F) P h₀ J hJ hJs
      (fun _ hn X d z _ ↦ congrFun (blockBodyFloerGeometry_structure P h₀ J hJ hJs D hn X d) z)
      v p z hp hz
  · intro p z hz hp
    refine ⟨fun w x ↦ ?_,blockBodyFloerGeometry_harmonicThin P h₀ J hJ hJs D hK T hT v p z hz hp⟩
    rw [blockBodyFloerGeometry_sewingPullback,blockBodyFloerGeometry_oneForm]
    exact (hThin p z hz hp).1 w x

set_option maxHeartbeats 1600000 in
/-- The same actual atlas and all eight native conditions remain valid after the
compatible interior variation. -/
theorem blockBodyFloerGeometry_coherent
    (hD : NativeInterface.Coherent D (affineNormalizedCenteredAtlas O) (fun _ ↦ J₀))
    (hPair : D.pairData = P)
    (hChart : ∀ n (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n) (i : Fin (n+1)) p,
      p ∈ endHalfStrip (decide (i = 0)) →
      ((D.polygonData n X d).endChart i).toFun p = ((harmonicAffineEndRadii d hn).chart i).toFun p)
    (hK : ∀ n (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n),
      (harmonicAffineEndRadii d hn).HamiltonianPlateaus (D.polygonData n X d) (pathStripData P X)) :
    NativeInterface.Coherent (F) (affineNormalizedCenteredAtlas O) (fun _ ↦ J₀) := by
  obtain ⟨hEnd,hBoundary,hJBoundary,hEquiv,hSmooth,hSeidel,_,hSew⟩ := hD
  have hEndJ (a b : O) (t : ℝ) (ht : t = 0 ∨ t = 1) :
      (P a b).complexStructure.freezeSmooth t = J₀ := by
    apply SmoothAlmostComplexStructure.toEndomorphism_injective
    apply ContMDiffSection.ext
    intro x
    rw [UnaryStrip.freezeSmooth_endomorphism]
    rcases ht with rfl | rfl
    · simpa only [hPair] using hJBoundary.1 a b x
    · simpa only [hPair] using hJBoundary.2.1 a b x
  have hF := blockBodyFloerGeometry_smoothDomainDependence P h₀ J hJ hJs D hSmooth
  exact ⟨blockBodyFloerGeometry_matchesEnds P h₀ J hJ hJs D hEnd hPair hChart,
    blockBodyFloerGeometry_zeroBoundaryPerturbation P h₀ J hJ hJs D hBoundary,
    blockBodyFloerGeometry_boundaryStructures P h₀ J hJ hJs D hJBoundary hEndJ,
    blockBodyFloerGeometry_positiveAutEquivariance P h₀ J hJ hJs D hEquiv,hF,
    blockBodyFloerGeometry_seidelConsistency P h₀ J hJ hJs D hSeidel,
    Floer.V4.boundaryNodeConsistency_of_smoothDomainDependence (F) hF,
    blockBodyFloerGeometry_harmonicAtlas_sewingCompatible P h₀ J hJ hJs D hSew hK⟩

end JainFirst.NativeInterface.V2

