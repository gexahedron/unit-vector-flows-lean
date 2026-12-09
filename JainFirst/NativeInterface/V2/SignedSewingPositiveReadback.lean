module

public import JainFirst.NativeInterface.V2.SignedTraceAgreement
public import JainFirst.NativeInterface.V2.SignedSewingFromGerms
import all JainFirst.NativeInterface.V2.SignedSewingFromGerms
import all JainFirst.NativeInterface.V2.SignedCompatibleStructureExtension

/-! The positive fields determine every overlap value of local signed
sewing extensions on the nonnegative trace. -/

open Bundle Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {q b m n : ℕ}
  {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {J₀ : SmoothAlmostComplexStructure I M}

local notation "Source" => (SewingParameters q b × ℂ)
local notation "Positive" => (Set.ofPred (fun a : Source ↦ SewingPositive (Prod.fst a)))
local notation "Nodal" => (Set.ofPred (fun a : Source ↦ SewingNodal (Prod.fst a)))
local notation "Trace" => sewingNonnegativeTrace q b

variable (D : Geometry (form := form) L) (C : SewingPatch O q b n m)

/-- The two real coefficient values of the literal parent pullback. -/
def sewingPositiveHamiltonians (a : Source) (x : M) : ℝ × ℝ :=
  (sewingPullback D C a.1 a.2 1 x,sewingPullback D C a.1 a.2 Complex.I x)

/-- The real coefficient values on the actual component at zero sewing. -/
def sewingNodalHamiltonians (a : Source) (x : M) : ℝ × ℝ :=
  let Q := D.polygonData m C.componentLabels (C.componentDomain a.1)
  (Q.hamiltonianReal a.2 x,Q.hamiltonianImag a.2 x)

/-- The parent's almost complex datum viewed in the actual local patch. -/
def sewingPositiveStructure (a : Source) : SmoothAlmostComplexStructure I M :=
  (D.polygonData n C.parentLabels (C.parentDomain a.1)).complexStructure (C.embed a.1 a.2)

/-- The almost complex datum on the actual component at zero sewing. -/
def sewingNodalStructure (a : Source) : SmoothAlmostComplexStructure I M :=
  (D.polygonData m C.componentLabels (C.componentDomain a.1)).complexStructure a.2

private def fixedFrameStructure (J : SmoothAlmostComplexStructure I M) (x : M) : E →L[ℝ] E :=
  ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) x x x x (J.toEndomorphism x)

omit [FiniteDimensional ℝ E] in
private theorem fixedFrameStructure_injective :
    Injective (fixedFrameStructure (I := I) (M := M)) := by
  intro J K h
  apply SmoothAlmostComplexStructure.toEndomorphism_injective
  apply ContMDiffSection.ext
  intro x
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  have hEq := congrFun h x
  change fixedFrameStructure J x = fixedFrameStructure K x at hEq
  unfold fixedFrameStructure at hEq
  rw [ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hx,
    ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv hx] at hEq
  exact (e.continuousLinearEquivAt ℝ x hx).conjContinuousAlgEquiv.injective hEq

omit [FiniteDimensional ℝ E] in
private theorem fixedFrameStructure_continuousOn {S : Set Source}
    {J : Source → SmoothAlmostComplexStructure I M}
    (hJ : SignedSourcePartition.SmoothSignedStructures J S) (x : M) :
    ContinuousOn (fun a ↦ fixedFrameStructure (J a) x) S := by
  intro a ha
  let F (r : Source × M) := TotalSpace.mk' (E →L[ℝ] E)
    (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) r.2
    ((J r.1).toEndomorphism r.2)
  have hAt : ContMDiffWithinAt ((𝓘(ℝ,Source)).prod I)
      (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞ F (S ×ˢ univ) (a,x) :=
    hJ (a,x) ⟨ha,mem_univ x⟩
  have hCoord := ((contMDiffWithinAt_hom_bundle F).1 hAt).2
  have hIncl : ContMDiff 𝓘(ℝ,Source) ((𝓘(ℝ,Source)).prod I) ∞ (fun r : Source ↦ (r,x)) :=
    contMDiff_id.prodMk contMDiff_const
  have hMaps : MapsTo (fun r : Source ↦ (r,x)) S (S ×ˢ univ) :=
    fun r hr ↦ ⟨hr,mem_univ x⟩
  have h := hCoord.comp a (hIncl a).contMDiffWithinAt hMaps
  exact h.continuousWithinAt

/-- Actual local models for the common positive fields and their own nodal
center suffice to construct all signed fields required by sewing compatibility. -/
theorem sewingCompatible_of_positiveSignedGerms (h₀ : form.Compatible J₀)
    (hApproach : ∀ a ∈ C.region ∩ Trace, ∃ seq : ℕ → Source,
      Tendsto seq atTop (𝓝 a) ∧ ∀ᶠ k in atTop, seq k ∈ C.region ∩ Positive)
    (hK : ∀ a ∈ C.region ∩ Trace, ∃ (W : Set Source) (R : Source → M → ℝ × ℝ),
      IsOpen W ∧ a ∈ W ∧
      ContMDiffOn ((𝓘(ℝ,Source)).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun p : Source × M ↦ R p.1 p.2) ((W ∩ C.region) ×ˢ univ) ∧
      EqOn R (sewingPositiveHamiltonians D C) (W ∩ (C.region ∩ Positive)) ∧
      (a ∈ Nodal → R a = sewingNodalHamiltonians D C a))
    (hJ : ∀ a ∈ C.region ∩ Trace,
      ∃ (W : Set Source) (R : Source → SmoothAlmostComplexStructure I M),
        IsOpen W ∧ a ∈ W ∧
        ((∀ p ∈ W ∩ C.region, form.Compatible (R p)) ∧
          SignedSourcePartition.SmoothSignedStructures R (W ∩ C.region)) ∧
        EqOn R (sewingPositiveStructure D C) (W ∩ (C.region ∩ Positive)) ∧
        (a ∈ Nodal → R a = sewingNodalStructure D C a))
    (hThin : ∀ p z, (p,z) ∈ C.thin → SewingPositive p →
      let Q := D.polygonData m C.componentLabels (C.componentDomain p)
      (∀ v x, sewingPullback D C p z v x = oneForm Q z v x) ∧
      sewingPositiveStructure D C (p,z) = Q.complexStructure z) : SewingCompatible D C := by
  let SmoothK (R : Source → M → ℝ × ℝ) (S : Set Source) : Prop :=
    ContMDiffOn ((𝓘(ℝ,Source)).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun p : Source × M ↦ R p.1 p.2) (S ×ˢ univ)
  have hKCont {R : Source → M → ℝ × ℝ} {S : Set Source} (h : SmoothK R S) (x : M) :
      ContinuousOn (fun r ↦ R r x) S := by
    have hIncl : Continuous (fun r : Source ↦ (r,x)) := continuous_id.prodMk continuous_const
    exact h.continuousOn.comp hIncl.continuousOn (fun _ hr ↦ ⟨hr,mem_univ x⟩)
  let SmoothJ (R : Source → SmoothAlmostComplexStructure I M) (S : Set Source) : Prop :=
    (∀ a ∈ S, form.Compatible (R a)) ∧ SignedSourcePartition.SmoothSignedStructures R S
  have hJCont {R : Source → SmoothAlmostComplexStructure I M} {S : Set Source} (h : SmoothJ R S) :
      ∀ x, ContinuousOn (fun a ↦ fixedFrameStructure (R a) x) S := fixedFrameStructure_continuousOn h.2
  obtain ⟨K,hKP,hKN,hKA⟩ := exists_sharedSignedTrace id injective_id (fun _ : M ↦ (0,0))
    (sewingPositiveHamiltonians D C) (sewingNodalHamiltonians D C)
    SmoothK hKCont hApproach hK
  obtain ⟨J,hJP,hJN,hJA⟩ := exists_sharedSignedTrace fixedFrameStructure fixedFrameStructure_injective J₀
    (sewingPositiveStructure D C) (sewingNodalStructure D C)
    SmoothJ hJCont hApproach hJ
  refine sewingCompatible_of_signedGerms h₀ D C K J ?_ ?_ ?_ ?_ hThin
  · intro a ha
    obtain ⟨W,R,hW,haW,hS,hEq⟩ := hKA a ha
    exact ⟨W,R,hW,haW,hS,fun p hp x ↦ congrFun (hEq hp) x⟩
  · intro a ha
    obtain ⟨W,R,hW,haW,hA,hEq⟩ := hJA a ha
    exact ⟨W,R,hW,haW,hA.1,hA.2,fun p hp ↦ hEq hp⟩
  · intro p z hr hp
    have ht : (p,z) ∈ C.region ∩ Trace := ⟨hr,fun e ↦ (hp e).le⟩
    exact ⟨fun x ↦ by rw [hKP ⟨ht,hp⟩]; exact ⟨rfl,rfl⟩, hJP ⟨ht,hp⟩⟩
  · intro p z hr hp
    have ht : (p,z) ∈ C.region ∩ Trace := ⟨hr,fun e ↦ le_of_eq (hp e).symm⟩
    exact ⟨fun x ↦ by rw [hKN ⟨ht,hp⟩]; exact ⟨rfl,rfl⟩, hJN ⟨ht,hp⟩⟩

end JainFirst.NativeInterface.V2
