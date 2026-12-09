module

public import JainFirst.Pairwise.CollaredSurgeryHandle

@[expose] public section

/-! # Relative compression onto the actual external end of the collared domain -/

namespace JainFirst.Pairwise.DoubleMappingCylinder
noncomputable section
open Set Topology
open scoped unitInterval ContinuousMap

universe u v w
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {A : Type w} [TopologicalSpace A] {f : C(A, X)} {g : C(A, Y)}

/-- The external left end is the product collar at coordinate zero. -/
def externalLeft (f : C(A, X)) (g : C(A, Y)) : C(X, Collared f g) :=
  ⟨fun x => left (collarAttach f) (collarAttach g) (x,0), by fun_prop⟩

theorem isEmbedding_externalLeft : IsEmbedding (externalLeft f g) :=
  isClosedEmbedding_left.isEmbedding.comp (isEmbedding_prodMkLeft (0 : I))

def externalLeftHomeomorph (f : C(A, X)) (g : C(A, Y)) :
    X ≃ₜ range (externalLeft f g) := isEmbedding_externalLeft.toHomeomorph

theorem externalLeft_subset : range (externalLeft f g) ⊆
    leftOpen (collarAttach f) (collarAttach g) := by
  rintro _ ⟨x,rfl⟩
  exact left_end_subset (mem_range_self (x,0))

/-- Recover the end-collar coordinates after the already constructed handle slide. -/
def leftCollarCoordinates (f : C(A, X)) (g : C(A, Y)) :
    C(leftOpen (collarAttach f) (collarAttach g), X × I) :=
  (⟨(leftHomeomorph (collarAttach f) (collarAttach g)).symm,
    (leftHomeomorph (collarAttach f) (collarAttach g)).symm.continuous⟩ :
      C(range (left (collarAttach f) (collarAttach g)),X × I)).comp
    ⟨fun q => ⟨leftRetraction (collarAttach f) (collarAttach g) q,leftRetraction_mem q⟩,
      by
        exact Continuous.subtype_mk
          (continuous_subtype_val.comp (leftRetraction (collarAttach f) (collarAttach g)).continuous) _⟩

theorem left_leftCollarCoordinates (q : leftOpen (collarAttach f) (collarAttach g)) :
    left (collarAttach f) (collarAttach g) (leftCollarCoordinates f g q) =
      (leftRetraction (collarAttach f) (collarAttach g) q : Collared f g) := by
  exact congrArg (fun z : range (left (collarAttach f) (collarAttach g)) => (z : Collared f g))
    ((leftHomeomorph (collarAttach f) (collarAttach g)).apply_symm_apply
      ⟨leftRetraction (collarAttach f) (collarAttach g) q,leftRetraction_mem q⟩)

theorem leftCollarCoordinates_left (p : X × I) :
    leftCollarCoordinates f g
      ⟨left (collarAttach f) (collarAttach g) p,left_end_subset (mem_range_self p)⟩ = p := by
  apply left_injective (f := collarAttach f) (g := collarAttach g)
  rw [left_leftCollarCoordinates]
  exact congrArg Subtype.val
    (((leftDeformation (collarAttach f) (collarAttach g)).fst_eq_snd
      (mem_range_self p)).symm)

/-- Linear contraction of a product collar towards its external end. -/
def externalTime : C(I × I, I) :=
  ⟨fun p => Icc.convexComb p.2 0 p.1,
    (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp
      (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))⟩

@[simp] theorem externalTime_start (s : I) : externalTime (0,s) = s := by simp [externalTime]
@[simp] theorem externalTime_finish (s : I) : externalTime (1,s) = 0 := by simp [externalTime]
@[simp] theorem externalTime_external (t : I) : externalTime (t,0) = 0 := by simp [externalTime]

/-- The second stage stays entirely inside the actual left product collar. -/
def externalDeformationMap (f : C(A, X)) (g : C(A, Y)) :
    C(I × leftOpen (collarAttach f) (collarAttach g),
      leftOpen (collarAttach f) (collarAttach g)) :=
  ⟨fun p => ⟨left (collarAttach f) (collarAttach g)
      ((leftCollarCoordinates f g p.2).1,
        externalTime (p.1,(leftCollarCoordinates f g p.2).2)),
      left_end_subset (mem_range_self _)⟩, by
    apply Continuous.subtype_mk
    exact (left (collarAttach f) (collarAttach g)).continuous.comp
      ((continuous_fst.comp ((leftCollarCoordinates f g).continuous.comp continuous_snd)).prodMk
        (externalTime.continuous.comp
          (continuous_fst.prodMk
            (continuous_snd.comp ((leftCollarCoordinates f g).continuous.comp continuous_snd)))))⟩

def externalRetraction (f : C(A, X)) (g : C(A, Y)) :
    C(leftOpen (collarAttach f) (collarAttach g),leftOpen (collarAttach f) (collarAttach g)) :=
  ⟨fun q => externalDeformationMap f g (1,q),by fun_prop⟩

theorem externalRetraction_mem (q : leftOpen (collarAttach f) (collarAttach g)) :
    (externalRetraction f g q : Collared f g) ∈ range (externalLeft f g) := by
  refine ⟨(leftCollarCoordinates f g q).1,?_⟩
  change left (collarAttach f) (collarAttach g) (_,0) =
    left (collarAttach f) (collarAttach g) (_,externalTime (1,_))
  rw [externalTime_finish]

/-- The handle slide followed by the collar contraction fixes the external
end at every time. This directly controls based loops on that end. -/
def externalDeformation (f : C(A, X)) (g : C(A, Y)) :
    (ContinuousMap.id (leftOpen (collarAttach f) (collarAttach g))).HomotopyRel
      (externalRetraction f g) (Subtype.val ⁻¹' range (externalLeft f g)) := by
  let H₁ : (ContinuousMap.id (leftOpen (collarAttach f) (collarAttach g))).HomotopyRel
      (leftRetraction (collarAttach f) (collarAttach g))
        (Subtype.val ⁻¹' range (externalLeft f g)) :=
    { (leftDeformation (collarAttach f) (collarAttach g)).toHomotopy with
      prop' := fun t q hq => by
        apply (leftDeformation (collarAttach f) (collarAttach g)).eq_fst t
        obtain ⟨x,hx⟩ := hq
        exact ⟨(x,0),hx⟩ }
  let H₂ : (leftRetraction (collarAttach f) (collarAttach g)).HomotopyRel
      (externalRetraction f g) (Subtype.val ⁻¹' range (externalLeft f g)) :=
    { toContinuousMap := externalDeformationMap f g
      map_zero_left := fun q => by
        apply Subtype.ext
        change left (collarAttach f) (collarAttach g) (_,externalTime (0,_)) = _
        rw [externalTime_start]
        exact left_leftCollarCoordinates q
      map_one_left := fun _ => rfl
      prop' := fun t q hq => by
        obtain ⟨x,hx⟩ := hq
        have hq' : q =
            ⟨left (collarAttach f) (collarAttach g) (x,0),left_end_subset (mem_range_self _)⟩ :=
          Subtype.ext hx.symm
        subst q
        apply Subtype.ext
        change left (collarAttach f) (collarAttach g)
            ((leftCollarCoordinates f g _).1, externalTime (t,(leftCollarCoordinates f g _).2)) = _
        rw [leftCollarCoordinates_left,externalTime_external]
        have he := left_leftCollarCoordinates (f := f) (g := g)
          (⟨left (collarAttach f) (collarAttach g) (x,0),left_end_subset (mem_range_self _)⟩ :
            leftOpen (collarAttach f) (collarAttach g))
        rw [leftCollarCoordinates_left] at he
        exact he }
  exact H₁.trans H₂

/-- Explicit contraction of a product interval, used on the complete sphere collar. -/
def productIntervalEquiv (Y : Type*) [TopologicalSpace Y] : (Y × I) ≃ₕ Y where
  toFun := ⟨Prod.fst,continuous_fst⟩
  invFun := ⟨fun y => (y,0),by fun_prop⟩
  left_inv := ⟨{
    toContinuousMap := ⟨fun p => (p.2.1,Icc.convexComb 0 p.2.2 p.1), by
      apply Continuous.prodMk
      · exact continuous_fst.comp continuous_snd
      · exact (Icc.continuous_convexComb_prod (a := 0) (b := 1)).comp
          (continuous_const.prodMk
            ((continuous_snd.comp continuous_snd).prodMk continuous_fst))⟩
    map_zero_left := fun p => by simp
    map_one_left := fun p => by simp }⟩
  right_inv := by rfl

end
end JainFirst.Pairwise.DoubleMappingCylinder
