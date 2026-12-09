module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveTailCutoffTopological
public import JainFirst.Unconditional.Gluing.NativeConvergenceTail

/-! The actual positive class-fibre gluing collars, with one common cutoff in
their original neck coordinates. No assumption about disc or interior limits
enters the positive separation argument. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a,DiscClass (L a) → ℤ} {n : ℕ} {X : Fin (n+1) → O}
  {x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))} {B : NativeInterface.RelativeClass L}

/-- No new face carrier: this is the positive-tag subtype of the same
published admissible class fibre. -/
abbrev PositiveFacesOfClass (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ a,DiscClass (L a) → ℤ)
    (X : Fin (n+1) → O) (x : ∀ i : Fin n,D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) :=
  {f : FacesOfClass D J μ X x z B // ∃ p : Floer.V2.PositiveBroken D X x z,
    f.val = Sum.inl p}

variable (F : FaceBuildings D J μ)
local notation "Pos" => PositiveFacesOfClass D J μ X x z B
local notation "Q" => D.OneDimensionalPolygons X x z B

/-- The given original positive neck families have disjoint tails beyond one
cutoff in their unchanged length coordinate; the exact native convergence
criterion remains true on that common tail. -/
theorem common_disjoint_cutoff_for_given_positive_native_necks
    [Finite (FacesOfClass D J μ X x z B)]
    (N : Pos → ℝ) (glue : Pos → ℝ → Q)
    (hInj : ∀ f, InjOn (glue f) (Ioi (N f)))
    (hCrit : ∀ (f : Pos) (seq : ℕ → Q),
      nativeConv F X x z B seq (Sum.inr f.val) ↔
        ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ r, N f < r ∧ R₁ < r ∧ glue f r = seq m)
    (hUnique : ∀ (seq : ℕ → Q) (f g : Pos),
      nativeConv F X x z B seq (Sum.inr f.val) →
      nativeConv F X x z B seq (Sum.inr g.val) → f.val = g.val) :
    ∃ R : ℝ, 0 < R ∧ (∀ f, N f < R) ∧
      Pairwise (fun f g ↦ Disjoint (glue f '' Ioi R) (glue g '' Ioi R)) ∧
      Injective (fun pair : Pos × Ioi R ↦ glue pair.1 pair.2.val) ∧
      ∀ (f : Pos) (seq : ℕ → Q),
        nativeConv F X x z B seq (Sum.inr f.val) ↔
          ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ r, R < r ∧ R₁ < r ∧ glue f r = seq m := by
  let cv := fun (seq : ℕ → Q) (f : Pos) ↦ nativeConv F X x z B seq (Sum.inr f.val)
  have hForward (f : Pos) (r : ℕ → ℝ) (hr : ∀ m,N f < r m)
      (hLong : Tendsto r atTop atTop) : cv (fun m ↦ glue f (r m)) f := by
    apply (hCrit f _).2
    intro T
    exact (hLong.eventually (eventually_gt_atTop T)).mono fun m hm ↦ ⟨r m,hr m,hm,rfl⟩
  have hUni (seq : ℕ → Q) (f g : Pos) (hf : cv seq f) (hg : cv seq g) : f = g :=
    Subtype.ext (hUnique seq f g hf hg)
  obtain ⟨R,hR,hStarts,hDis,hOne⟩ :=
    finite_common_disjoint_positive_neck_tails N glue cv hForward hUni hInj
  refine ⟨R,hR,hStarts,hDis,hOne,?_⟩
  intro f seq
  constructor
  · intro h R₁
    exact (((hCrit f seq).1 h) (max R R₁)).mono fun _ ⟨r,_,hLong,he⟩ ↦
      ⟨r,(le_max_left _ _).trans_lt hLong,(le_max_right _ _).trans_lt hLong,he⟩
  · intro h
    apply (hCrit f seq).2
    intro R₁
    exact (h R₁).mono fun _ ⟨r,hr,hLong,he⟩ ↦ ⟨r,(hStarts f).trans hr,hLong,he⟩

/-- Use the exact accepted gluing family at each given positive face. A
single common original length detects every such native limit and the
tagged long-neck family is injective. This is not a uniqueness theorem
for native limits, nor an assertion about stationary disc faces. -/
theorem exists_common_disjoint_positive_class_fibre_gluing_necks
    [Finite (FacesOfClass D J μ X x z B)]
    (hGluing : ∀ f : Pos, GluingAtFace F f.val)
    (hUnique : ∀ (seq : ℕ → Q) (f g : Pos),
      nativeConv F X x z B seq (Sum.inr f.val) →
      nativeConv F X x z B seq (Sum.inr g.val) → f.val = g.val) :
    ∃ (N : Pos → ℝ) (glue : Pos → ℝ → Q) (R : ℝ),
      0 < R ∧ (∀ f, 0 < N f ∧ N f < R) ∧
      (∀ f, ContinuousOn (glue f) (Ioi R)) ∧
      Pairwise (fun f g ↦ Disjoint (glue f '' Ioi R) (glue g '' Ioi R)) ∧
      Injective (fun pair : Pos × Ioi R ↦ glue pair.1 pair.2.val) ∧
      ∀ (f : Pos) (seq : ℕ → Q),
        nativeConv F X x z B seq (Sum.inr f.val) ↔
          ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ r, R < r ∧ R₁ < r ∧ glue f r = seq m := by
  unfold GluingAtFace at hGluing
  choose N hN glue hCont hInj hCrit using hGluing
  obtain ⟨R,hR,hStarts,hDis,hOne,hConv⟩ :=
    common_disjoint_cutoff_for_given_positive_native_necks F N glue hInj hCrit hUnique
  exact ⟨N,glue,R,hR,fun f ↦ ⟨hN f,hStarts f⟩,
    (fun f ↦ (hCont f).mono (Ioi_subset_Ioi (hStarts f).le)),hDis,hOne,hConv⟩

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.common_disjoint_cutoff_for_given_positive_native_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.common_disjoint_cutoff_for_given_positive_native_necks

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.exists_common_disjoint_positive_class_fibre_gluing_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.exists_common_disjoint_positive_class_fibre_gluing_necks
