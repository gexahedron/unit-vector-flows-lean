module

public import JainFirst.SquareBoundaryExtension
public import JainFirst.DeterminantSquareDisk
public import TauCeti.Topology.VectorBundle.Smul

/-!
# Common-end sections in two framed squares

Nonzero line frames on two squares, equal on the two end faces, turn the
prescribed boundary sections into scalar paths. The explicit scalar extension
then constructs actual sections of the line with matching end values.
-/

@[expose] public noncomputable section

open Bundle Filter TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

variable {X : Type} [TopologicalSpace X] {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
  {Z : Type} [TopologicalSpace Z]

/-- Read a section in a nonzero line frame over the same base map. -/
def lineFrameCoefficient (g v : C(Z, C.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0)
    (hproj : ∀ z, (g z).proj = (v z).proj) : C(Z, ℂ) := by
  let a (z : Z) : ℂ := @Div.div ℂ inferInstance (g z).2 (v z).2
  have hread (z : Z) : g z = TotalSpace.mk' ℂ (v z).proj (a z • (v z).2) := by
    have he : g z = TotalSpace.mk' ℂ (g z).proj ((g z).2 : ℂ) := rfl
    rw [he]
    let r : ℂ := (g z).2
    let d : ℂ := (v z).2
    have hd : d ≠ 0 := hv z
    have ha : r = a z * d := (div_mul_cancel₀ r hd).symm
    exact (congrArg (fun x : X ↦ (⟨x, r⟩ : C.TotalSpace)) (hproj z)).trans
      (congrArg (fun c : ℂ ↦ (⟨(v z).proj, c⟩ : C.TotalSpace)) ha)
  exact ⟨a, continuous_iff_continuousAt.2 fun z ↦
    TauCeti.VectorBundle.continuousAt_of_eventually_eq_smul v.continuous.continuousAt
      g.continuous.continuousAt (Eventually.of_forall hread) (hv z)⟩

theorem lineFrameCoefficient_apply (g v : C(Z, C.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0)
    (hproj : ∀ z, (g z).proj = (v z).proj) (z : Z) :
    lineFrameCoefficient C g v hv hproj z = @Div.div ℂ inferInstance (g z).2 (v z).2 := rfl

theorem lineFrameCoefficient_smul (g v : C(Z, C.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0)
    (hproj : ∀ z, (g z).proj = (v z).proj) (z : Z) :
    TotalSpace.mk' ℂ (v z).proj (lineFrameCoefficient C g v hv hproj z • (v z).2) = g z := by
  let r : ℂ := (g z).2
  let d : ℂ := (v z).2
  have hd : d ≠ 0 := hv z
  change (⟨(v z).proj, (r / d) * d⟩ : C.TotalSpace) = g z
  rw [div_mul_cancel₀ _ hd]
  exact congrArg (fun x : X ↦ (⟨x, r⟩ : C.TotalSpace)) (hproj z).symm

theorem lineFrameCoefficient_ne_zero (g v : C(Z, C.TotalSpace)) (hv : ∀ z, (v z).2 ≠ 0)
    (hproj : ∀ z, (g z).proj = (v z).proj) (hg : ∀ z, (g z).2 ≠ 0) (z : Z) :
    lineFrameCoefficient C g v hv hproj z ≠ 0 := div_ne_zero (hg z) (hv z)

/-- Multiply a nonzero line frame by a continuous scalar function. -/
def scaledLineFrame (f : C(Z, ℂ)) (v : C(Z, C.TotalSpace)) : C(Z, C.TotalSpace) :=
  ⟨fun z ↦ TotalSpace.mk' ℂ (v z).proj (f z • (v z).2),
    f.continuous.smul_totalSpace v.continuous⟩

/-- Read the two horizontal restrictions of a square frame. -/
def horizontalLineFrame (v : C(I × I, C.TotalSpace)) (t : I) : C(I, C.TotalSpace) :=
  v.comp ⟨fun s ↦ (s, t), continuous_id.prodMk continuous_const⟩

/-- Actual boundary sections can be completed over two framed squares with
identical nonzero sections on their common end faces. -/
theorem exists_commonEndFramedSquareSections
    (v w : C(I × I, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (a₀ a₁ b₀ b₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hb₀ : ∀ s, (b₀ s).2 ≠ 0) (hb₁ : ∀ s, (b₁ s).2 ≠ 0)
    (hpa₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hpa₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj)
    (hpb₀ : ∀ s, (b₀ s).proj = (w (s, 0)).proj)
    (hpb₁ : ∀ s, (b₁ s).proj = (w (s, 1)).proj)
    (hleft : ∀ t, v (0, t) = w (0, t)) (hright : ∀ t, v (1, t) = w (1, t))
    (h₀ : a₀ 0 = b₀ 0 ∧ a₁ 0 = b₁ 0) (h₁ : a₀ 1 = b₀ 1 ∧ a₁ 1 = b₁ 1) :
    ∃ f g : C(I × I, C.TotalSpace),
      (∀ q, (f q).proj = (v q).proj) ∧ (∀ q, (g q).proj = (w q).proj) ∧
      (∀ s, f (s, 0) = a₀ s) ∧ (∀ s, f (s, 1) = a₁ s) ∧
      (∀ s, g (s, 0) = b₀ s) ∧ (∀ s, g (s, 1) = b₁ s) ∧
      (∀ t, f (0, t) = g (0, t)) ∧ (∀ t, f (1, t) = g (1, t)) ∧
      (∀ q ∈ unitSquareBoundary, (f q).2 ≠ 0 ∧ (g q).2 ≠ 0) := by
  let A₀ := lineFrameCoefficient C a₀ (horizontalLineFrame C v 0) (fun s ↦ hv (s, 0)) hpa₀
  let A₁ := lineFrameCoefficient C a₁ (horizontalLineFrame C v 1) (fun s ↦ hv (s, 1)) hpa₁
  let B₀ := lineFrameCoefficient C b₀ (horizontalLineFrame C w 0) (fun s ↦ hw (s, 0)) hpb₀
  let B₁ := lineFrameCoefficient C b₁ (horizontalLineFrame C w 1) (fun s ↦ hw (s, 1)) hpb₁
  have hl : A₀ 0 = B₀ 0 ∧ A₁ 0 = B₁ 0 := by
    exact ⟨congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2)
      h₀.1 (hleft 0), congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2)
      h₀.2 (hleft 1)⟩
  have hr : A₀ 1 = B₀ 1 ∧ A₁ 1 = B₁ 1 := by
    exact ⟨congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2)
      h₁.1 (hright 0), congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2)
      h₁.2 (hright 1)⟩
  obtain ⟨f, g, hf₀, hf₁, hg₀, hg₁, hfl, hfr, hn⟩ :=
    exists_commonEndSquareExtensions A₀ A₁ B₀ B₁
      (lineFrameCoefficient_ne_zero C _ _ _ _ ha₀)
      (lineFrameCoefficient_ne_zero C _ _ _ _ ha₁)
      (lineFrameCoefficient_ne_zero C _ _ _ _ hb₀)
      (lineFrameCoefficient_ne_zero C _ _ _ _ hb₁) hl hr
  refine ⟨scaledLineFrame C f v, scaledLineFrame C g w, fun _ ↦ rfl, fun _ ↦ rfl,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    change (⟨(v (s, 0)).proj, f (s, 0) • (v (s, 0)).2⟩ : C.TotalSpace) = a₀ s
    rw [hf₀]
    exact lineFrameCoefficient_smul C a₀ (horizontalLineFrame C v 0) _ hpa₀ s
  · intro s
    change (⟨(v (s, 1)).proj, f (s, 1) • (v (s, 1)).2⟩ : C.TotalSpace) = a₁ s
    rw [hf₁]
    exact lineFrameCoefficient_smul C a₁ (horizontalLineFrame C v 1) _ hpa₁ s
  · intro s
    change (⟨(w (s, 0)).proj, g (s, 0) • (w (s, 0)).2⟩ : C.TotalSpace) = b₀ s
    rw [hg₀]
    exact lineFrameCoefficient_smul C b₀ (horizontalLineFrame C w 0) _ hpb₀ s
  · intro s
    change (⟨(w (s, 1)).proj, g (s, 1) • (w (s, 1)).2⟩ : C.TotalSpace) = b₁ s
    rw [hg₁]
    exact lineFrameCoefficient_smul C b₁ (horizontalLineFrame C w 1) _ hpb₁ s
  · intro t
    change (⟨(v (0, t)).proj, f (0, t) • (v (0, t)).2⟩ : C.TotalSpace) =
      ⟨(w (0, t)).proj, g (0, t) • (w (0, t)).2⟩
    rw [hfl, hleft]
  · intro t
    change (⟨(v (1, t)).proj, f (1, t) • (v (1, t)).2⟩ : C.TotalSpace) =
      ⟨(w (1, t)).proj, g (1, t) • (w (1, t)).2⟩
    rw [hfr, hright]
  · intro q hq
    exact ⟨smul_ne_zero (hn q hq).1 (hv q), smul_ne_zero (hn q hq).2 (hw q)⟩

end JainFirst
