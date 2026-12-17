module
public import JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames
public import JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-! Lift the exact originally transported real traces into continuous
complex frames and compare their signed determinant winding. The plane
coordinate comparison at either matching ordered end may differ;
the same comparison is used on both boundary labels. -/

@[expose] public noncomputable section

open Complex Function Matrix Set TauCeti
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3500000

variable {n : ℕ} {X : Type} [TopologicalSpace X]
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "R" => realSubspace (Fin n)
local notation "End" d => (if d then (1 : I) else 0)

/-- The actual real-symplectic gauge supplies continuous complex frames
whose real reference plane spans exactly its transported trace. -/
theorem exists_continuousComplexFrames_of_literal_realGauge
    (Ω : SymplecticForm V)
    (hΩ : Ω.Compatible (AlmostComplexStructure.ofComplexModule V))
    (A : X → V ≃L[ℂ] V)
    (hA : Continuous fun p ↦ (A p : V →L[ℂ] V))
    (S : X → V ≃L[ℝ] V)
    (hS : Continuous fun p ↦ (S p : V →L[ℝ] V))
    (hLag : ∀ p, Ω.IsLagrangian
      (((R).map ((A p).toLinearMap.restrictScalars ℝ)).map (S p).toLinearMap)) :
    ∃ B : X → V ≃L[ℂ] V,
      (Continuous fun p ↦ (B p : V →L[ℂ] V)) ∧
      ∀ p, (R).map ((B p).toLinearMap.restrictScalars ℝ) =
        ((R).map ((A p).toLinearMap.restrictScalars ℝ)).map (S p).toLinearMap := by
  have hDet (p : X) : (trineMaslovTransportMatrix (S p) (A p)).det ≠ 0 := by
    apply Matrix.isMaximalTotallyReal_realImage_iff.mp
    rw [trineMaslovTransportMatrix_realImage]
    have hJ : (AlmostComplexStructure.ofComplexModule V).toLinearMap =
        (LinearMap.lsmul ℂ V Complex.I).restrictScalars ℝ := by
      apply LinearMap.ext
      intro z
      exact AlmostComplexStructure.ofComplexModule_apply z
    rw [← hJ]
    exact (hLag p).isMaximalTotallyReal_of_compatible hΩ
  exact ⟨fun p ↦ trineMaslovTransportFrame (S p) (A p) (hDet p),
    continuous_trineMaslovTransportFrame S A hS hA hDet,
    fun p ↦ trineMaslovTransportFrame_plane (S p) (A p) (hDet p)⟩

/-- At one common physical end, the same change of coordinate on both
side planes cancels from the relative phase. The two actual planes
do not need to be equal as coordinate submodules. -/
theorem relativeComplexFramePhase_eq_one_of_same_endComparison
    {Ref : Submodule ℝ V} (hR : IsComplexRealForm Ref)
    (A B : Bool → I → V ≃L[ℂ] V) (s : I) (U : V ≃L[ℂ] V)
    (hU : ∀ b, (Ref.map ((A b s).toLinearMap.restrictScalars ℝ)).map
      (U.toLinearMap.restrictScalars ℝ) =
      Ref.map ((B b s).toLinearMap.restrictScalars ℝ)) :
    relativeComplexFramePhase A B s = 1 := by
  have h (b : Bool) :
      complexFrameSquaredPhase (B b s) =
        complexFrameSquaredPhase (A b s) * complexFrameSquaredPhase U := by
    rw [← complexFrameSquaredPhase_trans]
    apply complexFrameSquaredPhase_eq_of_plane hR
    exact (hU b).symm.trans (complexFramePlane_trans Ref (A b s) U).symm
  simp only [relativeComplexFramePhase,h false,h true,_root_.mul_inv_rev]
  let a₀ := complexFrameSquaredPhase (A false s)
  let a₁ := complexFrameSquaredPhase (A true s)
  let g := complexFrameSquaredPhase U
  change a₀ * a₁⁻¹ * (g⁻¹ * a₀⁻¹) * (a₁ * g) = 1
  calc
    _ = (a₀ * a₀⁻¹) * (a₁⁻¹ * a₁) * (g⁻¹ * g) := by ac_rfl
    _ = _ := by simp

/-- A homotopy of the actual two paired trace families preserves their
relative Maslov degree once each matching ordered end is identified
by one common comparison for both side planes throughout. -/
theorem relativeTraceDegree_eq_of_paired_frame_homotopy
    {Ref : Submodule ℝ V} (hR : IsComplexRealForm Ref)
    (A B : Bool → I × I → V ≃L[ℂ] V)
    (hA : ∀ b, Continuous fun p ↦ (A b p : V →L[ℂ] V))
    (hB : ∀ b, Continuous fun p ↦ (B b p : V →L[ℂ] V))
    (U : I → Bool → V ≃L[ℂ] V)
    (hU : ∀ τ d b, (Ref.map ((A b (τ,End d)).toLinearMap.restrictScalars ℝ)).map
      ((U τ d).toLinearMap.restrictScalars ℝ) =
        Ref.map ((B b (τ,End d)).toLinearMap.restrictScalars ℝ))
    (Γ₀ Γ₁ : Path (1 : Circle) 1)
    (h₀ : ∀ s, Γ₀ s = relativeComplexFramePhase (fun b t ↦ A b (0,t)) (fun b t ↦ B b (0,t)) s)
    (h₁ : ∀ s, Γ₁ s = relativeComplexFramePhase (fun b t ↦ A b (1,t)) (fun b t ↦ B b (1,t)) s) :
    Circle.degree Γ₀ = Circle.degree Γ₁ := by
  let f (p : I × I) := relativeComplexFramePhase (fun b s ↦ A b (p.1,s))
    (fun b s ↦ B b (p.1,s)) p.2
  have hf : Continuous f :=
    ((((hA false).normalizedDet.pow 2).mul ((hA true).normalizedDet.pow 2).inv).mul
      ((hB false).normalizedDet.pow 2).inv).mul ((hB true).normalizedDet.pow 2)
  let F : C(I × I,Circle) := ⟨f,hf⟩
  have hEnd (τ : I) (d : Bool) : f (τ,End d) = 1 :=
    relativeComplexFramePhase_eq_one_of_same_endComparison hR
      (fun b s ↦ A b (τ,s)) (fun b s ↦ B b (τ,s)) (End d) (U τ d) (hU τ d)
  exact Circle.degree_eq_of_homotopy Γ₀ Γ₁ F (fun s ↦ (h₀ s).symm) (fun s ↦ (h₁ s).symm)
    (fun τ ↦ (hEnd τ false).trans (hEnd τ true).symm)

/-- Preserve the relative analytic degree when undoing the same
physical shear on both measured boundaries in their own coordinates.
The given linear maps are the real frame identifications, and the
output planes are exactly their images, with no new brane data. -/
theorem exists_relativeBodyLoop_of_same_ordered_realGauge
    (Ω₀ Ω₁ : SymplecticForm V)
    (hΩ₀ : Ω₀.Compatible (AlmostComplexStructure.ofComplexModule V))
    (hΩ₁ : Ω₁.Compatible (AlmostComplexStructure.ofComplexModule V))
    (A₀ A₁ : Bool → I → V ≃L[ℂ] V)
    (hA₀ : ∀ b, Continuous fun t ↦ (A₀ b t : V →L[ℂ] V))
    (hA₁ : ∀ b, Continuous fun t ↦ (A₁ b t : V →L[ℂ] V))
    (S₀ S₁ : Bool → I × I → V ≃L[ℝ] V)
    (hS₀ : ∀ b, Continuous fun x ↦ (S₀ b x : V →L[ℝ] V))
    (hS₁ : ∀ b, Continuous fun x ↦ (S₁ b x : V →L[ℝ] V))
    (hS₀zero : ∀ b t, S₀ b (0,t) = ContinuousLinearEquiv.refl ℝ V)
    (hS₁zero : ∀ b t, S₁ b (0,t) = ContinuousLinearEquiv.refl ℝ V)
    (hLag₀ : ∀ b x, Ω₀.IsLagrangian
      (((R).map ((A₀ b x.2).toLinearMap.restrictScalars ℝ)).map (S₀ b x).toLinearMap))
    (hLag₁ : ∀ b x, Ω₁.IsLagrangian
      (((R).map ((A₁ b x.2).toLinearMap.restrictScalars ℝ)).map (S₁ b x).toLinearMap))
    (U : Bool → V ≃L[ℂ] V)
    (hEnd₀ : ∀ d b,
      ((R).map ((A₀ b (End d)).toLinearMap.restrictScalars ℝ)).map
        ((U d).toLinearMap.restrictScalars ℝ) =
        (R).map ((A₁ b (End d)).toLinearMap.restrictScalars ℝ))
    (hEndComm : ∀ (τ : I) d b x,
      U d (S₀ b (τ,End d) x) = S₁ b (τ,End d) (U d x))
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase A₀ A₁ t) :
    ∃ (B₀ B₁ : Bool → I → V ≃L[ℂ] V) (Θ : Path (1 : Circle) 1),
      (∀ b t, (R).map ((B₀ b t).toLinearMap.restrictScalars ℝ) =
        ((R).map ((A₀ b t).toLinearMap.restrictScalars ℝ)).map (S₀ b (1,t)).toLinearMap) ∧
      (∀ b t, (R).map ((B₁ b t).toLinearMap.restrictScalars ℝ) =
        ((R).map ((A₁ b t).toLinearMap.restrictScalars ℝ)).map (S₁ b (1,t)).toLinearMap) ∧
      (∀ t, Θ t = relativeComplexFramePhase B₀ B₁ t) ∧ Circle.degree Γ = Circle.degree Θ := by
  choose F₀ hF₀ f₀ using fun b ↦
    exists_continuousComplexFrames_of_literal_realGauge Ω₀ hΩ₀
      (fun x : I × I ↦ A₀ b x.2) ((hA₀ b).comp continuous_snd)
      (S₀ b) (hS₀ b) (hLag₀ b)
  choose F₁ hF₁ f₁ using fun b ↦
    exists_continuousComplexFrames_of_literal_realGauge Ω₁ hΩ₁
      (fun x : I × I ↦ A₁ b x.2) ((hA₁ b).comp continuous_snd)
      (S₁ b) (hS₁ b) (hLag₁ b)
  let B₀ (b : Bool) (t : I) := F₀ b (1,t)
  let B₁ (b : Bool) (t : I) := F₁ b (1,t)
  have hR : IsComplexRealForm R := isMaximalTotallyReal_realSubspace
  have hEnd (τ : I) (d b : Bool) :
      ((R).map ((F₀ b (τ,End d)).toLinearMap.restrictScalars ℝ)).map
        ((U d).toLinearMap.restrictScalars ℝ) =
        (R).map ((F₁ b (τ,End d)).toLinearMap.restrictScalars ℝ) := by
    simp only [f₀, f₁, ← hEnd₀ d b]
    let P := (R).map ((A₀ b (End d)).toLinearMap.restrictScalars ℝ)
    let S := (S₀ b (τ,End d)).toLinearMap
    let T := (S₁ b (τ,End d)).toLinearMap
    let Uₗ := (U d).toLinearMap.restrictScalars ℝ
    change (P.map S).map Uₗ = (P.map Uₗ).map T
    rw [← Submodule.map_comp S Uₗ P, ← Submodule.map_comp Uₗ T P]
    congr 1
    apply LinearMap.ext
    intro v
    exact hEndComm τ d b v
  let Θ : Path (1 : Circle) 1 := by
    refine ⟨⟨relativeComplexFramePhase B₀ B₁, continuous_relativeComplexFramePhase B₀ B₁
      (fun b ↦ (hF₀ b).comp (continuous_const.prodMk continuous_id))
      (fun b ↦ (hF₁ b).comp (continuous_const.prodMk continuous_id))⟩, ?_,?_⟩
    · exact relativeComplexFramePhase_eq_one_of_same_endComparison hR B₀ B₁ 0 (U false) (hEnd 1 false)
    · exact relativeComplexFramePhase_eq_one_of_same_endComparison hR B₀ B₁ 1 (U true) (hEnd 1 true)
  refine ⟨B₀,B₁,Θ,fun b t ↦ f₀ b (1,t),fun b t ↦ f₁ b (1,t),fun _ ↦ rfl,?_⟩
  apply relativeTraceDegree_eq_of_paired_frame_homotopy hR F₀ F₁ hF₀ hF₁ (fun _ ↦ U) hEnd Γ Θ
  · intro s
    rw [hΓ]
    have h₀ (b : Bool) : complexFrameSquaredPhase (A₀ b s) = complexFrameSquaredPhase (F₀ b (0,s)) := by
      apply complexFrameSquaredPhase_eq_of_plane hR
      rw [f₀,hS₀zero]
      exact (Submodule.map_id _).symm
    have h₁ (b : Bool) : complexFrameSquaredPhase (A₁ b s) = complexFrameSquaredPhase (F₁ b (0,s)) := by
      apply complexFrameSquaredPhase_eq_of_plane hR
      rw [f₁,hS₁zero]
      exact (Submodule.map_id _).symm
    simp only [relativeComplexFramePhase,h₀,h₁]
  · intro s
    rfl



/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_continuousComplexFrames_of_literal_realGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_continuousComplexFrames_of_literal_realGauge

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.relativeTraceDegree_eq_of_paired_frame_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.relativeTraceDegree_eq_of_paired_frame_homotopy

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.exists_relativeBodyLoop_of_same_ordered_realGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationActualIndex.exists_relativeBodyLoop_of_same_ordered_realGauge

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.relativeComplexFramePhase_eq_one_of_same_endComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms relativeComplexFramePhase_eq_one_of_same_endComparison

end JainFirst.Unconditional.ContinuationActualIndex

