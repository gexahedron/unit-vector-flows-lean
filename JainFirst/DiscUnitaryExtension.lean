module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.Homotopy.Extension.Ball
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Grassmannian.StiefelFibration.Unitary
import TauCeti.Topology.Homotopy.AddCircle
import TauCeti.Topology.Homotopy.SerreFibration.Exact
import all Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Extension of unitary loops with constant determinant

The fibration given by the first column of a unitary matrix has a simply connected base in
rank at least two. The block inclusion of the fibre is therefore surjective on fundamental
groups, and the determinant commutes with this inclusion. Induction reduces injectivity of
the determinant on fundamental groups to rank one.
-/

public noncomputable section

open CategoryTheory Matrix Matrix.UnitaryGroup Metric Set TauCeti
open scoped unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ

private def oneFrameSphere (n : ℕ) :
    finiteOrthonormalFrame ℂ 1 n ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin n)) 1 where
  toFun f := ⟨WithLp.toLp 2 (f.1 0), by simpa using f.2.1 0⟩
  invFun y := ⟨fun _ ↦ WithLp.ofLp (y : EuclideanSpace ℂ (Fin n)), by
    rw [orthonormal_iff_ite]
    intro i j
    rw [Subsingleton.elim i j]
    simp [norm_eq_of_mem_sphere]⟩
  left_inv f := Subtype.ext <| funext fun i ↦ by rw [Subsingleton.elim i 0]
  right_inv y := rfl
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    ((continuous_apply 0).comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ ↦
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val) _

private def detMap (n : ℕ) : C(U n, Circle) := ⟨detCircle, continuous_detCircle⟩

private def block (n : ℕ) : C(U n, U (1 + n)) :=
  ⟨fromBlocksOne ℂ 1 n, (unitaryFrameFiberHomeomorph ℂ 1 n).continuous.subtype_val.congr
    fun B ↦ coe_unitaryFrameFiberHomeomorph_apply B⟩

private theorem block_one (n : ℕ) : block n 1 = 1 := map_one (fromBlocksOne ℂ 1 n)

private theorem detMap_block (n : ℕ) : (detMap (1 + n)).comp (block n) = detMap n := by
  apply ContinuousMap.ext
  intro B
  apply Circle.ext
  change (detCircle (fromBlocksOne ℂ 1 n B) : ℂ) = (detCircle B : ℂ)
  rw [coe_detCircle, coe_detCircle]
  rw [coe_fromBlocksOne, det_reindex_self, det_fromBlocks_zero₂₁, det_one, one_mul]

private theorem surjective_pi1_block (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (HomotopyGroup.map (N := Fin 1) (block n) (block_one n)) := by
  let _ : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) := by
    rw [Nat.add_comm 1 n]
    exact simplyConnectedSpace_sphere_euclideanSpace_complex hn
  let _ : SimplyConnectedSpace (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
    (oneFrameSphere _).toHomotopyEquiv.simplyConnectedSpace
  let π : TopCat.of (U (1 + n)) ⟶ TopCat.of (finiteOrthonormalFrame ℂ 1 (1 + n)) :=
    TopCat.ofHom ⟨unitaryFrameMap 1 n, continuous_unitaryFrameMap ℂ 1 n⟩
  let e : π.fiber (π 1) := ⟨1, rfl⟩
  let φ : π.fiber (π 1) ≃ₜ U n := (unitaryFrameFiberHomeomorph ℂ 1 n).symm
  have hφ : φ e = 1 := (unitaryFrameFiberHomeomorph ℂ 1 n).symm_apply_eq.2
    unitaryFrameFiberHomeomorph_one.symm
  have hspec : ∀ B, block n B = (φ.symm B).1 := fun B ↦
    (coe_unitaryFrameFiberHomeomorph_apply B).symm
  let _ : Subsingleton (HomotopyGroup (Fin 1) (finiteOrthonormalFrame ℂ 1 (1 + n))
      (π 1)) := HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
  intro a
  exact (TauCeti.TopCat.mem_range_homotopyGroupMap_of_homeomorph_iff
    (p := π) (e := e) (d := a) unitaryFrameMap_mem_serreFibrations
    hφ hspec (block_one n)).2 (Subsingleton.elim _ _)

private def detPiOne (n : ℕ) : HomotopyGroup (Fin 1) (U n) 1 →*
    HomotopyGroup (Fin 1) Circle 1 :=
  HomotopyGroup.mapHom (detMap n) (map_one detCircle)

private theorem detPiOne_block (n : ℕ) (a : HomotopyGroup (Fin 1) (U n) 1) :
    detPiOne (1 + n) (HomotopyGroup.map (block n) (block_one n) a) = detPiOne n a := by
  rw [detPiOne, HomotopyGroup.mapHom_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr (detMap_block n) _ _ a

private theorem detPiOne_injective (n : ℕ) : Function.Injective (detPiOne n) := by
  induction n with
  | zero =>
      let _ : SimplyConnectedSpace (U 0) := inferInstance
      let _ : Subsingleton (HomotopyGroup (Fin 1) (U 0) 1) :=
        HomotopyGroup.pi1EquivFundamentalGroup.subsingleton
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        let f := detCircleEquivOfUnique (Fin 1)
        let g : C(Circle, U 1) := ⟨f.symm, f.symm.continuous⟩
        have hf : g.comp (detMap 1) = ContinuousMap.id (U 1) := by
          apply ContinuousMap.ext
          intro A
          change f.symm (detCircle A) = A
          rw [← detCircleEquivOfUnique_apply, f.symm_apply_apply]
        have h₁ : g 1 = 1 := map_one f.symm
        intro a b h
        exact (HomotopyGroup.map_map_of_comp_eq_id _ _ (map_one detCircle) h₁ hf a).symm.trans
          ((congrArg (HomotopyGroup.map g h₁) h).trans
            (HomotopyGroup.map_map_of_comp_eq_id _ _ (map_one detCircle) h₁ hf b))
      · rw [Nat.add_comm n 1]
        intro a b h
        obtain ⟨x, rfl⟩ := surjective_pi1_block n (Nat.pos_of_ne_zero hn) a
        obtain ⟨y, rfl⟩ := surjective_pi1_block n (Nat.pos_of_ne_zero hn) b
        rw [detPiOne_block, detPiOne_block] at h
        rw [ih h]

private theorem path_homotopic_refl_of_det_const {n : ℕ} (γ : Path (1 : U n) 1)
    (hγ : ∀ t, detCircle (γ t) = 1) : γ.Homotopic (Path.refl 1) := by
  let α := (genLoopEquivOfUnique (Fin 1)).symm γ
  have hm : GenLoop.map (detMap n) (map_one detCircle) α = GenLoop.const := by
    apply GenLoop.ext
    intro t
    rw [GenLoop.map_apply, GenLoop.const_apply]
    exact hγ _
  have hα : (⟦α⟧ : HomotopyGroup (Fin 1) (U n) 1) = ⟦GenLoop.const⟧ := by
    apply detPiOne_injective n
    change HomotopyGroup.map (detMap n) (map_one detCircle) ⟦α⟧ =
      HomotopyGroup.map (detMap n) (map_one detCircle) ⟦GenLoop.const⟧
    rw [HomotopyGroup.map_mk, HomotopyGroup.map_mk, hm, GenLoop.map_const]
  have he := congrArg
    (fun a : HomotopyGroup (Fin 1) (U n) 1 ↦
      (HomotopyGroup.pi1EquivFundamentalGroup a).asHom) hα
  change (⟦genLoopEquivOfUnique (Fin 1) α⟧ : Path.Homotopic.Quotient (1 : U n) 1) =
    ⟦genLoopEquivOfUnique (Fin 1) GenLoop.const⟧ at he
  have hr : genLoopEquivOfUnique (Fin 1) (GenLoop.const : GenLoop (Fin 1) (U n) 1) =
      Path.refl 1 := by ext; rfl
  rw [hr, Equiv.apply_symm_apply] at he
  exact Quotient.exact he

private theorem toCircle_nullhomotopic {X : Type*} [TopologicalSpace X] {x : X}
    (γ : Path x x) (hγ : γ.Homotopic (Path.refl x)) : γ.toCircle.Nullhomotopic := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let f := γ.toCircle.comp ⟨e, e.continuous⟩
  have hF : f.Nullhomotopic := (f.nullhomotopic_iff_homotopic_refl γ fun t ↦ by
    have he : e (AddCircle.ofUnitInterval 1 t) = unitToCircle t := by
      simp [e, AddCircle.homeomorphCircle_apply, AddCircle.ofUnitInterval_apply,
        AddCircle.toCircle_apply_mk, unitToCircle_apply]
    change γ t = γ.toCircle (e (AddCircle.ofUnitInterval 1 t))
    rw [he, γ.toCircle_unitToCircle]).2 hγ
  have hcomp : f.comp ⟨e.symm, e.symm.continuous⟩ = γ.toCircle := by
    apply ContinuousMap.ext
    intro z
    change γ.toCircle (e (e.symm z)) = γ.toCircle z
    rw [e.apply_symm_apply]
  rw [← hcomp]
  exact hF.comp_left _

/-- A loop of unitary matrices whose determinant is constant extends over the closed disc. -/
theorem exists_unitary_disc_extension_of_det_const {n : ℕ}
    (u : C(Circle, unitaryGroup (Fin n) ℂ)) (hu : ∀ z, detCircle (u z) = detCircle (u 1)) :
    ∃ U : C(closedBall (0 : ℂ) 1, unitaryGroup (Fin n) ℂ),
      ∀ z : Circle, U ⟨z, sphere_subset_closedBall z.2⟩ = u z := by
  let v : C(Circle, unitaryGroup (Fin n) ℂ) :=
    ⟨fun z ↦ (u 1)⁻¹ * u z, continuous_const.mul u.continuous⟩
  have hv : v 1 = 1 := inv_mul_cancel _
  let γ : Path (1 : U n) 1 := v.toBasedLoop.cast hv.symm hv.symm
  have hcγ (t : I) : γ t = v (unitToCircle t) := by
    change (v.toBasedLoop.cast hv.symm hv.symm : I → U n) t = _
    rw [Path.cast_coe, ContinuousMap.toBasedLoop_apply]
  have hdet (t : I) : detCircle (γ t) = 1 := by
    rw [hcγ]
    change detCircle ((u 1)⁻¹ * u (unitToCircle t)) = 1
    simp [hu]
  have hvc : γ.toCircle = v :=
    ContinuousMap.ext_unitToCircle fun t ↦ (γ.toCircle_unitToCircle t).trans (hcγ t)
  obtain ⟨V, hV⟩ := v.nullhomotopic_iff_exists_extension_closedBall.1
    (hvc ▸ toCircle_nullhomotopic γ (path_homotopic_refl_of_det_const γ hdet))
  refine ⟨⟨fun z ↦ u 1 * V z, continuous_const.mul V.continuous⟩, fun z ↦ ?_⟩
  change u 1 * V ⟨z, sphere_subset_closedBall z.2⟩ = u z
  rw [hV]
  exact mul_inv_cancel_left _ _

end JainFirst.DiscSobolev
