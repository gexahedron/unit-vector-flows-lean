module

public import JainFirst.Floer.V5_1.Regularity
public import JainFirst.Floer.V5.Native.GluingImmersions
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.TreedDisks

/-!
# Recovering actual native trees from zeros of the CR/flow section

The section used by V5.1 samples the actual perturbed polygon equation and the physical
flow intervals. A zero of that section gives a native tree, provided the chosen trajectory
extensions solve the ODE outside their physical intervals. Injectivity of the actual
parameter differentials is proved in `GluingImmersions`. The extension condition is explicit because
`IsTreedSolution` asks for the ODE on the whole real line, whereas `treeResidual` samples
only physical intervals. This file does not silently identify those two conditions.

The result is the native equation-recovery step of `native_gluing`. It proves the
zero-to-solution implication from the actual observed residual, rather than assuming a
theorem giving native solutions as part of a chart.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5.NativeGluing

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Trajectory extensions must solve the ODE where the native residual has no samples. -/
def FlowExtensionEquation {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : Prop :=
  ∀ p, u.shape.Used p →
    V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p) →
    ∀ s, s ∉ V5_1.flowInterval u p →
      mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p)))
        (u.trajectory p) s (1 : ℝ) = F.vector n X u.shape p s (u.trajectory p s)

/-- A genuine residual zero satisfies all native equations. The only additional ODE
premise concerns extensions outside the intervals sampled by the residual. -/
theorem isTreedSolution_of_residual_zero {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreedMap (V := V) (E := E) X)
    (ha : V5_1.TreedAdmissible D K φ X x z u)
    (hr : V5_1.treeResidual D K φ F u = 0)
    (hext : FlowExtensionEquation F u) : V5_1.IsTreedSolution D K φ F X x z u := by
  rcases ha with ⟨hvalid, hside, hdisc, hpath, hlength, hunused, hflow,
    hparent, hroot, hleaf⟩
  refine ⟨hvalid, hside, ?_, hpath, hlength, hunused, ?_, hparent, hroot, hleaf⟩
  · intro v
    refine ⟨(hdisc v).1.mono (subset_union_left), ?_, (hdisc v).2.1, (hdisc v).2.2⟩
    intro w hw
    have h := congrFun hr (.disc v.val w)
    simpa only [V5_1.treeResidual, dite_eq_left v.isLt, ite_eq_left hw, Pi.zero_apply,
      sub_eq_zero] using h
  · intro p hp hs
    refine ⟨hflow p hp hs, ?_⟩
    intro s
    by_cases hsp : s ∈ V5_1.flowInterval u p
    · have h := congrFun hr (.flow p.1.val p.2.val s)
      have hz : mfderiv (braneModel V E (V2.decoration (u.shape.left X p)))
          (sphereProductModel (Dart E)) (placedParam G φ g _)
          (u.trajectory p s)
          (mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (u.shape.left X p)))
            (u.trajectory p) s (1 : ℝ) - F.vector n X u.shape p s (u.trajectory p s)) = 0 := by
        simpa only [V5_1.treeResidual, dite_eq_left p.1.isLt, dite_eq_left p.2.isLt,
          ite_eq_left (And.intro hsp hs), Pi.zero_apply] using h
      exact sub_eq_zero.mp
        (placedParam_injective_derivative G φ g _ _ (hz.trans (map_zero _).symm))
    · exact hext p hp hs s hsp

/-- Native solutions annihilate the physical CR/flow residual, including interval endpoints. -/
theorem residual_zero_of_isTreedSolution {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    {u : TreedMap (V := V) (E := E) X}
    (hu : V5_1.IsTreedSolution D K φ F X x z u) :
    V5_1.treeResidual D K φ F u = 0 := by
  funext p
  cases p with
  | disc v w =>
    by_cases hv : v < u.shape.extraVertices + 1
    · by_cases hw : w ∈ openDisc
      · simpa only [V5_1.treeResidual, dite_eq_left hv, ite_eq_left hw, Pi.zero_apply,
          sub_eq_zero] using (hu.2.2.1 ⟨v, hv⟩).2.1 w hw
      · simp only [V5_1.treeResidual, dite_eq_left hv, ite_eq_right hw, Pi.zero_apply]
    · simp only [V5_1.treeResidual, dite_eq_right hv, Pi.zero_apply]
  | flow v i s =>
    by_cases hv : v < u.shape.extraVertices + 1
    · by_cases hi : i < u.shape.arity ⟨v, hv⟩ + 1
      · let p : u.shape.Port := ⟨⟨v, hv⟩, ⟨i, hi⟩⟩
        by_cases hs : s ∈ V5_1.flowInterval u p ∧
            V2.decoration (u.shape.left X p) = V2.decoration (u.shape.right X p)
        · have hp : u.shape.Used p := by
            by_contra hn
            simpa only [V5_1.flowInterval, ite_eq_left hn, Set.mem_empty_iff_false] using hs.1
          have heq := (hu.2.2.2.2.2.2.1 p hp hs.2).2 s
          dsimp only [p] at hs heq
          simp only [V5_1.treeResidual, dite_eq_left hv, dite_eq_left hi,
            ite_eq_left hs, heq, sub_self, map_zero, Pi.zero_apply]
        · dsimp only [p] at hs
          simp only [V5_1.treeResidual, dite_eq_left hv, dite_eq_left hi,
            ite_eq_right hs, Pi.zero_apply]
      · simp only [V5_1.treeResidual, dite_eq_left hv, dite_eq_right hi, Pi.zero_apply]
    · simp only [V5_1.treeResidual, dite_eq_right hv, Pi.zero_apply]

/-- At exclusively transverse ports, residual vanishing is exactly the native equation.
There is no Morse trajectory to reconstruct, so no extension premise is needed. -/
theorem isTreedSolution_iff_residual_zero_of_mixed {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreedMap (V := V) (E := E) X)
    (ha : V5_1.TreedAdmissible D K φ X x z u)
    (hmixed : ∀ p, u.shape.Used p →
      V2.decoration (u.shape.left X p) ≠ V2.decoration (u.shape.right X p)) :
    V5_1.IsTreedSolution D K φ F X x z u ↔ V5_1.treeResidual D K φ F u = 0 := by
  refine ⟨residual_zero_of_isTreedSolution D K φ F, ?_⟩
  intro hr
  rcases ha with ⟨hvalid, hside, hdisc, hpath, hlength, hunused, _, hparent, hroot, hleaf⟩
  refine ⟨hvalid, hside, ?_, hpath, hlength, hunused, ?_, hparent, hroot, hleaf⟩
  · intro v
    refine ⟨(hdisc v).1.mono subset_union_left, ?_, (hdisc v).2.1, (hdisc v).2.2⟩
    intro w hw
    have h := congrFun hr (.disc v.val w)
    simpa only [V5_1.treeResidual, dite_eq_left v.isLt, ite_eq_left hw,
      Pi.zero_apply, sub_eq_zero] using h
  · intro p hp hs
    exact (hmixed p hp hs).elim

/-- Forgetting proof fields is injective, including the two distinct arity-one summands. -/
theorem rawConfiguration_injective (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z :
    Injective (V5_1.rawConfiguration D K φ F n X x z) := by
  cases n with
  | zero => exact Subtype.val_injective
  | succ n =>
    cases n with
    | zero =>
      intro u v h
      cases u with
      | inl u =>
        cases v with
        | inl v => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
        | inr v => simp only [V5_1.rawConfiguration, Sum.inl_ne_inr] at h
      | inr u =>
        cases v with
        | inl v => simp only [V5_1.rawConfiguration, Sum.inr_ne_inl] at h
        | inr v => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
    | succ n => exact Subtype.val_injective

/-- Every native configuration annihilates its actual CR/flow section. -/
theorem nativeResidual_zero (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z
    (u : V5_1.NativeConfiguration D K φ F n X x z) :
    V5_1.nativeResidual D K φ F n X
      (V5_1.rawConfiguration D K φ F n X x z u) = 0 := by
  cases n with
  | zero => exact residual_zero_of_isTreedSolution D K φ F u.property
  | succ n =>
    cases n with
    | zero =>
      cases u with
      | inl u => exact residual_zero_of_isTreedSolution D K φ F u.property
      | inr u =>
        funext p
        cases p with
        | disc v w => rfl
        | flow v i s =>
          change V5_1.pureResidual (g := g) φ F (X 0) (X 1) u.val (.flow v i s) = 0
          have heq : mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (X 0)))
              u.val.trajectory s (1 : ℝ) = F.pure (X 0) (u.val.trajectory s) :=
            u.property.2.2.1 s
          simp only [V5_1.pureResidual, heq, sub_self, map_zero, ite_self]
    | succ n => exact residual_zero_of_isTreedSolution D K φ F u.property

/-- Include off-shell trees in the native raw space, retaining the tree summand in arity one. -/
def rawTree : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label),
    TreedMap (V := V) (E := E) X → V5_1.RawConfiguration (V := V) (E := E) n X
  | 0, _, u => u
  | 1, _, u => .inl u
  | _ + 2, _, u => u

/-- Include actual tree solutions in the native configuration space in every arity. -/
def nativeTree : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z,
    V5_1.TreeConfiguration D K φ F X x z → V5_1.NativeConfiguration D K φ F n X x z
  | 0, _, _, _, u => u
  | 1, _, _, _, u => .inl u
  | _ + 2, _, _, _, u => u

/-- The native section restricts to exactly the physical tree residual. -/
theorem nativeResidual_rawTree (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (u : TreedMap (V := V) (E := E) X) :
    V5_1.nativeResidual D K φ F n X (rawTree n X u) = V5_1.treeResidual D K φ F u := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Forgetting the equations commutes with the tree inclusion, also for strips. -/
theorem rawConfiguration_nativeTree (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z
    (u : V5_1.TreeConfiguration D K φ F X x z) :
    V5_1.rawConfiguration D K φ F n X x z (nativeTree D K φ F n X x z u) =
      rawTree n X u.val := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- A zero of the actual observed chart section produces a native configuration with
exactly its off-shell maps, paths, parameters and trajectory extensions. -/
theorem exists_native_of_chart_zero {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (A : V5_1.NativeOperatorChart (V := V) (E := E) n X) (b : A.source)
    (u : TreedMap (V := V) (E := E) X) (hraw : A.raw b = rawTree n X u)
    (ha : V5_1.TreedAdmissible D K φ X x z u)
    (hsection : ∀ p, A.observe (A.nonlinear b) p =
      A.frame b p (V5_1.nativeResidual D K φ F n X (A.raw b) p))
    (hext : FlowExtensionEquation F u) (hz : A.nonlinear b = 0) :
    ∃ v : V5_1.NativeConfiguration D K φ F n X x z,
      V5_1.rawConfiguration D K φ F n X x z v = A.raw b := by
  have hr : V5_1.treeResidual D K φ F u = 0 := by
    funext p
    change V5_1.treeResidual D K φ F u p = 0
    apply (A.frame b p).injective
    rw [← nativeResidual_rawTree D K φ F n X u, ← hraw, map_zero,
      ← hsection p, hz, map_zero]
    rfl
  let v : V5_1.TreeConfiguration D K φ F X x z :=
    ⟨u, isTreedSolution_of_residual_zero D K φ F u ha hr hext⟩
  exact ⟨nativeTree D K φ F n X x z v,
    (rawConfiguration_nativeTree D K φ F n X x z v).trans hraw.symm⟩

end JainFirst.Floer.V5.NativeGluing
