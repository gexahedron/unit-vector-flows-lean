module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Constructions

/-!
# Research draft: restrict a parameter-preserving homeomorphism

Uncompiled and outside the active implementation manifest. The parameter subset
is arbitrary: its openness, closedness, dimension and differentiable structure
are not assumptions. The displayed neighborhoods are open in the relative
product topologies X times K and K times M. The proof only restricts the given
homeomorphism and retains its underlying ambient physical value.
-/

@[expose] public section

open Function Set Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false

variable {X P M : Type*}
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace M]

/-- Restrict an existing parameter-preserving local homeomorphism to any
parameter subset containing its base parameter. The neighborhoods are the
literal preimages of the original neighborhoods under subtype inclusions. -/
theorem parameterSubset_homeomorph
    (zero : X × P → Prop) (native : P × M → Prop)
    (N : Set (X × P)) (O : Set (P × M))
    (x₀ : X) (p₀ : P) (m₀ : M)
    (hN : IsOpen N) (hCenterN : (x₀, p₀) ∈ N)
    (hO : IsOpen O) (hCenterO : (p₀, m₀) ∈ O)
    (e : {x : X × P // x ∈ N ∧ zero x} ≃ₜ
      {y : P × M // y ∈ O ∧ native y})
    (hParameter : ∀ x, (e x).val.1 = x.val.2)
    (K : Set P) (hp₀ : p₀ ∈ K) :
    let NK : Set (X × K) := (fun x : X × K ↦ (x.1, x.2.val)) ⁻¹' N
    let OK : Set (K × M) := (fun y : K × M ↦ (y.1.val, y.2)) ⁻¹' O
    IsOpen NK ∧ (x₀, ⟨p₀, hp₀⟩) ∈ NK ∧
      IsOpen OK ∧ (⟨p₀, hp₀⟩, m₀) ∈ OK ∧
      ∃ eK : {x : X × K // x ∈ NK ∧ zero (x.1, x.2.val)} ≃ₜ
        {y : K × M // y ∈ OK ∧ native (y.1.val, y.2)},
        ∀ x, (eK x).val =
          (x.val.2, (e ⟨(x.val.1, x.val.2.val), x.property⟩).val.2) := by
  let iX (x : X × K) : X × P := (x.1, x.2.val)
  let iY (y : K × M) : P × M := (y.1.val, y.2)
  let NK : Set (X × K) := iX ⁻¹' N
  let OK : Set (K × M) := iY ⁻¹' O
  have hiX : Continuous iX :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hiY : Continuous iY :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨hN.preimage hiX, hCenterN, hO.preimage hiY, hCenterO, ?_⟩
  let State := {x : X × P // x ∈ N ∧ zero x}
  let Native := {y : P × M // y ∈ O ∧ native y}
  let StateK := {x : X × K // x ∈ NK ∧ zero (iX x)}
  let NativeK := {y : K × M // y ∈ OK ∧ native (iY y)}
  let a (x : StateK) : State := ⟨iX x.val, x.property⟩
  let b (y : NativeK) : Native := ⟨iY y.val, y.property⟩
  have haContinuous : Continuous a :=
    (hiX.comp continuous_subtype_val).subtype_mk _
  have hbContinuous : Continuous b :=
    (hiY.comp continuous_subtype_val).subtype_mk _
  have haInjective : Injective a := by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : State ↦ z.val.1) hxy
    · exact Subtype.ext (congrArg (fun z : State ↦ z.val.2) hxy)
  have hbInjective : Injective b := by
    intro x y hxy
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun z : Native ↦ z.val.1) hxy)
    · exact congrArg (fun z : Native ↦ z.val.2) hxy
  have hInverseParameter (y : Native) : (e.symm y).val.2 = y.val.1 := by
    exact (hParameter (e.symm y)).symm.trans
      (congrArg (fun z : Native ↦ z.val.1) (e.apply_symm_apply y))
  let f (x : StateK) : NativeK :=
    ⟨(x.val.2, (e (a x)).val.2), by
      have hPair : iY (x.val.2, (e (a x)).val.2) = (e (a x)).val :=
        Prod.ext (hParameter (a x)).symm rfl
      change iY (x.val.2, (e (a x)).val.2) ∈ O ∧
        native (iY (x.val.2, (e (a x)).val.2))
      rw [hPair]
      exact (e (a x)).property⟩
  let g (y : NativeK) : StateK :=
    ⟨((e.symm (b y)).val.1, y.val.1), by
      have hPair : iX ((e.symm (b y)).val.1, y.val.1) = (e.symm (b y)).val :=
        Prod.ext rfl (hInverseParameter (b y)).symm
      change iX ((e.symm (b y)).val.1, y.val.1) ∈ N ∧
        zero (iX ((e.symm (b y)).val.1, y.val.1))
      rw [hPair]
      exact (e.symm (b y)).property⟩
  have hb_f (x : StateK) : b (f x) = e (a x) := by
    apply Subtype.ext
    exact Prod.ext (hParameter (a x)).symm rfl
  have ha_g (y : NativeK) : a (g y) = e.symm (b y) := by
    apply Subtype.ext
    exact Prod.ext rfl (hInverseParameter (b y)).symm
  have hFirstK : Continuous (fun x : StateK ↦ x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hSecondM : Continuous (fun x : StateK ↦ (e (a x)).val.2) :=
    (continuous_snd.comp continuous_subtype_val).comp (e.continuous.comp haContinuous)
  have hf : Continuous f := (hFirstK.prodMk hSecondM).subtype_mk _
  have hFirstX : Continuous (fun y : NativeK ↦ (e.symm (b y)).val.1) :=
    (continuous_fst.comp continuous_subtype_val).comp (e.symm.continuous.comp hbContinuous)
  have hSecondK : Continuous (fun y : NativeK ↦ y.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hg : Continuous g := (hFirstX.prodMk hSecondK).subtype_mk _
  have hLeft : LeftInverse g f := by
    intro x
    apply haInjective
    calc
      a (g (f x)) = e.symm (b (f x)) := ha_g (f x)
      _ = e.symm (e (a x)) := congrArg e.symm (hb_f x)
      _ = a x := e.symm_apply_apply (a x)
  have hRight : RightInverse g f := by
    intro y
    apply hbInjective
    calc
      b (f (g y)) = e (a (g y)) := hb_f (g y)
      _ = e (e.symm (b y)) := congrArg e (ha_g y)
      _ = b y := e.apply_symm_apply (b y)
  let eK : StateK ≃ₜ NativeK :=
    { toFun := f
      invFun := g
      left_inv := hLeft
      right_inv := hRight
      continuous_toFun := hf
      continuous_invFun := hg }
  refine ⟨eK, ?_⟩
  intro x
  rfl

end JainFirst.Pairwise.NativeRelativeContinuationMoving
