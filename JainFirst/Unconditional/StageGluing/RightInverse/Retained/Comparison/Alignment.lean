module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Interfaces
public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.ParamCoefficients
public import JainFirst.Unconditional.StageGluing.Frames.Transport.FrameAlgebra
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.ParamCoefficients
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-!
# Package B, part 1: the constant alignment of two transports

Two compatible cores `m`, `u` with rotation transports `T`, `Tu` such that on a strip region
`s ∈ Ω` the core `m` is the translate by `c` of `u` and its transport is the translated one times a
constant matrix `K` (`ShiftedOn`): this is the shape of the retained restored preglue against the
left model (`left_eq`, `preglue_column_left`, shift `+R`, `K = leftAlign R`) and against the right
model (shift `-R`, `K = rightAlign R`).

`alignment T Tu q₁ q₂` is the fibre map `Tu.tangentFromModel q₂⁻¹ ∘ T.tangentFromModel q₁`
(restored model fibre → model fibre of `u`) read at one reference point of the region. Under
`ShiftedOn`:

* `ShiftedOn.direction`: `K` times the restored direction is the `u`-direction of the aligned
  displacement (the identity `K ∘ L_m = L_u ∘ e` of the plan, at every matrix argument);
* `ShiftedOn.norm_apply`: the alignment is an isometry of the sup norm (per-dart isometries);
* `ShiftedOn.tangentFromModel`: at every point of the region the two transported tangents agree.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.Frames.Transport
  (transpose_mul_self_of_mem mul_transpose_self_of_mem)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-! ## The alignment -/

/-- The constant alignment of two transports read at the reference points `q₁`, `q₂`: the model
fibre of `U₁` at `q₁` is carried to the tangent space, identified with that of `U₂` at `q₂`, and
read back in the model fibre of `U₂`. -/
def alignment {D : Type} [Fintype D] {U₁ U₂ : C(ChordInterval × ChordInterval, D → UnitSphere)}
    (T₁ : StripProductTransport U₁) (T₂ : StripProductTransport U₂)
    (q₁ q₂ : ChordInterval × ChordInterval) :
    (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) :=
  (T₁.tangentFromModel q₁).trans
    ((tangentSpaceCast (sphereProductModel D) (U₁ q₁) (U₂ q₂)).trans
      (T₂.tangentFromModel q₂).symm)

theorem tangentFromModel_alignment {D : Type} [Fintype D]
    {U₁ U₂ : C(ChordInterval × ChordInterval, D → UnitSphere)}
    (T₁ : StripProductTransport U₁) (T₂ : StripProductTransport U₂)
    (q₁ q₂ : ChordInterval × ChordInterval) (x : D → EuclideanSpace ℝ (Fin 2)) :
    @Eq (D → EuclideanSpace ℝ (Fin 2)) (T₂.tangentFromModel q₂ (alignment T₁ T₂ q₁ q₂ x))
      (T₁.tangentFromModel q₁ x) := by
  change T₂.tangentFromModel q₂ ((T₂.tangentFromModel q₂).symm
    (tangentSpaceCast (sphereProductModel D) (U₁ q₁) (U₂ q₂) (T₁.tangentFromModel q₁ x))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-! ## Direction maps -/

theorem direction_apply {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
    (M : Dart E → Matrix (Fin 3) (Fin 3) ℝ) (x : Dart E → EuclideanSpace ℝ (Fin 2)) (d : Dart E) :
    mixedStageCompatibleCoreSpatialDirection G a m M x d =
      M d *ᵥ mixedStageCompatibleCoreSpatialDirection G a m (fun _ ↦ 1) x d := by
  simp only [mixedStageCompatibleCoreSpatialDirection, Matrix.one_mulVec]

theorem norm_direction_one {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
    (x : Dart E → EuclideanSpace ℝ (Fin 2)) (d : Dart E) :
    ‖(toLp 2 (mixedStageCompatibleCoreSpatialDirection G a m (fun _ ↦ 1) x d) :
      EuclideanSpace ℝ (Fin 3))‖ = ‖x d‖ := by
  have h := Nonlinear.Lipschitz.coreDirection_norm G a m x d
  have he : mixedStageCompatibleCoreSpatialDirection G a m (fun _ ↦ 1) x d =
      Nonlinear.Lipschitz.coreDirection G a m x d := by
    simp only [mixedStageCompatibleCoreSpatialDirection, Nonlinear.Lipschitz.coreDirection,
      Matrix.one_mulVec]
  rw [he]
  exact h

theorem dartRawTangent_congr {E : Type} [Fintype E] {x y : Dart E → UnitSphere} (h : x = y)
    (v : Dart E → EuclideanSpace ℝ (Fin 2)) (d : Dart E) :
    dartRawTangent x v d = dartRawTangent y v d := by
  subst h
  rfl

/-- Orthogonal matrices preserve the Euclidean norm. -/
theorem norm_toLp_mulVec {K : Matrix (Fin 3) (Fin 3) ℝ} (hK : Kᵀ * K = 1) (v : Fin 3 → ℝ) :
    ‖(toLp 2 (K *ᵥ v) : EuclideanSpace ℝ (Fin 3))‖ = ‖(toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  have key : ∀ x y : Fin 3 → ℝ, (K *ᵥ x) ⬝ᵥ (K *ᵥ y) = x ⬝ᵥ y := by
    intro x y
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hK,
      Matrix.one_mulVec]
  have hd : (K *ᵥ v) ⬝ᵥ (K *ᵥ v) = v ⬝ᵥ v := key v v
  have hn (w : Fin 3 → ℝ) : ‖(toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (w ⬝ᵥ w) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp only [Real.norm_eq_abs, dotProduct, pow_two, abs_mul_abs_self]
  rw [hn, hn, hd]

/-- The ambient reading of a tangent of the sphere product is injective. -/
theorem dartRawTangent_injective {E : Type} [Fintype E] (y : Dart E → UnitSphere)
    {v w : Dart E → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ d, dartRawTangent y v d = dartRawTangent y w d) : v = w := by
  funext d
  have hd := h d
  have hsub : sphereRawTangent (y d) (v d - w d) = 0 := by
    change ofLp (mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) (y d) (v d - w d)) = 0
    rw [map_sub]
    change sphereRawTangent (y d) (v d) - sphereRawTangent (y d) (w d) = 0
    exact sub_eq_zero.2 hd
  have hn := norm_mvfderiv_unitSphere_coe (y d) (v d - w d)
  have h0 : mvfderiv (𝓡 2) (fun x : UnitSphere ↦ (x : Vec3)) (y d) (v d - w d) = 0 := by
    apply ofLp_injective (p := 2)
    exact hsub
  rw [h0, norm_zero] at hn
  have h1 : ‖v d - w d‖ = 0 := hn.symm
  exact sub_eq_zero.1 (norm_eq_zero.1 h1)

/-! ## Shifted cores -/

/-- **Shifted on a region.** On the strip region `s ∈ Ω` the straightened core `m` (axes `a'`) is
the translate by `c` of the straightened core `u` (axes `a`), and the transport `T` of `m` is the
translated transport `Tu` of `u` times the constant matrix `K` (per dart). -/
structure ShiftedOn {V E : Type} [Fintype E] {G : Graph V E} {stage : Finset E}
    {a' a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    (T : StripProductTransport (m.straightened a')) (Tu : StripProductTransport (u.straightened a))
    (Ω : Set ℝ) (c : ℝ) (K : Dart E → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  map_eq : ∀ s ∈ Ω, ∀ t : ChordInterval,
    m.straightened a' (stripParameter s, t) = u.straightened a (stripParameter (s + c), t)
  matrix_eq : ∀ s ∈ Ω, ∀ (t : ChordInterval) (d : Dart E),
    (T.coords d).matrix (stripParameter s, t) =
      (Tu.coords d).matrix (stripParameter (s + c), t) * K d

namespace ShiftedOn

variable {V E : Type} [Fintype E] {G : Graph V E} {stage : Finset E}
  {a' a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
  {T : StripProductTransport (m.straightened a')} {Tu : StripProductTransport (u.straightened a)}
  {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ}

/-- The alignment at the reference point `s₀` of the region (time `chordStart`). -/
def align (_ : ShiftedOn T Tu Ω c K) (s₀ : ℝ) :
    (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  alignment T Tu (stripParameter s₀, chordStart) (stripParameter (s₀ + c), chordStart)

/-- The constant matrices are orthogonal. -/
theorem transpose_mul_self (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) (d : Dart E) :
    (K d)ᵀ * K d = 1 := by
  let N := (Tu.coords d).matrix (stripParameter (s₀ + c), chordStart)
  let M := (T.coords d).matrix (stripParameter s₀, chordStart)
  have hN : N * Nᵀ = 1 := mul_transpose_self_of_mem ((Tu.coords d).orthogonal _)
  have hN' : Nᵀ * N = 1 := transpose_mul_self_of_mem ((Tu.coords d).orthogonal _)
  have hM : Mᵀ * M = 1 := transpose_mul_self_of_mem ((T.coords d).orthogonal _)
  have hK : K d = Nᵀ * M := by
    have he : M = N * K d := h.matrix_eq s₀ hs₀ chordStart d
    rw [he, ← Matrix.mul_assoc, hN', Matrix.one_mul]
  rw [hK, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc N, hN, Matrix.one_mul, hM]

/-- **The base identity** `K ∘ L_m = L_u ∘ e` (per dart), with `L` the direction maps of the two
cores at the identity matrices. -/
theorem direction_one (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω)
    (x : Dart E → EuclideanSpace ℝ (Fin 2)) (d : Dart E) :
    K d *ᵥ mixedStageCompatibleCoreSpatialDirection G a' m (fun _ ↦ 1) x d =
      mixedStageCompatibleCoreSpatialDirection G a u (fun _ ↦ 1) (h.align s₀ x) d := by
  let q₁ : ChordInterval × ChordInterval := (stripParameter s₀, chordStart)
  let q₂ : ChordInterval × ChordInterval := (stripParameter (s₀ + c), chordStart)
  have hU : m.straightened a' q₁ = u.straightened a q₂ := h.map_eq s₀ hs₀ chordStart
  have h₁ := congrFun (mixedStageCompatibleCoreSpatialDirection_eq_native G a' m T q₁ x) d
  have h₂ := congrFun (mixedStageCompatibleCoreSpatialDirection_eq_native G a u Tu q₂
    (h.align s₀ x)) d
  have hT : @Eq (Dart E → EuclideanSpace ℝ (Fin 2)) (Tu.tangentFromModel q₂ (h.align s₀ x))
      (T.tangentFromModel q₁ x) := tangentFromModel_alignment T Tu q₁ q₂ x
  have h₃ : dartRawTangent (u.straightened a q₂) (Tu.tangentFromModel q₂ (h.align s₀ x)) d =
      dartRawTangent (m.straightened a' q₁) (T.tangentFromModel q₁ x) d := by
    rw [hT]
    exact dartRawTangent_congr hU.symm _ d
  rw [direction_apply] at h₁ h₂
  let N := (Tu.coords d).matrix q₂
  have hN : Nᵀ * N = 1 := transpose_mul_self_of_mem ((Tu.coords d).orthogonal _)
  have hM : T.matrixMap q₁ d = N * K d := h.matrix_eq s₀ hs₀ chordStart d
  have h₂' : N *ᵥ mixedStageCompatibleCoreSpatialDirection G a u (fun _ ↦ 1) (h.align s₀ x) d =
      dartRawTangent (m.straightened a' q₁) (T.tangentFromModel q₁ x) d := h₂.trans h₃
  calc K d *ᵥ mixedStageCompatibleCoreSpatialDirection G a' m (fun _ ↦ 1) x d
      = Nᵀ *ᵥ (N *ᵥ (K d *ᵥ mixedStageCompatibleCoreSpatialDirection G a' m (fun _ ↦ 1) x d)) := by
        rw [Matrix.mulVec_mulVec _ Nᵀ N, hN, Matrix.one_mulVec]
    _ = Nᵀ *ᵥ (N *ᵥ mixedStageCompatibleCoreSpatialDirection G a u (fun _ ↦ 1)
          (h.align s₀ x) d) := by
        rw [Matrix.mulVec_mulVec _ N (K d), ← hM, h₁, ← h₂']
    _ = _ := by rw [Matrix.mulVec_mulVec _ Nᵀ N, hN, Matrix.one_mulVec]

/-- **The identity `K ∘ L_m = L_u ∘ e` at every matrix argument.** -/
theorem direction (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω)
    (M : Dart E → Matrix (Fin 3) (Fin 3) ℝ) (x : Dart E → EuclideanSpace ℝ (Fin 2)) :
    mixedStageCompatibleCoreSpatialDirection G a' m (fun d ↦ M d * K d) x =
      mixedStageCompatibleCoreSpatialDirection G a u M (h.align s₀ x) := by
  funext d
  rw [direction_apply, direction_apply G a u, ← Matrix.mulVec_mulVec, h.direction_one hs₀]

/-- The alignment is a per-dart isometry. -/
theorem norm_apply_dart (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω)
    (x : Dart E → EuclideanSpace ℝ (Fin 2)) (d : Dart E) :
    ‖h.align s₀ x d‖ = ‖x d‖ := by
  rw [← norm_direction_one G a u (h.align s₀ x) d, ← h.direction_one hs₀ x d,
    norm_toLp_mulVec (h.transpose_mul_self hs₀ d), norm_direction_one]

/-- The alignment is an isometry of the sup norm. -/
theorem norm_apply (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω)
    (x : Dart E → EuclideanSpace ℝ (Fin 2)) : ‖h.align s₀ x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun d ↦
      (h.norm_apply_dart hs₀ x d).le.trans (norm_le_pi_norm x d)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d ↦
      (h.norm_apply_dart hs₀ x d).symm.le.trans (norm_le_pi_norm (h.align s₀ x) d)

theorem norm_symm_apply (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω)
    (x : Dart E → EuclideanSpace ℝ (Fin 2)) : ‖(h.align s₀).symm x‖ = ‖x‖ := by
  conv_rhs => rw [← (h.align s₀).apply_symm_apply x]
  exact (h.norm_apply hs₀ _).symm

theorem norm_le_one (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) :
    ‖((h.align s₀ : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) :
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (h.norm_apply hs₀ x).le

theorem norm_symm_le_one (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) :
    ‖(((h.align s₀).symm : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ]
      (Dart E → EuclideanSpace ℝ (Fin 2))) :
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (h.norm_symm_apply hs₀ x).le

/-- **Transported tangents agree on the region.** -/
theorem tangentFromModel (h : ShiftedOn T Tu Ω c K) {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {s : ℝ} (hs : s ∈ Ω)
    (t : ChordInterval) (x : Dart E → EuclideanSpace ℝ (Fin 2)) :
    @Eq (Dart E → EuclideanSpace ℝ (Fin 2)) (T.tangentFromModel (stripParameter s, t) x)
      (Tu.tangentFromModel (stripParameter (s + c), t) (h.align s₀ x)) := by
  let q₁ : ChordInterval × ChordInterval := (stripParameter s, t)
  let q₂ : ChordInterval × ChordInterval := (stripParameter (s + c), t)
  have hU : m.straightened a' q₁ = u.straightened a q₂ := h.map_eq s hs t
  have hM : T.matrixMap q₁ = fun d ↦ Tu.matrixMap q₂ d * K d :=
    funext fun d ↦ h.matrix_eq s hs t d
  apply dartRawTangent_injective (m.straightened a' q₁)
  intro d
  have h₁ := congrFun (mixedStageCompatibleCoreSpatialDirection_eq_native G a' m T q₁ x) d
  have h₂ := congrFun (mixedStageCompatibleCoreSpatialDirection_eq_native G a u Tu q₂
    (h.align s₀ x)) d
  rw [hM, h.direction hs₀ (Tu.matrixMap q₂)] at h₁
  rw [← h₁, h₂]
  exact dartRawTangent_congr hU.symm _ d

end ShiftedOn

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
