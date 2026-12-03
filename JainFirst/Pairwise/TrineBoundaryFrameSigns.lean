module

public import JainFirst.Pairwise.TrineBoundaryRotationFrames
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison
import all JainFirst.Native.StripAnalysis.StripBoundarySignParity
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Native.SliceStationaryStrips
import all TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.Convex.Contractible

/-!
# Boundary frame changes at both compactified strip ends

The explicit global rotation frames determine the product of the two endpoint
intersection signs. Any continuous frame of the same physical tangent planes
has the same endpoint sign product. No choice of a brane orientation or of a
continuous orthonormal basis along the strip is needed for this comparison.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (denseRange_stripParameter)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "R³" => (Fin 3 → ℝ)
local notation "Ambient" => (Vec3 × (Vec3 × Vec3))
local notation "B" => trineArcBrane

/-- Independent equatorial rotations as a continuous linear map into the
native tangent space. Linearity is checked through the injective ambient
inclusion differential. -/
def torusRotationFrame (p : TrineProduct) : R³ →L[ℝ] TangentSpace I₃ p :=
  LinearMap.toContinuousLinearMap
    { toFun := heightTorusRotationFrame p
      map_add' := by
        intro a b
        apply globalEuclideanEmbedding_derivative_injective p
        rw [map_add, ← torusRawRotationFrame_eq, ← torusRawRotationFrame_eq,
          ← torusRawRotationFrame_eq, map_add]
      map_smul' := by
        intro r a
        apply globalEuclideanEmbedding_derivative_injective p
        rw [map_smul, ← torusRawRotationFrame_eq, ← torusRawRotationFrame_eq, map_smul]
        rfl }

@[simp] theorem torusRotationFrame_apply (p : TrineProduct) (a : R³) :
    torusRotationFrame p a = heightTorusRotationFrame p a := rfl

/-- The native tangent frames in lower and upper strip order. -/
def trineBoundaryRotationFrame (side : Bool) (p : TrineProduct) :
    R³ →L[ℝ] TangentSpace I₃ p :=
  if side then torusRotationFrame p else trineRotationFrame p

/-- The two fixed physical boundary frames, in strip order. -/
def trineBoundaryRawRotationFrame (side : Bool) (p : TrineProduct) : R³ →L[ℝ] Ambient :=
  if side then torusRawRotationFrame p else trineRawRotationFrame p

/-- The raw frame is the actual ambient inclusion derivative of its native
tangent frame. -/
theorem trineBoundaryRawRotationFrame_eq (side : Bool) (p : TrineProduct) :
    trineBoundaryRawRotationFrame side p =
      (mvfderiv I₃ globalEuclideanEmbedding p).comp (trineBoundaryRotationFrame side p) := by
  cases side
  · exact trineRawRotationFrame_eq p
  · apply ContinuousLinearMap.ext
    intro a
    exact torusRawRotationFrame_eq p a

/-- The raw rotation frame is continuous on the whole ambient sphere product. -/
theorem continuous_trineBoundaryRawRotationFrame (side : Bool) :
    Continuous (trineBoundaryRawRotationFrame side) := by
  cases side
  · exact continuous_trineRawRotationFrame
  · exact continuous_torusRawRotationFrame

/-- Its restriction to the actual labelled boundary is injective. -/
theorem trineBoundaryRawRotationFrame_injective (side : Bool) (p : (B side).carrier) :
    Injective (trineBoundaryRawRotationFrame side ((B side).embedding p)) := by
  cases side
  · exact trineRawRotationFrame_injective p.val p.property
  · exact torusRawRotationFrame_injective p.val p.property

/-- Its range is exactly the derivative of the actual retained brane embedding. -/
theorem trineBoundaryRawRotationFrame_range (side : Bool) (p : (B side).carrier) :
    (trineBoundaryRawRotationFrame side ((B side).embedding p)).range =
      (mvfderiv (B side).model (globalEuclideanEmbedding ∘ (B side).embedding) p).range := by
  cases side
  · exact trineRawRotationFrame_range p
  · exact torusRawRotationFrame_range p

/-- A continuous physical frame on a compact boundary path is obtained from
the fixed rotation frame by real coordinate changes of constant sign. -/
theorem exists_trineBoundaryFrameChange (side : Bool) (p : C(ChordInterval, (B side).carrier))
    (C : C(ChordInterval, R³ →L[ℝ] Ambient)) (hC : ∀ t, Injective (C t))
    (hplane : ∀ s : ℝ, (C (stripParameter s)).range =
      (mvfderiv (B side).model (globalEuclideanEmbedding ∘ (B side).embedding)
        (p (stripParameter s))).range) :
    ∃ M : ChordInterval → (R³ ≃ₗ[ℝ] R³),
      (∀ t a, trineBoundaryRawRotationFrame side ((B side).embedding (p t)) (M t a) = C t a) ∧
      Continuous (fun t ↦ LinearMap.det (M t).toLinearMap) ∧
      0 < LinearMap.det (M chordStart).toLinearMap * LinearMap.det (M chordFinish).toLinearMap := by
  let A (t : ChordInterval) := trineBoundaryRawRotationFrame side ((B side).embedding (p t))
  have hA : Continuous A :=
    (continuous_trineBoundaryRawRotationFrame side).comp
      ((trineArcBrane_isSmoothEmbedding side).contMDiff.continuous.comp p.continuous)
  have hAi (t : ChordInterval) : Injective (A t) := trineBoundaryRawRotationFrame_injective side (p t)
  have hR₀ (s : ℝ) : (C (stripParameter s)).range = (A (stripParameter s)).range :=
    (hplane s).trans (trineBoundaryRawRotationFrame_range side (p (stripParameter s))).symm
  have hR (t : ChordInterval) : (C t).range = (A t).range :=
    stripFrame_range_eq_of_dense denseRange_stripParameter hA C.continuous hAi hC
      (fun t ht ↦ by obtain ⟨s, rfl⟩ := ht; exact hR₀ s) t
  let M (t : ChordInterval) := stripFrameChange (A t) (C t) (hAi t) (hC t) (hR t)
  have hM : Continuous fun t ↦ LinearMap.det (M t).toLinearMap :=
    continuous_det_stripFrameChange hA C.continuous hAi hC hR
  let : PreconnectedSpace ChordInterval :=
    Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  refine ⟨M, fun t a ↦ stripFrameChange_apply _ _ _ _ _ a, hM, ?_⟩
  exact mul_pos_of_continuous_ne_zero hM
    (fun t ↦ by rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det (M t)).ne_zero)
    chordStart chordFinish

/-- The actual closed boundary path of every native strip, valued in its
literal retained brane carrier. -/
def trineStripBoundaryPath {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Floer.Strip D input output) (side : Bool) : C(ChordInterval, (B side).carrier) where
  toFun t := by
    cases side
    · exact ⟨u.map (t, chordStart), u.atLower t⟩
    · exact ⟨u.map (t, chordFinish), u.atUpper t⟩
  continuous_toFun := by
    cases side <;> exact (u.map.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Every actual native strip has the constant-sign frame comparison along
both compactified boundary paths. The tangent-range hypothesis is required
only at finite longitudinal parameters. -/
theorem exists_trineStripBoundaryFrameChange {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Floer.Strip D input output) (side : Bool)
    (C : C(ChordInterval, R³ →L[ℝ] Ambient)) (hC : ∀ t, Injective (C t))
    (hplane : ∀ s : ℝ, (C (stripParameter s)).range =
      (mvfderiv (B side).model (globalEuclideanEmbedding ∘ (B side).embedding)
        (trineStripBoundaryPath u side (stripParameter s))).range) :
    ∃ M : ChordInterval → (R³ ≃ₗ[ℝ] R³),
      (∀ t a, trineBoundaryRawRotationFrame side
        ((B side).embedding (trineStripBoundaryPath u side t)) (M t a) = C t a) ∧
      Continuous (fun t ↦ LinearMap.det (M t).toLinearMap) ∧
      0 < LinearMap.det (M chordStart).toLinearMap * LinearMap.det (M chordFinish).toLinearMap :=
  exists_trineBoundaryFrameChange side (trineStripBoundaryPath u side) C hC hplane

/-- The native endpoint pairing of arbitrary lower and upper frames, with the
upper frame transported by the actual reverse height flow. -/
def heightEndpointFramePairing (other input : Bool) (ε : ℝ)
    (F : Bool → R³ →ₗ[ℝ] TangentSpace I₃ (globalArcEndPoint other input)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  symplecticBoundaryPairingMatrix
    (isSymplectic_trineProductForm.isNondegenerate.symplecticFormAt (globalArcEndPoint other input))
    (F false)
    ((mfderiv I₃ I₃ (trineInterpolatedFlow ε 1 (-1))
      (globalArcEndPoint other input)).toLinearMap ∘ₗ F true)

/-- The explicit endpoint determinant is the pairing of the two global
physical rotation frames. -/
theorem heightEndpointFramePairing_rotation (other input : Bool) (ε : ℝ) :
    heightEndpointFramePairing other input ε
      (fun side ↦ (trineBoundaryRotationFrame side (globalArcEndPoint other input)).toLinearMap) =
      heightIntersectionMatrix other input ε := by
  ext i j
  simp only [heightEndpointFramePairing, symplecticBoundaryPairingMatrix,
    SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, trineBoundaryRotationFrame, Bool.false_eq_true, ↓reduceIte,
    trineRotationFrame_apply, torusRotationFrame_apply, heightIntersectionMatrix,
    heightTransportedUpperFrame, heightLowerFrame_eq_rotation, heightUpperFrame_eq_torusRotation]
  rfl

/-- The endpoint determinant changes by the two real frame determinants. -/
theorem det_heightEndpointFramePairing_comp (other input : Bool) (ε : ℝ)
    (F : Bool → R³ →ₗ[ℝ] TangentSpace I₃ (globalArcEndPoint other input))
    (M : Bool → R³ →ₗ[ℝ] R³) :
    (heightEndpointFramePairing other input ε (fun side ↦ F side ∘ₗ M side)).det =
      LinearMap.det (M false) * (heightEndpointFramePairing other input ε F).det *
        LinearMap.det (M true) := by
  unfold heightEndpointFramePairing
  rw [← LinearMap.comp_assoc]
  exact det_symplecticBoundaryPairingMatrix_comp _ _ _ _ _

/-- Continuous frames along the two physical boundaries give the same product
of endpoint signs as the explicit height determinants. Only the finite strip
parameters need a tangent-range check; continuity supplies both ends. -/
theorem heightEndpointFramePairing_sign_product
    (other input : Bool → Bool) (ε : ℝ)
    (p : (side : Bool) → C(ChordInterval, (B side).carrier))
    (C : Bool → C(ChordInterval, R³ →L[ℝ] Ambient))
    (hC : ∀ side t, Injective (C side t))
    (hplane : ∀ side (s : ℝ), (C side (stripParameter s)).range =
      (mvfderiv (B side).model (globalEuclideanEmbedding ∘ (B side).embedding)
        (p side (stripParameter s))).range)
    (hp : ∀ side (d : Bool), (B side).embedding (p side (if d then chordFinish else chordStart)) =
      globalArcEndPoint (other d) (input d))
    (F : (d : Bool) → Bool → R³ →ₗ[ℝ] TangentSpace I₃ (globalArcEndPoint (other d) (input d)))
    (hF : ∀ (d side : Bool) a,
      mvfderiv I₃ globalEuclideanEmbedding (globalArcEndPoint (other d) (input d)) (F d side a) =
        C side (if d then chordFinish else chordStart) a) :
    (0 < (heightEndpointFramePairing (other false) (input false) ε (F false)).det *
      (heightEndpointFramePairing (other true) (input true) ε (F true)).det) ↔
    0 < (heightIntersectionMatrix (other false) (input false) ε).det *
      (heightIntersectionMatrix (other true) (input true) ε).det := by
  choose M hM hMc hMpos using fun side ↦
    exists_trineBoundaryFrameChange side (p side) (C side) (hC side) (hplane side)
  have hFrame (d side : Bool) : F d side =
      (trineBoundaryRotationFrame side (globalArcEndPoint (other d) (input d))).toLinearMap ∘ₗ
        (M side (if d then chordFinish else chordStart)).toLinearMap := by
    apply LinearMap.ext
    intro a
    apply globalEuclideanEmbedding_derivative_injective (globalArcEndPoint (other d) (input d))
    rw [hF]
    have h := hM side (if d then chordFinish else chordStart) a
    rw [hp side d, trineBoundaryRawRotationFrame_eq] at h
    exact h.symm
  have hdet (d : Bool) :
      (heightEndpointFramePairing (other d) (input d) ε (F d)).det =
      LinearMap.det (M false (if d then chordFinish else chordStart)).toLinearMap *
        (heightIntersectionMatrix (other d) (input d) ε).det *
        LinearMap.det (M true (if d then chordFinish else chordStart)).toLinearMap := by
    have h := funext (hFrame d)
    rw [h, det_heightEndpointFramePairing_comp, heightEndpointFramePairing_rotation]
  rw [hdet false, hdet true]
  have hpos := mul_pos (hMpos false) (hMpos true)
  let a := (heightIntersectionMatrix (other false) (input false) ε).det
  let b := (heightIntersectionMatrix (other true) (input true) ε).det
  let m (side : Bool) (t : ChordInterval) := LinearMap.det (M side t).toLinearMap
  change (0 < m false chordStart * a * m true chordStart *
    (m false chordFinish * b * m true chordFinish)) ↔ 0 < a * b
  rw [show m false chordStart * a * m true chordStart *
      (m false chordFinish * b * m true chordFinish) =
      (m false chordStart * m false chordFinish * (m true chordStart * m true chordFinish)) *
        (a * b) by ring]
  exact mul_pos_iff_of_pos_left hpos

/-- The sign comparison for an actual native strip between two literal height
chords. The compactified boundary paths and their endpoint identifications
are supplied by the strip itself. -/
theorem heightStripEndpointFramePairing_sign_product
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (other input : Bool → Bool)
    (u : Floer.Strip D (prescribedHeightChord D ε hH (other true) (input true))
      (prescribedHeightChord D ε hH (other false) (input false)))
    (C : Bool → C(ChordInterval, R³ →L[ℝ] Ambient))
    (hC : ∀ side t, Injective (C side t))
    (hplane : ∀ side (s : ℝ), (C side (stripParameter s)).range =
      (mvfderiv (B side).model (globalEuclideanEmbedding ∘ (B side).embedding)
        (trineStripBoundaryPath u side (stripParameter s))).range)
    (F : (d : Bool) → Bool → R³ →ₗ[ℝ] TangentSpace I₃ (globalArcEndPoint (other d) (input d)))
    (hF : ∀ (d side : Bool) a,
      mvfderiv I₃ globalEuclideanEmbedding (globalArcEndPoint (other d) (input d)) (F d side a) =
        C side (if d then chordFinish else chordStart) a) :
    (0 < (heightEndpointFramePairing (other false) (input false) ε (F false)).det *
      (heightEndpointFramePairing (other true) (input true) ε (F true)).det) ↔
    0 < (heightIntersectionMatrix (other false) (input false) ε).det *
      (heightIntersectionMatrix (other true) (input true) ε).det := by
  apply heightEndpointFramePairing_sign_product other input ε
    (trineStripBoundaryPath u) C hC hplane ?_ F hF
  intro side d
  cases d <;> cases side
  · exact u.atOutput chordStart
  · exact u.atOutput chordFinish
  · exact u.atInput chordStart
  · exact u.atInput chordFinish

private theorem product_pos_iff_orientedIntersectionDegree_eq {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ orientedIntersectionDegree a = orientedIntersectionDegree b := by
  by_cases hA : 0 < a
  · by_cases hB : 0 < b
    · simp [orientedIntersectionDegree, hA, hB, mul_pos hA hB]
    · have hB' : b < 0 := (lt_or_gt_of_ne hb).resolve_right hB
      simp [orientedIntersectionDegree, hA, hB, not_lt_of_gt (mul_neg_of_pos_of_neg hA hB')]
  · have hA' : a < 0 := (lt_or_gt_of_ne ha).resolve_right hA
    by_cases hB : 0 < b
    · simp [orientedIntersectionDegree, hA, hB, not_lt_of_gt (mul_neg_of_neg_of_pos hA' hB)]
    · have hB' : b < 0 := (lt_or_gt_of_ne hb).resolve_right hB
      simp [orientedIntersectionDegree, hA, hB, mul_pos_of_neg_of_neg hA' hB']

/-- For every actual height strip and any continuous physical boundary frames,
the endpoint sign product is positive exactly when the explicit two Boolean
degrees agree. This is the geometric comparison used by operator parity. -/
theorem heightStripEndpointFramePairing_sign_iff_degree
    (D : StripData trineProductForm) (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (other input : Bool → Bool)
    (u : Floer.Strip D (prescribedHeightChord D ε hH (other true) (input true))
      (prescribedHeightChord D ε hH (other false) (input false)))
    (C : Bool → C(ChordInterval, R³ →L[ℝ] Ambient))
    (hC : ∀ side t, Injective (C side t))
    (hplane : ∀ side (s : ℝ), (C side (stripParameter s)).range =
      (mvfderiv (B side).model (globalEuclideanEmbedding ∘ (B side).embedding)
        (trineStripBoundaryPath u side (stripParameter s))).range)
    (F : (d : Bool) → Bool → R³ →ₗ[ℝ] TangentSpace I₃ (globalArcEndPoint (other d) (input d)))
    (hF : ∀ (d side : Bool) a,
      mvfderiv I₃ globalEuclideanEmbedding (globalArcEndPoint (other d) (input d)) (F d side a) =
        C side (if d then chordFinish else chordStart) a) :
    (0 < (heightEndpointFramePairing (other false) (input false) ε (F false)).det *
      (heightEndpointFramePairing (other true) (input true) ε (F true)).det) ↔
    (if other false = input false then (0 : ZMod 2) else 1) =
      (if other true = input true then (0 : ZMod 2) else 1) := by
  rw [heightStripEndpointFramePairing_sign_product D ε hH other input u C hC hplane F hF,
    product_pos_iff_orientedIntersectionDegree_eq
      (det_heightIntersectionMatrix_ne_zero _ _ hε hπ)
      (det_heightIntersectionMatrix_ne_zero _ _ hε hπ)]
  change heightIntersectionDegree (other false) (input false) ε =
    heightIntersectionDegree (other true) (input true) ε ↔ _
  rw [heightIntersectionDegree_eq _ _ hε hπ, heightIntersectionDegree_eq _ _ hε hπ]

end JainFirst.Pairwise.TrineAmbient
