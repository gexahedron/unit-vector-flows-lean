module

public import JainFirst.Pairwise.TrineSpatialCappedPhaseIndex
public import JainFirst.Pairwise.TrineSpatialHeightFamilyWeight
public import JainFirst.Pairwise.TrineSpatialPrescribedEndFactors
import all JainFirst.Pairwise.TrineSpatialCappedPhaseIndex
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight

/-!
# One endpoint normalization for the four actual height chords

Reference stationary strips for the standard height datum provide one
unitary frame pair and one oriented diagonal factorization at each chord.
Equality of the physical normalized end readouts then identifies those
reference planes with every actual end, before the compatible datum or
strip is chosen. The complete tangent readout is also coherent along the
whole chord face, not only at its two boundary points.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Elementwise Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "U₃" => Matrix.unitaryGroup (Fin 3) ℂ
local notation "O₃" => Matrix.unitaryGroup (Fin 3) ℝ
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "MatR" => Matrix (Fin 3) (Fin 3) ℝ
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "J₀" => triangleProductStructure
local instance trineChordEndFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- Independently chosen physical model readouts agree on every vector
along a common labelled chord, even for different compatible data with
the same prescribed Hamiltonian. -/
theorem TrineSpatialHeightModelReadout.endReadout_eq_of_prescribedHeight
    {D E : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {input' output' : HamiltonianChord E globalTrine globalEquators}
    {u : Strip D input output} {v : Strip E input' output'}
    {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {S : StripProductTransport (trineSpatialIndexedMap v.map)}
    {k l : Bool → Bool × Bool}
    (R : TrineSpatialHeightModelReadout u T k) (R' : TrineSpatialHeightModelReadout v S l)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, E.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (out out' : Bool) (hkl : k out = l out') (t : I) (w : Fibre) :
    trineSpatialIndexNativeNormalizedFrame u.map T R.frame (side out, t) w =
      trineSpatialIndexNativeNormalizedFrame v.map S R'.frame (side out', t) w := by
  have hData : D.hamiltonian = E.hamiltonian := by
    ext z
    exact (hH z.1 z.2).trans (hH' z.1 z.2).symm
  have hFlow : chordFlow D (t : ℝ) 0 = chordFlow E (t : ℝ) 0 := by
    unfold chordFlow chordVectorField
    rw [hData]
  rw [R.native_endFormula, R'.native_endFormula, hkl, hFlow]

/-- A fixed reference frame pair and angle family for every actual chord
label. The final field identifies their literal planes with every actual
physical normalized end of the prescribed-height family. -/
structure TrineChordEndNormalization (ε : ℝ) where
  frame : (Bool × Bool) → Bool → U₃
  leftFactor : (Bool × Bool) → O₃
  rightFactor : (Bool × Bool) → O₃
  angle : (Bool × Bool) → Fin 3 → ℝ
  left_oriented : ∀ c, (leftFactor c : MatR).det = 1
  right_oriented : ∀ c, (rightFactor c : MatR).det = 1
  factor : ∀ c, (frame c false)⁻¹ * frame c true =
    stripOrthogonalComplexification (leftFactor c) *
      unitaryTorusHom _ (fun i ↦ Circle.exp (-angle c i)) *
        stripOrthogonalComplexification (rightFactor c)
  planes_eq : ∀ (D : StripData trineProductForm)
    (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (input output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (k : Bool → Bool × Bool)
    (_ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (R : TrineSpatialHeightModelReadout u T k) (out b : Bool),
      (frame (k out) b : Mat).realImage = R.endPlanes out b

/-- The fixed integer modal contribution assigned to one underlying chord. -/
def TrineChordEndNormalization.modalIndex {ε : ℝ}
    (E : TrineChordEndNormalization ε) (c : Bool × Bool) : ℤ :=
  ∑ i, ⌊-E.angle c i / Real.pi⌋

/-- Boundary-frame end `false` is the negative longitudinal end (output),
while end `true` is the positive longitudinal end (input). -/
def TrineChordEndNormalization.endAngles {ε : ℝ}
    (E : TrineChordEndNormalization ε) (k : Bool → Bool × Bool) : Bool → Fin 3 → ℝ :=
  fun d ↦ E.angle (k (!d))

/-- The modal term uses the same fixed chord function at both ends. -/
theorem TrineChordEndNormalization.modalDifference {ε : ℝ}
    (E : TrineChordEndNormalization ε) (k : Bool → Bool × Bool) :
    (∑ i, (⌊-E.endAngles k false i / Real.pi⌋ -
      ⌊-E.endAngles k true i / Real.pi⌋)) =
      E.modalIndex (k true) - E.modalIndex (k false) := by
  simp only [TrineChordEndNormalization.endAngles, Bool.not_false, Bool.not_true,
    Finset.sum_sub_distrib, TrineChordEndNormalization.modalIndex]

/-- One actual reference normalization is constructed before all
compatible data, strips, transports, and choices of physical readout. -/
theorem exists_trineChordEndNormalization
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    Nonempty (TrineChordEndNormalization ε) := by
  classical
  let D₀ := heightData ε
  let hH₀ := heightData_hamiltonian ε
  let c (b : Bool × Bool) := prescribedHeightChord D₀ ε hH₀ b.1 b.2
  have ha₀ (b : Bool × Bool) (out : Bool) (t : I) :
      (if out then c b else c b).val t = globalArcEndPoint b.1 b.2 := by
    simp only [ite_self, prescribedHeightChord_apply, c]
  have hRound₀ : ∀ b : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint b.1 b.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D₀.complexStructure.tangentEndomorphism (t, p) w = J₀ p w := by
    intro b
    exact ⟨univ, isOpen_univ, mem_univ _, fun t _ p _ w ↦ heightData_structure ε t p w⟩
  let v (b : Bool × Bool) := chordStationaryStrip D₀ (c b)
  have hSmooth (b : Bool × Bool) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap (v b).map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn (v b).smooth
  choose T hCert using fun b : Bool × Bool ↦
    exists_stripProductTransport_certified (trineSpatialIndexedMap (v b).map) (hSmooth b)
  obtain ⟨γ, hγ, hDecay⟩ :=
    exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := half_pos hγ
  have hg' : γ / 2 < γ := half_lt_self hγ
  let R₀ (b : Bool × Bool) : TrineSpatialHeightModelReadout (v b) (T b) (fun _ ↦ b) :=
    Classical.choice (exists_trineSpatial_heightReadout (v b) (T b) ε hH₀
      (fun _ ↦ b) (ha₀ b) hRound₀ (hCert b) hg
      (hDecay D₀ hH₀ hRound₀ (c b) (c b) (v b) _ hg hg'))
  obtain ⟨κ, hκ, hEnd⟩ := exists_trineSpatial_heightFamily_uniformEndGap ε hε hπ
  have hδ : 0 < κ / 2 := half_pos hκ
  have hδκ : κ / 2 < κ := half_lt_self hκ
  have hFrames (b : Bool × Bool) : ∃ W : Bool → U₃,
      ∀ j, (W j : Mat).realImage = (R₀ b).endPlanes false j := by
    obtain ⟨hTrans, hInv⟩ := hEnd D₀ hH₀ (c b) (c b) (v b) (T b)
      (fun _ ↦ b) (ha₀ b) (R₀ b)
    have hPhase := (R₀ b).fredholm_cappedPhaseIndex (hCert b) hg
      (hDecay D₀ hH₀ hRound₀ (c b) (c b) (v b) _ hg hg') (ha₀ b)
      hδ.le hδκ hTrans hInv
    obtain ⟨_, _, W, _, _, _, _, _, _, _, _, _, _, _, _, hW, _⟩ := hPhase
    exact ⟨fun j ↦ W j true, fun j ↦ hW j true⟩
  choose W hW using hFrames
  have hTransW (b : Bool × Bool) : Disjoint (realSubspace (Fin 3))
      (((W b false)⁻¹ * W b true : U₃) : Mat).realImage := by
    have hTrans := (hEnd D₀ hH₀ (c b) (c b) (v b) (T b)
      (fun _ ↦ b) (ha₀ b) (R₀ b)).1 false
    exact stripUnitaryPair_end_transverse_of_boundaryFrames ((R₀ b).endPlanes false)
      (W b) (hW b) hTrans
  choose L K q hL hK hFactor using fun b : Bool × Bool ↦
    exists_stripUnitaryEnd_oriented_factor ((W b false)⁻¹ * W b true) (hTransW b)
  refine ⟨⟨W, L, K, q, hL, hK, hFactor, ?_⟩⟩
  intro D hH input output u S k ha R out j
  have he : R.endPlanes out j = (R₀ (k out)).endPlanes false j :=
    R.limitPlanes_eq_of_prescribedHeight (R₀ (k out)) ε hH hH₀ ha (ha₀ (k out)) out false rfl j
  exact (hW (k out) j).trans he.symm

end JainFirst.Pairwise.TrineAmbient
