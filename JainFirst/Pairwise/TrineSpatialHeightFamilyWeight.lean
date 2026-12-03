module

public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
public import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.TrineSpatialIndexLimitPlaneGeometry

/-!
# A first-height end interval chosen before the compatible datum

The normalized physical endpoint plane depends only on the height flow,
the chord and the boundary side. Four stationary strips for the fixed round
reference datum therefore determine one inverse interval for every compatible
datum with the same Hamiltonian. No bound on a strip's energy or on the
compatible structure away from its ends is needed.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" j:max => (ite (j = true) chordFinish chordStart : ChordInterval)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Equal physical endpoint values and normalized tangent readouts identify
one limiting plane even when the data, strips and chosen ends differ. -/
theorem trineSpatialIndexNormalizedLimitPlanes_eq_of_commonEndReadout
    (f g : C(Square, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (S : StripProductTransport (trineSpatialIndexedMap g))
    (A : ∀ q : Square, TangentSpace I₃ (f q) ≃L[ℝ] H)
    (C : ∀ q : Square, TangentSpace I₃ (g q) ≃L[ℝ] H)
    (hf : ∀ (j : Bool) (t : I), f (t, edge j) ∈ (trineArcBrane j).support)
    (hg : ∀ (j : Bool) (t : I), g (t, edge j) ∈ (trineArcBrane j).support)
    (out out' j : Bool)
    (hp : f (side out, edge j) = g (side out', edge j))
    (hAC : ∀ w : Fibre, A (side out, edge j) w = C (side out', edge j) w) :
    trineSpatialIndexNormalizedLimitPlanes f T A hf out j =
      trineSpatialIndexNormalizedLimitPlanes g S C hg out' j := by
  have hC (x : H) : ((A (side out, edge j)).symm x : Fibre) =
      (C (side out', edge j)).symm x := by
    apply (A (side out, edge j)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hAC,
      ContinuousLinearEquiv.apply_symm_apply]
  ext x
  rw [trineSpatialIndexNormalizedLimitPlanes_mem, trineSpatialIndexNormalizedLimitPlanes_mem]
  let P (p : TrineProduct) (w : Fibre) : Prop := (trineArcBrane j).TangentAt p w
  change P (f (side out, edge j)) ((A (side out, edge j)).symm x) ↔
    P (g (side out', edge j)) ((C (side out', edge j)).symm x)
  exact iff_of_eq ((congrArg (fun p ↦ P p ((A (side out, edge j)).symm x)) hp).trans
    (congrArg (P (g (side out', edge j))) (hC x)))

/-- For prescribed first-height Hamiltonians, equal chord labels give equal
literal normalized limit planes across independently chosen compatible data. -/
theorem TrineSpatialHeightModelReadout.limitPlanes_eq_of_prescribedHeight
    {D E : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {input' output' : HamiltonianChord E globalTrine globalEquators}
    {u : Strip D input output} {v : Strip E input' output'}
    {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {S : StripProductTransport (trineSpatialIndexedMap v.map)}
    {k l : Bool → Bool × Bool}
    (R : TrineSpatialHeightModelReadout u T k) (R' : TrineSpatialHeightModelReadout v S l)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, E.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (ha' : ∀ (out : Bool) t, (if out then output' else input').val t =
      globalArcEndPoint (l out).1 (l out).2)
    (out out' : Bool) (hkl : k out = l out') (j : Bool) :
    trineSpatialIndexNormalizedLimitPlanes u.map T
      (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u) out j =
    trineSpatialIndexNormalizedLimitPlanes v.map S
      (trineSpatialIndexNativeNormalizedFrame v.map S R'.frame) (trineMaslovStripSupport v) out' j := by
  have hData : D.hamiltonian = E.hamiltonian := by
    ext z
    exact (hH z.1 z.2).trans (hH' z.1 z.2).symm
  have hFlow (t : ℝ) : chordFlow D t 0 = chordFlow E t 0 := by
    unfold chordFlow chordVectorField
    rw [hData]
  apply trineSpatialIndexNormalizedLimitPlanes_eq_of_commonEndReadout
  · have hu (t : I) : u.map (side out, t) = (if out then output else input).val t := by
      cases out
      · exact u.atInput t
      · exact u.atOutput t
    have hv (t : I) : v.map (side out', t) = (if out' then output' else input').val t := by
      cases out'
      · exact v.atInput t
      · exact v.atOutput t
    rw [hu, hv, ha, ha', hkl]
  · intro w
    rw [R.native_endFormula, R'.native_endFormula, hkl, hFlow]

/-- A common inverse interval for all normalized first-height endpoints,
chosen before the compatible datum, the actual strip or its transport.
The normalized readout itself supplies the only end-geometry input here. -/
theorem exists_trineSpatial_heightFamily_uniformEndGap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output)
      (T : StripProductTransport (trineSpatialIndexedMap u.map))
      (k : Bool → Bool × Bool)
      (_ha : ∀ (out : Bool) t, (if out then output else input).val t =
        globalArcEndPoint (k out).1 (k out).2)
      (R : TrineSpatialHeightModelReadout u T k),
      let Q := trineSpatialIndexNormalizedLimitPlanes u.map T
        (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u)
      (∀ out, Disjoint (Q out false) (Q out true)) ∧
      ∀ (out : Bool) (η : ℝ), |η| < κ →
        (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ Q out j) 4).IsInvertible := by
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
          D₀.complexStructure.tangentEndomorphism (t,p) w = J₀ p w := by
    intro b
    exact ⟨univ, isOpen_univ, mem_univ _, fun t _ p _ w ↦ heightData_structure ε t p w⟩
  choose κ hκ hInv using fun b : Bool × Bool ↦
    exists_trineSpatial_heightPair_uniformEndGap (D := D₀) (input := c b) (output := c b)
      ε hε hπ hH₀ (fun _ ↦ b) (ha₀ b) hRound₀
  let v (b : Bool × Bool) := chordStationaryStrip D₀ (c b)
  have hSmooth (b : Bool × Bool) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap (v b).map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn (v b).smooth
  choose S hS using fun b : Bool × Bool ↦
    exists_stripProductTransport_certified (trineSpatialIndexedMap (v b).map) (hSmooth b)
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hg : 0 < γ / 2 := by linarith
  have hg' : γ / 2 < γ := by linarith
  let R₀ (b : Bool × Bool) : TrineSpatialHeightModelReadout (v b) (S b) (fun _ ↦ b) :=
    Classical.choice (exists_trineSpatial_heightReadout (v b) (S b) ε hH₀
      (fun _ ↦ b) (ha₀ b) hRound₀ (hS b) hg
      (hDecay D₀ hH₀ hRound₀ (c b) (c b) (v b) _ hg hg'))
  let K := (Finset.univ : Finset (Bool × Bool)).inf' Finset.univ_nonempty κ
  have hK : 0 < K := (Finset.lt_inf'_iff _).mpr (fun b _ ↦ hκ b)
  refine ⟨K, hK, fun D hH input output u T k ha R ↦ ?_⟩
  have he (out j : Bool) := R.limitPlanes_eq_of_prescribedHeight (R₀ (k out)) ε
    hH hH₀ ha (ha₀ (k out)) out false rfl j
  refine ⟨fun out ↦ ?_, fun out η hη ↦ ?_⟩
  · rw [he out false, he out true]
    exact (hInv (k out) (v (k out)) (S (k out)) (R₀ (k out))).1 false
  · have he' : (fun j (_ : ℝ) ↦ trineSpatialIndexNormalizedLimitPlanes u.map T
        (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u) out j) =
        (fun j (_ : ℝ) ↦ trineSpatialIndexNormalizedLimitPlanes (v (k out)).map (S (k out))
          (trineSpatialIndexNativeNormalizedFrame (v (k out)).map (S (k out)) (R₀ (k out)).frame)
          (trineMaslovStripSupport (v (k out))) false j) := by
      funext j s
      exact he out j
    rw [he']
    exact (hInv (k out) (v (k out)) (S (k out)) (R₀ (k out))).2 false η
      (hη.trans_le (Finset.inf'_le _ (Finset.mem_univ (k out))))

end JainFirst.Pairwise.TrineAmbient
