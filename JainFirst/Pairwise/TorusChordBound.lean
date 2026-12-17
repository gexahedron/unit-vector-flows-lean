module

public import JainFirst.Pairwise.SimultaneousHamiltonianImage
public import JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate
public import JainFirst.Pairwise.GraphEndpoint
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.V4.Cards.Generators2Tangents
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.NativeInterface.V2.Ends
import all JainFirst.Pairwise.TrineReindexedData
import all JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Pairwise.TrineAmbientHamiltonian
import all JainFirst.Pairwise.TrineEndpointHessian
import all JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Unconditional.PSS.NarySplitChords
import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow

/-!
# The number of chords near a transverse height

A parameter-preserving endpoint difference is locally injective at
each original coincidence. Compactness of the two sources excludes
new points away from the union of these neighbourhoods. The resulting
injection is on the full Hamiltonian chord carriers.
-/

@[expose] public noncomputable section

open Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000

private theorem nearbyFibres {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    [CompactSpace X] (Z : Set (Y × X)) (hz : IsClosed Z) (a : Y)
    (h : ∀ x : {x : X | (a, x) ∈ Z}, ∃ W ∈ 𝓝 (a, x.val),
      InjOn Prod.fst (W ∩ Z)) :
    ∀ᶠ b in 𝓝 a, Nonempty ({x : X | (b, x) ∈ Z} ↪ {x : X | (a, x) ∈ Z}) := by
  choose W hw hi using h
  let U := ⋃ x, interior (W x)
  have hc : IsClosed (Prod.fst '' (Z \ U)) :=
    isClosedMap_fst_of_compactSpace _ (hz.sdiff (isOpen_iUnion fun _ ↦ isOpen_interior))
  have ha : a ∉ Prod.fst '' (Z \ U) := by
    rintro ⟨⟨b, x⟩, ⟨hx, hnx⟩, rfl⟩
    exact hnx (mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hw ⟨x, hx⟩)⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds ha] with b hb
  have pick (x : {x : X | (b, x) ∈ Z}) : ∃ y, (b, x.val) ∈ W y := by
    have hu : (b, x.val) ∈ U := by
      by_contra hn
      exact hb ⟨(b, x.val), ⟨x.property, hn⟩, rfl⟩
    obtain ⟨y, hy⟩ := mem_iUnion.mp hu
    exact ⟨y, interior_subset hy⟩
  choose f hf using pick
  refine ⟨⟨f, fun x y he ↦ ?_⟩⟩
  have hx := hf x
  rw [he] at hx
  have hxy : (b, x.val) = (b, y.val) := hi (f y) ⟨hx, x.property⟩ ⟨hf y, y.property⟩ rfl
  exact Subtype.ext (congrArg Prod.snd hxy)

variable {D A B EA HA EB HB : Type} [Fintype D]
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [TopologicalSpace HA] [TopologicalSpace HB]
  {IA : ModelWithCorners ℝ EA HA} {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace A] [ChartedSpace HA A] [CompactSpace A]
  [TopologicalSpace B] [ChartedSpace HB B] [CompactSpace B]

local notation "Axes" => D → Vec3
local notation "Ambient" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "Iₚ" => 𝓘(ℝ, D → Vec3)
local notation "σ" => sphereProductForm D

/-- Coincidences parametrize actual full paths for embedded boundaries. -/
private def chordEndpointEquiv (P : StripData σ)
    (i₀ : A → Ambient) (i₁ : B → Ambient) (h₀ : Injective i₀) (h₁ : Injective i₁) :
    HamiltonianChord P (range i₀) (range i₁) ≃ chordEndpointPairs P i₀ i₁ := by
  have hx (p : chordEndpointPairs P i₀ i₁) : chordFlow P 0 1 (i₀ p.val.1) = i₁ p.val.2 :=
    p.property
  let f : chordEndpointPairs P i₀ i₁ → chordInitialPoints P (range i₀) (range i₁) :=
    fun p ↦ ⟨i₀ p.val.1, by
      change i₀ p.val.1 ∈ range i₀ ∧ chordFlow P 0 1 (i₀ p.val.1) ∈ range i₁
      exact ⟨mem_range_self _, p.val.2, (hx p).symm⟩⟩
  have hf : Bijective f := by
    constructor
    · intro p q he
      have ha : p.val.1 = q.val.1 := h₀ (congrArg Subtype.val he)
      have hb : i₁ p.val.2 = i₁ q.val.2 :=
        (hx p).symm.trans ((congrArg (fun x ↦ chordFlow P 0 1 (i₀ x)) ha).trans (hx q))
      exact Subtype.ext (Prod.ext ha (h₁ hb))
    · rintro ⟨x, h⟩
      change x ∈ range i₀ ∧ chordFlow P 0 1 x ∈ range i₁ at h
      obtain ⟨⟨a, rfl⟩, b, hb⟩ := h
      exact ⟨⟨(a, b), hb.symm⟩, rfl⟩
  exact (chordInitialEquiv P (sphereProductForm_isSymplectic D).isNondegenerate).trans
    (Equiv.ofBijective f hf).symm

/-- A single neighbourhood bounds every nearby fibre, without assuming
transversality or even finiteness of the perturbed fibres. -/
theorem sphereHeight_nearby_chord_embedding
    (reference : StripData σ) (i₀ : A → Ambient) (i₁ : B → Ambient)
    (h₀ : ContMDiff IA Iₛ ∞ i₀) (h₁ : ContMDiff IB Iₛ ∞ i₁)
    (hi₀ : Injective i₀) (hi₁ : Injective i₁)
    (a : Axes) (hnd : NondegenerateChordEndpoints (I₀ := IA) (I₁ := IB)
      (sphereHeightStripData reference a) i₀ i₁) :
    ∀ᶠ b in 𝓝 a, Nonempty (HamiltonianChord (sphereHeightStripData reference b)
      (range i₀) (range i₁) ↪ HamiltonianChord (sphereHeightStripData reference a)
      (range i₀) (range i₁)) := by
  let P := sphereHeightStripData reference
  let F : (Axes) × (A × B) → Ambient :=
    fun z ↦ chordFlow (P z.1) 0 1 (i₀ z.2.1)
  let G : (Axes) × (A × B) → Ambient := fun z ↦ i₁ z.2.2
  let Z := {z | F z = G z}
  have hF : ContMDiff ((Iₚ).prod (IA.prod IB)) Iₛ ∞ F :=
    (contMDiff_chordFlow_sphereHeightStripData reference).comp
      (contMDiff_fst.prodMk (h₀.comp (contMDiff_fst.comp contMDiff_snd)))
  have hG : ContMDiff ((Iₚ).prod (IA.prod IB)) Iₛ ∞ G :=
    h₁.comp (contMDiff_snd.comp contMDiff_snd)
  have hz : IsClosed Z := isClosed_eq hF.continuous hG.continuous
  have loc (x : {x : A × B | (a, x) ∈ Z}) :
      ∃ W ∈ 𝓝 (a, x.val), InjOn Prod.fst (W ∩ Z) := by
    let C := extChartAt Iₛ (i₁ x.val.2)
    let f := fun z ↦ C (F z) - C (G z)
    have hc : ContMDiffAt Iₛ 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) ∞ C (G (a, x.val)) :=
      contMDiffAt_extChartAt
    have hx : F (a, x.val) = G (a, x.val) := x.property
    have hc' : ContMDiffAt Iₛ 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) ∞ C (F (a, x.val)) :=
      hx.symm ▸ hc
    have hf : ContMDiffAt ((Iₚ).prod (IA.prod IB)) 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) ∞
        f (a, x.val) :=
      (hc'.comp _ hF.contMDiffAt).sub (hc.comp _ hG.contMDiffAt)
    obtain ⟨W, hw, hi⟩ := (contMDiffAt_fst.prodMk hf).exists_mem_nhds_injOn (by simp)
      ((hf.mdifferentiableAt (by simp)).injective_mfderiv_fst_prod_iff.2 (hnd x.val x.property))
    have hzero {z} (h : z ∈ Z) : f z = 0 := sub_eq_zero.mpr (congrArg C h)
    refine ⟨W, hw, ?_⟩
    intro z hz' y hy he
    exact hi hz'.1 hy.1 (Prod.ext he ((hzero hz'.2).trans (hzero hy.2).symm))
  filter_upwards [nearbyFibres Z hz a loc] with b hb
  obtain ⟨j⟩ := hb
  let e (z : Axes) := chordEndpointEquiv (P z) i₀ i₁ hi₀ hi₁
  exact ⟨((e b).toEmbedding.trans j).trans (e a).symm.toEmbedding⟩

end JainFirst.Floer.V4

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.SplitProduct TrineAmbient TrineReindex NativeTorusWeights
open JainFirst.Unconditional.PSS GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 140000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "ι" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "Ω" => sphereProductForm (Dart E)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "IU" => nativeStageModel (∅ : Finset E)
local notation "Ch" P:max => HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))

/-- The selected first sphere in each vertex block carries height
`-ε` in coordinate zero. All other dart heights vanish. -/
def splitTorusAxes (ε : ℝ) (d : Dart E) : Vec3 :=
  if ((ι).symm d).2 = 0 then EuclideanSpace.single (0 : Fin 3) (-ε) else 0

omit [DecidableEq E] in
private theorem split_height (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (t : ℝ) (x : Dart E → UnitSphere) :
    sphereProductHeight (splitTorusAxes G φ ε) x =
      ∑ v, (piData D).hamiltonian (t, blockRestrict ι v x) := by
  rw [sphereProductHeight, ← Equiv.sum_comp ι, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change _ = D.hamiltonian (t, toTuple (blockRestrict ι v x))
  rw [hH]
  simp [Fin.sum_univ_three, splitTorusAxes, sphereHeightComponent,
    firstSphereHeightHamiltonian, sphereCoordinate, toTuple, blockRestrict]
  exact mul_comm _ _

private theorem split_nd (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi) (ref : StripData Ω) :
    NondegenerateChordEndpoints (I₀ := Iᵥ) (I₁ := IU)
      (sphereHeightStripData ref (splitTorusAxes G φ ε))
      (vertexBraneParam G φ) (nativeStageParam ∅) := by
  let P := vertexProductStripData G φ (fun _ ↦ D)
  have he : (sphereHeightStripData ref (splitTorusAxes G φ ε)).hamiltonian = P.hamiltonian := by
    apply DFunLike.ext
    rintro ⟨t, x⟩
    exact (split_height G φ D ε hH t x).trans
      (vertexProductStripData_hamiltonian G φ (fun _ ↦ D) t x).symm
  have hflow : chordFlow (sphereHeightStripData ref (splitTorusAxes G φ ε)) 0 1 =
      chordFlow P 0 1 := by
    funext x
    unfold chordFlow chordVectorField
    rw [he]
  have hpair : chordEndpointPairs (sphereHeightStripData ref (splitTorusAxes G φ ε))
      (vertexBraneParam G φ) (nativeStageParam ∅) =
      chordEndpointPairs P (vertexBraneParam G φ) (nativeStageParam ∅) := by
    unfold chordEndpointPairs
    rw [hflow]
  have hdiff : chordEndpointDifference (sphereHeightStripData ref (splitTorusAxes G φ ε))
      (vertexBraneParam G φ) (nativeStageParam ∅) =
      chordEndpointDifference P (vertexBraneParam G φ) (nativeStageParam ∅) := by
    funext p q
    unfold chordEndpointDifference
    rw [hflow]
  unfold NondegenerateChordEndpoints
  rw [hpair, hdiff]
  obtain ⟨h₀, h₁, _, ht⟩ :=
    OrdinaryStageBase.vertexProduct_baseStage_nondegeneratePair G φ D ε hH hε hπ
  apply (nondegenerateChordEndpoints_iff_disjoint P
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate _ _
    (h₀.isImmersion.contMDiff.mdifferentiable (by simp))
    (h₁.isImmersion.contMDiff.mdifferentiable (by simp))
    (h₀.isImmersion.mfderiv_injective (by simp))
    (h₁.isImmersion.mfderiv_injective (by simp))).mpr
  rintro ⟨a, b⟩ hab
  have hd := (ht a b hab).disjoint
  rw [← LinearMap.range_comp, ← LinearMap.range_comp] at hd
  exact hd

private def split_equiv (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi) (ref : StripData Ω) :
    Ch (sphereHeightStripData ref (splitTorusAxes G φ ε)) ≃ (V → Bool × Bool) := by
  let Q := sphereHeightStripData ref (splitTorusAxes G φ ε)
  have hQ (t : ℝ) (x : Dart E → UnitSphere) :
      Q.hamiltonian (t, x) = 0 + ∑ v, (piData D).hamiltonian (t, blockRestrict ι v x) := by
    rw [zero_add]
    exact split_height G φ D ε hH t x
  let e := (blockChordEquiv ι (fun _ ↦ piData D) Q hQ (mem_vertexConstraint_iff G φ)
    (mem_base_torus G φ)).trans (Equiv.piCongrRight fun _ ↦ chordEquiv D)
  let f := (prescribedHeightChordEquiv D ε hH hε hπ).trans nativeLabelChordEquiv
  exact e.trans (Equiv.piCongrRight fun _ ↦ f.symm)

/-- One open neighbourhood works simultaneously for every choice of
compatible structure over the perturbed linear Hamiltonian. This counts
full chords, including all solutions at the nearby height. -/
theorem nearby_torus_chord_bound (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t x, D.hamiltonian (t, x) = firstSphereHeightHamiltonian ε x)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∀ᶠ b in 𝓝 (splitTorusAxes G φ ε), ∀ Q : StripData Ω,
      (∀ t x, Q.hamiltonian (t, x) = sphereProductHeight b x) →
      Finite (Ch Q) ∧ Nat.card (Ch Q) ≤ 4 ^ Fintype.card V := by
  let P := vertexProductStripData G φ (fun _ ↦ D)
  have h := sphereHeight_nearby_chord_embedding P _ _
    (contMDiff_vertexBraneParam G φ) (contMDiff_nativeStageParam (∅ : Finset E))
    (injective_vertexBraneParam G φ) (injective_nativeStageParam (∅ : Finset E)) _
    (split_nd G φ D ε hH hε hπ P)
  rw [range_vertexBraneParam, range_nativeStageParam] at h
  filter_upwards [h] with b hb Q hQ
  obtain ⟨j⟩ := hb
  have he : Q.hamiltonian = (sphereHeightStripData P b).hamiltonian := by
    apply DFunLike.ext
    rintro ⟨t, x⟩
    exact hQ t x
  have hf : chordFlow Q 0 1 = chordFlow (sphereHeightStripData P b) 0 1 :=
    by
      funext x
      unfold chordFlow chordVectorField
      rw [he]
  have hi : chordInitialPoints Q G.vertexConstraint (edgeStage (∅ : Finset E)) =
      chordInitialPoints (sphereHeightStripData P b) G.vertexConstraint (edgeStage ∅) := by
    unfold chordInitialPoints
    rw [hf]
  let hSymp := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  let e : Ch Q ≃ Ch (sphereHeightStripData P b) :=
    ((chordInitialEquiv Q hSymp).trans
      (Equiv.cast (congrArg (fun S : Set (Dart E → UnitSphere) ↦ ↥S) hi))).trans
        (chordInitialEquiv _ hSymp).symm
  let F := (e.toEmbedding.trans j).trans (split_equiv G φ D ε hH hε hπ P).toEmbedding
  refine ⟨Finite.of_injective F F.injective, ?_⟩
  have hc := Nat.card_le_card_of_injective F F.injective
  classical
  simpa only [Nat.card_eq_fintype_card (α := V → Bool × Bool), Fintype.card_fun,
    Fintype.card_prod, Fintype.card_bool, show 2 * 2 = (4 : ℕ) from rfl] using hc

end JainFirst.Pairwise
