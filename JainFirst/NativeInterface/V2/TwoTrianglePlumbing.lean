module

public import JainFirst.NativeInterface.V2.OneNodeSecondInput
public import JainFirst.NativeInterface.V2.TriangleRepresentativeTransport
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.TriangleRepresentativeTransport
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.Coherence
import JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
The two choices of input and arbitrary ordered component representatives
exhaust one-edge stable trees with two triangular vertices. Each gauge is the
actual ordered triangle normalizer followed by the relevant endpoint gauge.
-/

open Filter Function Metric Set Topology
open scoped BigOperators ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

private theorem mapsTo_side_of_image_eq {u : ℂ → ℂ} {S T : Set ℂ} (h : u '' S = T) : MapsTo u S T := by
  rw [← h]
  exact fun z hz ↦ mem_image_of_mem _ hz

/-- Simultaneous fixed changes of component representative transport the actual
full tree limit, including both compact-uniform node collapses. -/
theorem twoTriangleDomainTree_limit_changeRepresentatives {O : Type}
    {P : Fin 4 → O} {slot : Fin 2} {X Y : Fin 3 → O} {ds : ℕ → Domain 3}
    {D E : Fin 2 → Domain 2} {φ : Fin 2 → ℕ → DiscAutomorphism}
    (f : Fin 2 → DiscAutomorphism)
    (hmark : ∀ v i, (f v).toFun ((D v).puncture i) = (E v).puncture i)
    (hside : ∀ v i, MapsTo (f v).toFun ((D v).side i) ((E v).side i))
    (h : TreeConformalLimit P ds (twoTriangleDomainTree slot X Y E) φ) :
    TreeConformalLimit P ds (twoTriangleDomainTree slot X Y D) (fun v k ↦ (f v).trans (φ v k)) := by
  have hedge : X slot.castSucc = Y 0 ∧ X slot.succ = Y 2 := h.1.2.2.2 (0 : Fin 1)
  refine ⟨twoTriangleDomainTree_valid _ _ _ D hedge.1 hedge.2, by simp [twoTriangleDomainTree], ?_, ?_⟩
  · intro v
    obtain ⟨π, hπ⟩ := twoTriangleDomainTree_limit_component h v
    exact ⟨2, 1, rfl, rfl, π, componentLimit_changeRepresentative (f v) (hmark v) (hside v) hπ⟩
  · intro e
    have he : e = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) e 0
    subst e
    have hN := h.2.2.2 (0 : Fin 1)
    have hCollapse (u v : Fin 2) (i : Fin 3)
        (hc : ∀ K : Set ℂ, IsCompact K → K ⊆ (E v).surface →
          TendstoUniformlyOn (fun k z ↦ (φ u k).invFun ((φ v k).toFun z))
            (fun _ ↦ (E u).puncture i) atTop K) :
        ∀ K : Set ℂ, IsCompact K → K ⊆ (D v).surface →
          TendstoUniformlyOn (fun k z ↦ ((f u).trans (φ u k)).invFun (((f v).trans (φ v k)).toFun z))
            (fun _ ↦ (D u).puncture i) atTop K := by
      intro K hK hKS
      have hmap := PolygonDomain.mapsTo_surface_of_punctures (f v) (hmark v)
      have hclosed : (D v).surface ⊆ closedDisc := fun _ hz ↦ hz.1
      have hmaps (k : ℕ) : MapsTo (fun z ↦ (φ u k).invFun ((φ v k).toFun z)) closedDisc closedDisc :=
        (φ u k).mapsTo_closed_inv.comp (φ v k).mapsTo_closed
      have hmarkC : (E u).puncture i ∈ closedDisc :=
        sphere_subset_closedBall ((E u).puncture_mem_discBoundary i)
      have hnew := tendstoUniformlyOn_changeRepresentatives (f v) (f u) hmap hclosed _ hmaps hmarkC hc K hK hKS
      have hinv : (f u).invFun ((E u).puncture i) = (D u).puncture i := by
        rw [← hmark u i]
        exact (f u).inverse.1 (sphere_subset_closedBall ((D u).puncture_mem_discBoundary i))
      simpa only [DiscAutomorphism.trans, Function.comp_def, hinv] using hnew
    exact ⟨hCollapse 0 1 slot.succ hN.1, hCollapse 1 0 0 hN.2⟩

/-- The cyclic parent labels inherited from the specified root input. -/
def twoTriangleParentLabels {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) : Fin 4 → O :=
  Fin.cases (oneNodeParentLabels X Y) (fun _ ↦ oneNodeSecondParentLabels X Y) slot

/-- The normalized parent domain in the endpoint chart for this slot. -/
def twoTriangleParentDomain (slot : Fin 2) (p : SewingParameters 1 0) : Domain 3 :=
  Fin.cases (oneNodeParentDomain p) (fun _ ↦ oneNodeSecondParentDomain p) slot

theorem twoTriangleParentDomain_normalized (slot : Fin 2) (p : SewingParameters 1 0) :
    twoTriangleParentDomain slot p ∈ NormalizedDomain 3 := by
  fin_cases slot
  · exact oneNodeParentDomain_normalized p
  · exact oneNodeSecondParentDomain_normalized p

private def twoTriangleNormalizedGauge (slot v : Fin 2) (p : SewingParameters 1 0) : DiscAutomorphism :=
  Fin.cases (oneNodeSewingGauge v p) (fun _ ↦ oneNodeSecondGauge v p) slot

/-- The component gauge starts in the actual supplied triangle representative. -/
def twoTriangleSewingGauge (slot : Fin 2) (D : Fin 2 → Domain 2) (v : Fin 2)
    (p : SewingParameters 1 0) : DiscAutomorphism :=
  (triangleNormalizer (D v)).trans (twoTriangleNormalizedGauge slot v p)

private theorem twoTriangle_normalizedLimit {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (hleft : X slot.castSucc = Y 0) (hright : X slot.succ = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    TreeConformalLimit (twoTriangleParentLabels slot X Y) (fun k ↦ twoTriangleParentDomain slot (seq k))
      (twoTriangleTree slot X Y) (fun v k ↦ twoTriangleNormalizedGauge slot v (seq k)) := by
  fin_cases slot
  · exact oneNodeSewing_treeConformalLimit X Y hleft hright seq hseq hzero
  · exact oneNodeSecond_treeConformalLimit X Y hleft hright seq hseq hzero

/-- The genuine one-edge family converges to its prescribed labelled tree for
both root inputs and arbitrary ordered component representatives. -/
theorem twoTriangleSewing_treeConformalLimit {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (hleft : X slot.castSucc = Y 0) (hright : X slot.succ = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    TreeConformalLimit (twoTriangleParentLabels slot X Y) (fun k ↦ twoTriangleParentDomain slot (seq k))
      (twoTriangleDomainTree slot X Y D) (fun v k ↦ twoTriangleSewingGauge slot D v (seq k)) := by
  exact twoTriangleDomainTree_limit_changeRepresentatives (fun v ↦ triangleNormalizer (D v))
    (fun v ↦ triangleNormalizer_puncture (D v))
    (fun v i ↦ mapsTo_side_of_image_eq (triangleNormalizer_image_side (D v) i))
    (twoTriangle_normalizedLimit slot X Y hleft hright seq hseq hzero)

/-- A general rescaling witness to either one-edge triangular tree recovers
that endpoint's actual positive coordinate on a tail. -/
theorem twoTriangleSewing_recoversTree {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (ds : ℕ → Domain 3) (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (h : ∃ r, TreeConformalLimit (twoTriangleParentLabels slot X Y) ds (twoTriangleDomainTree slot X Y D) r) :
    ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ twoTriangleParentDomain slot (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := by
  obtain ⟨r, hr⟩ := h
  have hn := twoTriangleDomainTree_limit_changeRepresentatives (D := fun _ ↦ normalizedTriangle)
    (fun v ↦ (triangleNormalizer (D v)).symm) (fun v ↦ triangleNormalizer_inv_puncture (D v))
    (fun v i ↦ mapsTo_side_of_image_eq (triangleNormalizer_inv_image_side (D v) i)) hr
  fin_cases slot
  · exact oneNodeSewing_recoversTree X Y ds hds ⟨_, hn⟩
  · exact oneNodeSecond_recoversTree X Y ds hds ⟨_, hn⟩

private def twoTriangleBasePatch {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (v : Fin 2) :
    SewingPatch O 1 0 3 2 :=
  Fin.cases (oneNodeSewingPatch X Y v) (fun _ ↦ oneNodeSecondSewingPatch X Y v) slot

private def representativeTotalMap (d : Domain 2) (w : SewingParameters 1 0 × ℂ) :
    SewingParameters 1 0 × ℂ := (w.1, (triangleNormalizer d).toFun w.2)

/-- The chart itself starts in the supplied representative and inherits the
actual thin collar through its ordered coordinate change. -/
def twoTriangleSewingPatch {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (D : Fin 2 → Domain 2)
    (v : Fin 2) : SewingPatch O 1 0 3 2 where
  parentLabels := twoTriangleParentLabels slot X Y
  componentLabels := ![X, Y] v
  parentDomain := twoTriangleParentDomain slot
  componentDomain _ := D v
  region := {w | w.2 ∈ (D v).surface ∧ representativeTotalMap (D v) w ∈ (twoTriangleBasePatch slot X Y v).region}
  thin := {w | w.2 ∈ (D v).surface ∧ representativeTotalMap (D v) w ∈ (twoTriangleBasePatch slot X Y v).thin}
  embed p z := (twoTriangleBasePatch slot X Y v).embed p ((triangleNormalizer (D v)).toFun z)

theorem twoTriangleSewingPatch_representsVertex {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) :
    RepresentsVertex (twoTriangleSewingPatch slot X Y D v) (twoTriangleDomainTree slot X Y D) v :=
  ⟨rfl, oneNodeParameter 0, oneNodeParameter_nodal, rfl, fun _ ↦ rfl⟩

theorem twoTriangleSewingPatch_eq_gauge {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) {p : SewingParameters 1 0} (hp : SewingPositive p) :
    EqOn ((twoTriangleSewingPatch slot X Y D v).embed p) (twoTriangleSewingGauge slot D v p).toFun
      {z | (p, z) ∈ (twoTriangleSewingPatch slot X Y D v).region} := by
  intro z hz
  fin_cases slot
  · exact oneNodeSewingPatch_eq_gauge X Y v hp hz.2
  · exact oneNodeSecondSewingPatch_eq_gauge X Y v hp hz.2

private theorem twoTriangleBasePatch_isOpen {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (v : Fin 2) :
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ normalizedTriangle.surface} |
      w.val ∈ (twoTriangleBasePatch slot X Y v).region} := by
  fin_cases slot
  · exact oneNodeSewingPatch_isOpen_region X Y v
  · exact secondPatch_isOpen X Y v

private theorem twoTriangleBasePatch_contDiffOn {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (v : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ (twoTriangleBasePatch slot X Y v).embed w.1 w.2)
      (twoTriangleBasePatch slot X Y v).region := by
  fin_cases slot
  · exact oneNodeSewingPatch_contDiffOn X Y v
  · exact secondPatch_contDiffOn X Y v

private theorem representativePatch_contDiffOn {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ (twoTriangleSewingPatch slot X Y D v).embed w.1 w.2)
      (twoTriangleSewingPatch slot X Y D v).region := by
  let C := twoTriangleSewingPatch slot X Y D v
  let f := triangleNormalizer (D v)
  have hMaps : MapsTo (Prod.snd : SewingParameters 1 0 × ℂ → ℂ) C.region closedDisc :=
    fun _ hw ↦ hw.1.1
  have hf : ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ f.toFun w.2) C.region :=
    f.contDiffOn_closedDisc.comp contDiff_snd.contDiffOn hMaps
  have hmap : ContDiffOn ℝ ∞ (representativeTotalMap (D v)) C.region := contDiff_fst.contDiffOn.prodMk hf
  exact (twoTriangleBasePatch_contDiffOn slot X Y v).comp hmap (fun _ hw ↦ hw.2)

private theorem representativePatch_isOpen {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) :
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ (D v).surface} |
      w.val ∈ (twoTriangleSewingPatch slot X Y D v).region} := by
  let S := {w : SewingParameters 1 0 × ℂ // w.2 ∈ (D v).surface}
  let T := {w : SewingParameters 1 0 × ℂ // w.2 ∈ normalizedTriangle.surface}
  let g := triangleNormalizer (D v)
  have hmap := PolygonDomain.mapsTo_surface_of_punctures g (triangleNormalizer_puncture (D v))
  let f : S → T := fun w ↦ ⟨representativeTotalMap (D v) w.val, hmap w.property⟩
  have hfst : Continuous (fun w : S ↦ w.val.1) := continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous (fun w : S ↦ w.val.2) := continuous_snd.comp continuous_subtype_val
  have hgsnd : Continuous (fun w : S ↦ g.toFun w.val.2) :=
    g.continuous.comp_continuous hsnd (fun w ↦ w.property.1)
  have hcont : Continuous f := (hfst.prodMk hgsnd).subtype_mk _
  have heq : {w : S | w.val ∈ (twoTriangleSewingPatch slot X Y D v).region} =
      f ⁻¹' {w : T | w.val ∈ (twoTriangleBasePatch slot X Y v).region} := by
    ext w
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h⟩⟩
  change IsOpen {w : S | w.val ∈ (twoTriangleSewingPatch slot X Y D v).region}
  rw [heq]
  exact (twoTriangleBasePatch_isOpen slot X Y v).preimage hcont

private theorem representativePatch_mapsTo {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) {p : SewingParameters 1 0} (hp : SewingPositive p) :
    MapsTo ((twoTriangleSewingPatch slot X Y D v).embed p) {z | (p, z) ∈ (twoTriangleSewingPatch slot X Y D v).region}
      (twoTriangleParentDomain slot p).surface := by
  intro z hz
  fin_cases slot
  · exact oneNodeSewingPatch_mapsTo X Y v hp hz.2
  · exact secondPatch_mapsTo X Y v hp hz.2

private theorem representativePatch_injOn {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) {p : SewingParameters 1 0} (hp : SewingPositive p) :
    InjOn ((twoTriangleSewingPatch slot X Y D v).embed p) {z | (p, z) ∈ (twoTriangleSewingPatch slot X Y D v).region} := by
  intro z hz z' hz' heq
  rw [twoTriangleSewingPatch_eq_gauge slot X Y D v hp hz, twoTriangleSewingPatch_eq_gauge slot X Y D v hp hz'] at heq
  exact (twoTriangleSewingGauge slot D v p).inverse.1.injOn hz.1.1 hz'.1.1 heq

/-- Both endpoint patches keep the full claimed smoothness and nodal coverage
when the limiting triangles are arbitrary representatives. -/
theorem twoTriangleSewingPatch_geometry {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) :
    let C := twoTriangleSewingPatch slot X Y D v
    (∀ p, SewingPositive p →
      ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
      InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
      {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    C.thin ⊆ C.region ∧
    (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
    IsOpen {w : {w : SewingParameters 1 0 × ℂ // w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region} ∧
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) C.region ∧
    (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
    ∀ p, SewingPositive p → ∃ φ : DiscAutomorphism, EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region} := by
  dsimp only
  refine ⟨?_, ?_, ?_, representativePatch_isOpen slot X Y D v, representativePatch_contDiffOn slot X Y D v,
    ?_, ?_⟩
  · intro p hp
    have hpz : ContDiff ℝ ∞ (fun z : ℂ ↦ (p, z)) := contDiff_const.prodMk contDiff_id
    exact ⟨(representativePatch_contDiffOn slot X Y D v).comp hpz.contDiffOn (fun _ hz ↦ hz),
      representativePatch_injOn slot X Y D v hp, fun _ hz ↦ hz.1, representativePatch_mapsTo slot X Y D v hp⟩
  · intro w hw
    have hthin : (twoTriangleBasePatch slot X Y v).thin ⊆ (twoTriangleBasePatch slot X Y v).region := by
      fin_cases slot
      · exact oneNodeSewingPatch_thin_subset_region X Y v
      · exact (oneNodeSecondSewingPatch_geometry X Y v).2.1
    exact ⟨hw.1, hthin hw.2⟩
  · intro p hp z hz
    have hsurface := PolygonDomain.mapsTo_surface_of_punctures (triangleNormalizer (D v))
      (triangleNormalizer_puncture (D v)) hz
    refine ⟨hz, ?_⟩
    fin_cases slot
    · exact oneNodeSewingPatch_nodal_region X Y v hp _ hsurface
    · exact (oneNodeSecondSewingPatch_geometry X Y v).2.2.1 p hp _ hsurface
  · intro i
    change ContDiff ℝ ∞ (fun _ : SewingParameters 1 0 ↦ (D v).angle i)
    exact contDiff_const
  · exact fun _ hp ↦ ⟨_, twoTriangleSewingPatch_eq_gauge slot X Y D v hp⟩

/-- The open gluing chart at the chosen normalized endpoint. -/
def twoTriangleSewingChart (slot : Fin 2) : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3) :=
  Fin.cases oneNodeSewingChart (fun _ ↦ oneNodeSecondSewingChart) slot

theorem twoTriangleSewingPatch_coordinates {O : Type} (slot : Fin 2) (X Y : Fin 3 → O)
    (D : Fin 2 → Domain 2) (v : Fin 2) :
    (1 : ℕ) + 0 = 3 - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧ (twoTriangleSewingPatch slot X Y D v).parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ (twoTriangleSewingPatch slot X Y D v).region →
          (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  have hs : (twoTriangleSewingChart slot).source = {p | SewingPositive p} := by fin_cases slot <;> rfl
  refine ⟨rfl, twoTriangleSewingChart slot, hs, ?_, ?_⟩
  · intro p hp
    have hpos := hp
    rw [hs] at hpos
    refine ⟨hpos, ?_⟩
    fin_cases slot <;> rfl
  · intro p _ _ hp
    rw [hs]
    exact parameter_mem_closure hp

/-- The actual image of the patch based at a supplied representative. -/
def twoTriangleSewingPatchImage {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (D : Fin 2 → Domain 2)
    (v : Fin 2) (p : SewingParameters 1 0) : Set ℂ :=
  (twoTriangleSewingPatch slot X Y D v).embed p '' {z | (p, z) ∈ (twoTriangleSewingPatch slot X Y D v).region}

private theorem representativePatchImage_eq {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (D : Fin 2 → Domain 2)
    (v : Fin 2) (p : SewingParameters 1 0) :
    twoTriangleSewingPatchImage slot X Y D v p =
      (twoTriangleBasePatch slot X Y v).embed p '' {z | (p, z) ∈ (twoTriangleBasePatch slot X Y v).region} := by
  let f := triangleNormalizer (D v)
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f.toFun w, hw.2, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have htri : w ∈ normalizedTriangle.surface := by
      fin_cases slot
      · exact oneNodeSewingPatch_region_surface X Y v hw
      · exact secondPatch_region_surface X Y v hw
    have hmaps := PolygonDomain.mapsTo_surface_of_punctures f.symm (triangleNormalizer_inv_puncture (D v))
    have hrep : f.invFun w ∈ (D v).surface := hmaps htri
    have heq : f.toFun (f.invFun w) = w := f.inverse.2 htri.1
    refine ⟨f.invFun w, ⟨hrep, ?_⟩, ?_⟩
    · change (p, f.toFun (f.invFun w)) ∈ (twoTriangleBasePatch slot X Y v).region
      rwa [heq]
    · change (twoTriangleBasePatch slot X Y v).embed p (f.toFun (f.invFun w)) = _
      rw [heq]

/-- For either root input, the two actual embeddings cover the complete
positive parent surface with arbitrary component representatives. -/
theorem twoTriangleSewingPatch_covers {O : Type} (slot : Fin 2) (X Y : Fin 3 → O) (D : Fin 2 → Domain 2)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    twoTriangleSewingPatchImage slot X Y D 0 p ∪ twoTriangleSewingPatchImage slot X Y D 1 p =
      (twoTriangleParentDomain slot p).surface := by
  rw [representativePatchImage_eq, representativePatchImage_eq]
  fin_cases slot
  · exact oneNodeSewingPatch_covers X Y hp
  · exact oneNodeSecondSewingPatch_covers X Y hp

/-- Every valid one-edge domain tree with triangular vertices has exactly the
shape used by these endpoint constructions. -/
theorem twoTriangleDomainTree_of_shape {O : Type} (T : DomainTree O) (hT : T.Valid)
    (hE : T.edges = 1) (hArity : ∀ v, T.arity v = 2) :
    ∃ (slot : Fin 2) (X Y : Fin 3 → O) (D : Fin 2 → Domain 2), T = twoTriangleDomainTree slot X Y D := by
  rcases T with ⟨q, arity, domains, labels, parent, slots⟩
  change q = 1 at hE
  subst q
  have hA : arity = fun _ ↦ 2 := funext hArity
  subst arity
  have hP : parent = fun _ ↦ 0 := by
    funext e
    have he : e = (0 : Fin 1) := Subsingleton.elim _ _
    subst e
    have hr : parent (0 : Fin 1) < (0 : Fin 1).succ := hT.2.1 (0 : Fin 1)
    apply Fin.ext
    change (parent (0 : Fin 1)).val = 0
    have hr' : (parent (0 : Fin 1)).val < 1 := hr
    omega
  subst parent
  refine ⟨slots 0, labels 0, labels 1, domains, ?_⟩
  have hl : (![labels 0, labels 1] : Fin 2 → Fin 3 → O) = labels := by
    funext v
    fin_cases v <;> rfl
  have hs : (fun _ : Fin 1 ↦ slots 0) = slots := by
    funext e
    have he : e = (0 : Fin 1) := Subsingleton.elim _ _
    rw [he]
  unfold twoTriangleDomainTree
  rw [hl, hs]

/-- Every vertex of an arbitrary tree of this shape has a patch at its actual
component representative and exact labels. -/
theorem twoTriangleDomainTree_hasSewingPatch {O : Type} (T : DomainTree O) (hT : T.Valid)
    (hE : T.edges = 1) (hArity : ∀ v, T.arity v = 2) (v : Fin (T.edges + 1)) :
    ∃ C : SewingPatch O T.edges 0 3 (T.arity v), RepresentsVertex C T v := by
  obtain ⟨slot, X, Y, D, rfl⟩ := twoTriangleDomainTree_of_shape T hT hE hArity
  exact ⟨twoTriangleSewingPatch slot X Y D v, twoTriangleSewingPatch_representsVertex slot X Y D v⟩

end JainFirst.NativeInterface.V2
