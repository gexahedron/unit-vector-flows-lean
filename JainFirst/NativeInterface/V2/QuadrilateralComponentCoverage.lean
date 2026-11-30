module

public import JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
public import JainFirst.NativeInterface.V2.CommonOutputSewingPatch
public import JainFirst.NativeInterface.V2.NormalizedRepresentativePatch
import all JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.CommonOutputSewingEnds
import all JainFirst.NativeInterface.V2.CommonOutputSewingLimits
import all JainFirst.NativeInterface.V2.CommonOutputSewingPatch
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.Floer.OneNodeHamiltonianSewing
import all JainFirst.Floer.SecondInputHamiltonianLimits
import all JainFirst.Floer.SecondInputHamiltonianRegions
import all JainFirst.Floer.V4.Coherence

/-! The actual interior and endpoint charts cover four-marked component limits. -/

open Filter Function Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

/-- The ordered root labels read off the four labelled sides. -/
def quadrilateralRootLabels {O : Type} (s : Fin 2) (Z : Fin 4 → O) : Fin 3 → O :=
  Fin.cases ![Z 0, Z 2, Z 3] (fun _ ↦ ![Z 0, Z 1, Z 3]) s

/-- The ordered child labels read off the same labelled sides. -/
def quadrilateralChildLabels {O : Type} (s : Fin 2) (Z : Fin 4 → O) : Fin 3 → O :=
  Fin.cases ![Z 0, Z 1, Z 2] (fun _ ↦ ![Z 1, Z 2, Z 3]) s

/-- The triangle label tuple at a specified vertex of the quadrilateral limit. -/
def quadrilateralComponentLabels {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) : Fin 3 → O :=
  ![quadrilateralRootLabels s Z, quadrilateralChildLabels s Z] v

/-- The clusters of the two actual boundary families. -/
def quadrilateralEndpointCluster (s v : Fin 2) : Fin 4 → Fin 3 :=
  Fin.cases (oneNodeCluster v) (fun _ ↦ secondInputCluster v) s

private theorem firstParentLabels_of_quadrilateral {O : Type} (Z : Fin 4 → O) :
    oneNodeParentLabels (quadrilateralRootLabels 0 Z) (quadrilateralChildLabels 0 Z) = Z := by
  funext i
  fin_cases i <;> rfl

private theorem secondParentLabels_of_quadrilateral {O : Type} (Z : Fin 4 → O) :
    oneNodeSecondParentLabels (quadrilateralRootLabels 1 Z) (quadrilateralChildLabels 1 Z) = Z := by
  funext i
  fin_cases i <;> rfl

private def quadrilateralBasePatch {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) :
    SewingPatch O 1 0 3 2 :=
  Fin.cases (oneNodeSewingPatch (quadrilateralRootLabels 0 Z) (quadrilateralChildLabels 0 Z) v)
    (fun _ ↦ secondInputSewingPatch (quadrilateralRootLabels 1 Z) (quadrilateralChildLabels 1 Z) v) s

/-- An endpoint patch written in the actual limiting triangle representative. -/
def quadrilateralBoundarySewingPatch {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) (d : Domain 2) :
    SewingPatch O 1 0 3 2 where
  parentLabels := Z
  componentLabels := quadrilateralComponentLabels s Z v
  parentDomain := (quadrilateralBasePatch s Z v).parentDomain
  componentDomain _ := d
  region := {w | w.2 ∈ d.surface ∧ (w.1, (triangleNormalizer d).toFun w.2) ∈ (quadrilateralBasePatch s Z v).region}
  thin := {w | w.2 ∈ d.surface ∧ (w.1, (triangleNormalizer d).toFun w.2) ∈ (quadrilateralBasePatch s Z v).thin}
  embed p := (quadrilateralBasePatch s Z v).embed p ∘ (triangleNormalizer d).toFun

theorem quadrilateralBoundarySewingPatch_parent {O : Type} (s : Fin 2) (Z : Fin 4 → O)
    (v : Fin 2) (d : Domain 2) (p : SewingParameters 1 0) :
    (quadrilateralBoundarySewingPatch s Z v d).parentDomain p = (quadrilateralEndpointChart s p).val := by
  fin_cases s <;> rfl

private def quadNormalizedGauge (s v : Fin 2) (p : SewingParameters 1 0) (hp : SewingPositive p) :
    DiscAutomorphism :=
  Fin.cases (oneNodeSewingGauge v p) (fun _ ↦ secondInputComponentGauge (secondInputSewingRadius p)
    (secondInputSewingRadius_pos p hp) (secondInputSewingRadius_lt p) v) s

/-- The gauge of the actual endpoint patch in the given marked representative. -/
def quadrilateralBoundarySewingGauge (s v : Fin 2) (d : Domain 2) (p : SewingParameters 1 0)
    (hp : SewingPositive p) : DiscAutomorphism :=
  (triangleNormalizer d).trans (quadNormalizedGauge s v p hp)

theorem quadrilateralBoundarySewingPatch_eq_gauge {O : Type} (s : Fin 2) (Z : Fin 4 → O)
    (v : Fin 2) (d : Domain 2) (p : SewingParameters 1 0) (hp : SewingPositive p) :
    EqOn ((quadrilateralBoundarySewingPatch s Z v d).embed p)
      (quadrilateralBoundarySewingGauge s v d p hp).toFun
      {z | (p, z) ∈ (quadrilateralBoundarySewingPatch s Z v d).region} := by
  have hf := d.mapsTo_surface_of_punctures (triangleNormalizer d) (triangleNormalizer_puncture d)
  intro z hz
  fin_cases s
  · exact oneNodeSewingPatch_eq_gauge _ _ v hp hz.2
  · exact secondInputSewingPatch_eq_componentGauge (quadrilateralRootLabels 1 Z)
      (quadrilateralChildLabels 1 Z) v p hp (hf hz.1)

private theorem quadPositiveTail {seq : ℕ → SewingParameters 1 0} (hp : ∀ᶠ k in atTop, SewingPositive (seq k)) :
    ∃ σ : ℕ → SewingParameters 1 0, (∀ k, SewingPositive (σ k)) ∧ seq =ᶠ[atTop] σ := by
  classical
  let σ (k : ℕ) := if SewingPositive (seq k) then seq k else oneNodeParameter 1
  refine ⟨σ, ?_, hp.mono fun k hk ↦ by simp [σ, hk]⟩
  intro k
  unfold σ
  split
  · assumption
  · exact fun _ ↦ one_pos

private theorem quadBaseRegion_eventually_compact {O : Type} (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2)
    (seq : ℕ → SewingParameters 1 0) (hp : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    {F : Set ℂ} (hF : IsCompact F) (hFS : F ⊆ normalizedTriangle.surface) :
    ∀ᶠ k in atTop, ∀ z ∈ F, (seq k, z) ∈ (quadrilateralBasePatch s Z v).region := by
  fin_cases s
  · exact oneNodeSewingPatch_eventually_compact _ _ v seq hp hlim hF hFS
  · let r (k : ℕ) := secondInputSewingRadius (seq k)
    have hr (k : ℕ) : 0 < r k := secondInputSewingRadius_pos _ (hp k)
    have hz : Tendsto r atTop (𝓝 0) := secondInputSewingRadius_tendsto_zero seq hlim
    filter_upwards [componentRegion_eventually_compact v r hr hz hF hFS] with k hk z hz'
    exact (secondInputSewingPatch_region_iff _ _ v _ (hp k) z).2 (hk z hz')

private theorem quadChosenComponentLimit {O : Type} (s : Fin 2) (Z : Fin 4 → O)
    (seq : ℕ → SewingParameters 1 0) (hp : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (v : Fin 2) :
    V4.ComponentLimit Z (quadrilateralComponentLabels s Z v)
      (fun k ↦ (quadrilateralEndpointChart s (seq k)).val) normalizedTriangle
      (fun k ↦ quadNormalizedGauge s v (seq k) (hp k)) (quadrilateralEndpointCluster s v) := by
  fin_cases s
  · let X := quadrilateralRootLabels 0 Z
    let Y := quadrilateralChildLabels 0 Z
    change V4.ComponentLimit Z (![X, Y] v) (fun k ↦ oneNodeParentDomain (seq k)) normalizedTriangle
      (fun k ↦ oneNodeSewingGauge v (seq k)) (oneNodeCluster v)
    have h := oneNodeSewingGauge_componentLimit X Y rfl rfl seq hp hlim v
    rw [show oneNodeParentLabels X Y = Z from firstParentLabels_of_quadrilateral Z] at h
    exact h
  · let X := quadrilateralRootLabels 1 Z
    let Y := quadrilateralChildLabels 1 Z
    let r (k : ℕ) := secondInputSewingRadius (seq k)
    have hr (k : ℕ) : 0 < r k := secondInputSewingRadius_pos _ (hp k)
    have hr' (k : ℕ) : r k < 1 / 2 := secondInputSewingRadius_lt _
    have h := secondInputGauge_componentLimit X Y rfl rfl r hr hr'
      (secondInputSewingRadius_tendsto_zero seq hlim) v
    have hg (k : ℕ) : secondInputEndGauge (r k) (hr k) (hr' k) v =
        secondInputComponentGauge (r k) (hr k) (hr' k) v := by
      fin_cases v <;> rfl
    change V4.ComponentLimit Z (![X, Y] v) (fun k ↦ (secondInputSewingChart (seq k)).val) normalizedTriangle
      (fun k ↦ secondInputComponentGauge (r k) (hr k) (hr' k) v) (secondInputCluster v)
    have hd : (fun k ↦ (secondInputSewingChart (seq k)).val) =
        (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) := by
      funext k
      exact secondInputSewingChart_apply_of_positive (seq k) (hp k)
    rw [show oneNodeSecondParentLabels X Y = Z from secondParentLabels_of_quadrilateral Z, ← hd] at h
    simpa only [hg] using h

private theorem quadEndpointComponent_identified {O : Type} (s : Fin 2) (X : Fin 4 → O) (Y : Fin 3 → O)
    (seq : ℕ → SewingParameters 1 0) (hp : ∀ k, SewingPositive (seq k))
    (hlim : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (d : Domain 2)
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (h : V4.ComponentLimit X Y (fun k ↦ (quadrilateralEndpointChart s (seq k)).val) d φ π) :
    ∃ v : Fin 2, π = quadrilateralEndpointCluster s v ∧ Y = quadrilateralComponentLabels s X v := by
  fin_cases s
  · let A := quadrilateralRootLabels 0 X
    let B := quadrilateralChildLabels 0 X
    have heq : oneNodeParentLabels A B = X := firstParentLabels_of_quadrilateral X
    rw [← heq] at h
    exact oneNodeTriangleComponentLimit_recovers A B Y rfl rfl seq hp hlim d φ π h
  · let A := quadrilateralRootLabels 1 X
    let B := quadrilateralChildLabels 1 X
    let r (k : ℕ) := secondInputSewingRadius (seq k)
    have hr (k : ℕ) : 0 < r k := secondInputSewingRadius_pos _ (hp k)
    have hr' (k : ℕ) : r k < 1 / 2 := secondInputSewingRadius_lt _
    have heq : oneNodeSecondParentLabels A B = X := secondParentLabels_of_quadrilateral X
    rw [← heq] at h
    have h' : V4.ComponentLimit (oneNodeSecondParentLabels A B) Y
        (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) d φ π := by
      change V4.ComponentLimit _ _ (fun k ↦ (secondInputSewingChart (seq k)).val) _ _ _ at h
      have hd : (fun k ↦ (secondInputSewingChart (seq k)).val) =
          (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) := by
        funext k
        exact secondInputSewingChart_apply_of_positive (seq k) (hp k)
      rw [hd] at h
      exact h
    exact secondInputTriangleComponentLimit_recovers A B Y rfl rfl r hr hr'
      (secondInputSewingRadius_tendsto_zero seq hlim) d φ π h'

/-- Actual quadrilateral patches. The interior branch has no node and the
other two branches use their actual component gauges and collars. -/
inductive QuadrilateralPatch {O : Type} : ∀ {q b m}, SewingPatch O q b 3 m → Prop
  | interior (Z : Fin 4 → O) (d : Domain 3) :
      QuadrilateralPatch (normalizedRepresentativeSewingPatch Z Z d ∅)
  | boundary (s : Fin 2) (Z : Fin 4 → O) (v : Fin 2) (d : Domain 2) :
      QuadrilateralPatch (quadrilateralBoundarySewingPatch s Z v d)

/-- The coordinate clause of `PlumbingCoordinateRealization` on the actual
four-marked patch collection. -/
theorem quadrilateralPatch_coordinates {O : Type} {q b m} {C : SewingPatch O q b 3 m}
    (hC : QuadrilateralPatch C) : q + b = 1 ∧
    ∃ e : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain 3),
      e.source = {p | SewingPositive p} ∧
      (∀ p ∈ e.source, SewingPositive p ∧ C.parentDomain p = (e p).val) ∧
      ∀ p z, (p, z) ∈ C.region → (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source := by
  cases hC with
  | interior Z d => exact normalizedRepresentativeSewingPatch_coordinates Z Z d ∅
  | boundary s Z v d =>
      refine ⟨rfl, quadrilateralEndpointChart s, quadrilateralEndpointChart_source s, ?_, ?_⟩
      · intro p hp
        rw [quadrilateralEndpointChart_source] at hp
        exact ⟨hp, quadrilateralBoundarySewingPatch_parent s Z v d p⟩
      · intro p _ _ hp
        rw [quadrilateralEndpointChart_source]
        exact parameter_mem_closure hp

/-- The full component-coverage clause on normalized quadrilateral parents,
for every actual stable component and every realizing rescaling. -/
theorem quadrilateralComponent_covered {O : Type} {m : ℕ} (hm : 1 ≤ m)
    (X : Fin 4 → O) (Y : Fin (m + 2) → O) (ds : ℕ → Domain 3) (d : Domain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (h : V4.ComponentLimit X Y ds d φ π) (hn : ∀ k, ds k ∈ NormalizedDomain 3) :
    ∃ (q b : ℕ) (C : SewingPatch O q b 3 (m + 1))
      (params : ℕ → SewingParameters q b) (ψ : ℕ → DiscAutomorphism),
      QuadrilateralPatch C ∧ C.parentLabels = X ∧ C.componentLabels = Y ∧
      (∀ᶠ k in atTop, SewingPositive (params k) ∧ C.parentDomain (params k) = ds k) ∧
      Tendsto (fun k ↦ C.componentDomain (params k)) atTop (𝓝 d) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
        (∀ᶠ k in atTop, ∀ z ∈ K, (params k, z) ∈ C.region ∧ C.embed (params k) z = (ψ k).toFun z) ∧
        ∀ r : ℕ, TendstoUniformlyOn
          (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (ψ k).toFun) d.surface)
          (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K := by
  have hb : m + 2 ≤ 4 := by simpa using Fintype.card_le_of_surjective π h.1
  have hm' : m = 1 ∨ m = 2 := by omega
  rcases hm' with rfl | rfl
  · obtain ⟨s, seq, hrec, hlim, _⟩ := quadrilateralEndpointChart_recovers X Y
      (fun k ↦ ⟨ds k, hn k⟩) d φ π h
    obtain ⟨σ, hp, heq⟩ := quadPositiveTail (hrec.mono fun _ hk ↦ hk.1)
    have hσ := hlim.congr' heq
    have hrecovery : (fun k ↦ (quadrilateralEndpointChart s (σ k)).val) =ᶠ[atTop] ds := by
      filter_upwards [hrec, heq] with k hk he
      rw [← he]
      exact congrArg Subtype.val hk.2
    have hmodel := componentLimit_changeParentsEventually hrecovery.symm h
    obtain ⟨v, rfl, rfl⟩ := quadEndpointComponent_identified s X Y σ hp hσ d φ π hmodel
    let f := triangleNormalizer d
    let ψ (k : ℕ) := quadrilateralBoundarySewingGauge s v d (σ k) (hp k)
    have hcanon := quadChosenComponentLimit s X σ hp hσ v
    have hψ : V4.ComponentLimit X (quadrilateralComponentLabels s X v)
        (fun k ↦ (quadrilateralEndpointChart s (σ k)).val) d ψ (quadrilateralEndpointCluster s v) :=
      componentLimit_changeRepresentative f (triangleNormalizer_puncture d)
        (fun i _ hz ↦ triangleNormalizer_image_side d i ▸ mem_image_of_mem _ hz) hcanon
    refine ⟨1, 0, quadrilateralBoundarySewingPatch s X v d, σ, ψ, .boundary s X v d, rfl, rfl, ?_,
      tendsto_const_nhds, ?_⟩
    · filter_upwards [hrecovery] with k hk
      exact ⟨hp k, (quadrilateralBoundarySewingPatch_parent s X v d (σ k)).trans hk⟩
    · intro K hK hKS
      have hf := d.mapsTo_surface_of_punctures f (triangleNormalizer_puncture d)
      have hF : IsCompact (f.toFun '' K) :=
        hK.image_of_continuousOn (f.continuous.mono (fun _ hz ↦ (hKS hz).1))
      refine ⟨?_, fun r ↦ V4.relativeComponentRescalings_tendsto_id (by decide : 1 ≤ 1)
        X (quadrilateralComponentLabels s X v) (fun k ↦ (quadrilateralEndpointChart s (σ k)).val) d
        φ ψ (quadrilateralEndpointCluster s v) hmodel hψ K hK hKS r⟩
      filter_upwards [quadBaseRegion_eventually_compact s X v σ hp hσ hF (hf.mono_left hKS).image_subset]
        with k hk z hz
      have hregion : (σ k, z) ∈ (quadrilateralBoundarySewingPatch s X v d).region :=
        ⟨hKS hz, hk _ (mem_image_of_mem _ hz)⟩
      exact ⟨hregion, quadrilateralBoundarySewingPatch_eq_gauge s X v d _ (hp k) hregion⟩
  · have heq := componentLimit_same_arity_labels_eq (n := 2) (by decide) X Y ds d φ π h
    subst Y
    obtain ⟨params, ψ, hX, hY, hparent, hlimit, hrelative⟩ :=
      normalizedRepresentativeSewingPatch_recovers (k := 1) X X ds d φ π ∅ h hn
    exact ⟨0, 1, normalizedRepresentativeSewingPatch X X d ∅, params, ψ,
      .interior X d, hX, hY, hparent, hlimit, hrelative⟩

end JainFirst.NativeInterface.V2
