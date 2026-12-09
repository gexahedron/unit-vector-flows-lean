module

public import JainFirst.Floer.V5.Flow2Pure
import all JainFirst.Floer.V5.FlowMorseBreaking
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.TreedDisks

/-!
# Native pure breaking and gluing collars

FLOW's pure-flow theorems are applied to actual native solutions. Their stable and
unstable membership is obtained from the native equation, and every component of a
broken limit is reconstructed as an actual native pure solution. Gluing collars are
retained with their homeomorphism and full neighbourhood condition, now expressed
using records of native solutions. The Morse--Smale hypothesis concerns the same
transported pure field; mixed disc/flow incidence remains a separate problem.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E}
  (D : HybridFloerGeometry G g) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {F : FlowData (V := V) (E := E)} (X : Option V2.Label)

local notation "A" => V2.decoration X
local notation "Iₗ" => braneModel V E A
local notation "L" => braneSpace V E A

local instance (B : V2.Label) : CompactSpace (pureFlowModel V E B) :=
  inferInstanceAs (CompactSpace (braneSpace V E B))

local instance (B : V2.Label) : T2Space (pureFlowModel V E B) :=
  inferInstanceAs (T2Space (braneSpace V E B))

/-- Convergence of shifted initial points gives convergence of the full native
trajectories in the compact-open topology on maps from real time. Thus every compact
time interval is controlled, not only the value at its chosen central time. -/
theorem tendsto_nativePure_shifted {α : Type*} {l : Filter α}
    (hF : SmoothFlows F) (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse A) (pureModelVector F A))
    {p q p' q' : Critical D.morse A}
    (u : α → PureMap (V := V) (E := E) X X)
    (hu : ∀ j, IsPureSolution D φ F X X (.inl ⟨q, rfl⟩) (.inl ⟨p, rfl⟩) (u j))
    {v : PureMap (V := V) (E := E) X X}
    (hv : IsPureSolution D φ F X X (.inl ⟨q', rfl⟩) (.inl ⟨p', rfl⟩) v)
    (s : α → ℝ)
    (hs : Tendsto (fun j ↦ (u j).trajectory (s j)) l (𝓝 (v.trajectory 0))) :
    Tendsto (fun j ↦ (u j).trajectory.comp
      ⟨fun t : ℝ ↦ s j + t, continuous_const.add continuous_id⟩) l (𝓝 v.trajectory) := by
  let orbit : L → C(ℝ, L) := fun a ↦
    ⟨fun t ↦ pureSupportFlow hA t a,
      (pureSupportFlow hA).continuous continuous_id continuous_const⟩
  have hc : Continuous orbit := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (pureSupportFlow hA).continuous continuous_snd continuous_fst
  have heq (j : α) : (u j).trajectory.comp
      ⟨fun t : ℝ ↦ s j + t, continuous_const.add continuous_id⟩ =
        orbit ((u j).trajectory (s j)) := by
    apply ContinuousMap.ext
    intro t
    change (u j).trajectory (s j + t) = pureSupportFlow hA t ((u j).trajectory (s j))
    rw [(hu j).eq_pureSupportFlow D φ rfl hF hC hA (s j + t),
      (hu j).eq_pureSupportFlow D φ rfl hF hC hA (s j), add_comm (s j) t, Flow.map_add]
  have hv' : orbit (v.trajectory 0) = v.trajectory :=
    ContinuousMap.ext fun t ↦ (hv.eq_pureSupportFlow D φ rfl hF hC hA t).symm
  have h := (hc.tendsto (v.trajectory 0)).comp hs
  rw [hv'] at h
  exact h.congr' (Eventually.of_forall fun j ↦ (heq j).symm)

/-- Two middle-level records of the same actual native pure solution. All paths,
endpoints and the original ODE are included through `IsPureSolution`. -/
def nativePureRecords (F : FlowData (V := V) (E := E))
    (p r : Critical D.morse A) (a b : L) : Set (L × L) :=
  {w | ∃ u : PureMap (V := V) (E := E) X X,
    IsPureSolution D φ F X X (.inl ⟨r, rfl⟩) (.inl ⟨p, rfl⟩) u ∧
    u.trajectory 0 = w.1 ∧ D.morse.function A w.1 = D.morse.function A a ∧
    D.morse.function A w.2 = D.morse.function A b ∧ ∃ t, u.trajectory t = w.2}

/-- The native middle-level records are exactly FLOW's connecting-orbit records.
No membership or native-solution existence premise is added on either side. -/
theorem nativePureRecords_eq (hF : SmoothFlows F) (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse A) (pureModelVector F A))
    {p r : Critical D.morse A} (hpr : p.val ≠ r.val) (a b : L) :
    nativePureRecords D φ X F p r a b =
      {w | w.1 ∈ (pureSupportFlow hA).unstableSet p.val ∩
        (pureSupportFlow hA).stableSet r.val ∧
        D.morse.function A w.1 = D.morse.function A a ∧
        D.morse.function A w.2 = D.morse.function A b ∧
        ∃ t, pureSupportFlow hA t w.1 = w.2} := by
  ext w
  constructor
  · rintro ⟨u, hu, hz, h₁, h₂, t, ht⟩
    refine ⟨hz ▸ hu.mem_pureSupportFlow D φ rfl hF hC hA, h₁, h₂, t, ?_⟩
    rw [← hz, ← hu.eq_pureSupportFlow D φ rfl hF hC hA t]
    exact ht
  · rintro ⟨hw, h₁, h₂, t, ht⟩
    obtain ⟨u, hu, hz⟩ := exists_nativePure_of_connecting D φ rfl hF hC hA hpr hw
    refine ⟨u, hu, hz, h₁, h₂, t, ?_⟩
    rw [hu.eq_pureSupportFlow D φ rfl hF hC hA t, hz]
    exact ht

/-- A sequence of actual native pure solutions has a finite broken limit of actual
native pure solutions. Criticality, strict index drop, divergent time gaps and the
convergence of the original trajectories are all retained. -/
theorem exists_subseq_nativePure_broken (hm : IsMorse Iₗ (D.morse.function A))
    (hF : SmoothFlows F) (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse A) (pureModelVector F A))
    (hMS : hA.IsMorseSmale) {p r : Critical D.morse A}
    (u : ℕ → PureMap (V := V) (E := E) X X)
    (hu : ∀ j, IsPureSolution D φ F X X (.inl ⟨r, rfl⟩) (.inl ⟨p, rfl⟩) (u j)) :
    ∃ (k : ℕ) (x : Fin (k + 1) → Critical D.morse A)
      (v : Fin k → PureMap (V := V) (E := E) X X)
      (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = p ∧ x (Fin.last k) = r ∧
      StrictAnti (fun i ↦ manifoldMorseIndex Iₗ (D.morse.function A) (x i).val) ∧
      (∀ i, IsPureSolution D φ F X X (.inl ⟨x i.succ, rfl⟩)
        (.inl ⟨x i.castSucc, rfl⟩) (v i)) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      (∀ i, Tendsto (fun j ↦ (u (n j)).trajectory (s i j)) atTop
        (𝓝 ((v i).trajectory 0))) ∧
      (∀ i, Tendsto (fun j ↦ (u (n j)).trajectory.comp
        ⟨fun t : ℝ ↦ s i j + t, continuous_const.add continuous_id⟩) atTop
          (𝓝 (v i).trajectory)) ∧
      k + manifoldMorseIndex Iₗ (D.morse.function A) r.val ≤
        manifoldMorseIndex Iₗ (D.morse.function A) p.val := by
  obtain ⟨k, x, z, s, n, hn, hx₀, hx₁, hcrit, hanti, hz, hsep, hconv, hbound⟩ :=
    exists_subseq_pureFlow_broken hm hA hMS (fun j ↦ (u j).trajectory 0)
      (fun j ↦ (hu j).mem_pureSupportFlow D φ rfl hF hC hA)
  let c : Fin (k + 1) → Critical D.morse A := fun i ↦
    ⟨x i, mem_criticalPoints.2 (hcrit i)⟩
  have hne (i : Fin k) : (c i.castSucc).val ≠ (c i.succ).val := by
    intro he
    have hlt := hanti (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    dsimp only at hlt
    change x i.castSucc = x i.succ at he
    rw [he] at hlt
    exact (lt_irrefl _ hlt)
  have hv (i : Fin k) := exists_nativePure_of_connecting D φ rfl hF hC hA (hne i) (hz i)
  choose v hv hinit using hv
  have hpoint (i : Fin k) : Tendsto (fun j ↦ (u (n j)).trajectory (s i j)) atTop
      (𝓝 ((v i).trajectory 0)) := by
    rw [hinit i]
    apply (hconv i).congr'
    exact Eventually.of_forall fun j ↦
      ((hu (n j)).eq_pureSupportFlow D φ rfl hF hC hA (s i j)).symm
  refine ⟨k, c, v, s, n, hn, Subtype.ext hx₀, Subtype.ext hx₁, hanti,
    hv, hsep, hpoint, ?_, hbound⟩
  exact fun i ↦ tendsto_nativePure_shifted D φ X hF hC hA (u ∘ n)
    (fun j ↦ hu (n j)) (hv i) (s i) (hpoint i)

/-- The once-broken pure collar is a genuine half-interval neighbourhood in the
native solution-record space. The original homeomorphism, uniqueness of its parameter
and local surjectivity are preserved, and its positive points are actual native solutions. -/
theorem exists_nativePure_gluing_collar (hm : IsMorse Iₗ (D.morse.function A))
    (hF : SmoothFlows F) (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse A) (pureModelVector F A))
    (hMS : hA.IsMorseSmale) {p q r : Critical D.morse A}
    (hpq : manifoldMorseIndex Iₗ (D.morse.function A) p.val =
      manifoldMorseIndex Iₗ (D.morse.function A) q.val + 1)
    (hqr : manifoldMorseIndex Iₗ (D.morse.function A) q.val =
      manifoldMorseIndex Iₗ (D.morse.function A) r.val + 1)
    {u v : PureMap (V := V) (E := E) X X}
    (hu : IsPureSolution D φ F X X (.inl ⟨q, rfl⟩) (.inl ⟨p, rfl⟩) u)
    (hv : IsPureSolution D φ F X X (.inl ⟨r, rfl⟩) (.inl ⟨q, rfl⟩) v) :
    ∃ (N : Set (L × L)) (δ : ℝ) (hδ : 0 < δ) (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : L × L) = (u.trajectory 0, v.trajectory 0) ∧
      N ⊆ insert (u.trajectory 0, v.trajectory 0)
        (nativePureRecords D φ X F p r (u.trajectory 0) (v.trajectory 0)) ∧
      N ∈ 𝓝[insert (u.trajectory 0, v.trajectory 0)
        (nativePureRecords D φ X F p r (u.trajectory 0) (v.trajectory 0))]
        (u.trajectory 0, v.trajectory 0) := by
  have hpr : p.val ≠ r.val := by
    intro he
    rw [he] at hpq
    omega
  obtain ⟨N, δ, hδ, e, he, hsub, hN⟩ := exists_pureFlow_gluing_collar hm hA hMS hpq hqr
    (hu.mem_pureSupportFlow D φ rfl hF hC hA) (hv.mem_pureSupportFlow D φ rfl hF hC hA)
  refine ⟨N, δ, hδ, e, he, ?_, ?_⟩
  · rw [nativePureRecords_eq D φ X hF hC hA hpr]
    exact hsub
  · rw [nativePureRecords_eq D φ X hF hC hA hpr]
    exact hN

end JainFirst.Floer.V5
