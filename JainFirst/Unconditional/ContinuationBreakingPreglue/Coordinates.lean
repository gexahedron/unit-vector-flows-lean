module

public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.StripGluingSmooth
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Floer.StripParameterInverse
public import JainFirst.Floer.StripEndTopology
public import JainFirst.NativeInterface.V2.Ends
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Chord-flow coordinates at a matched chord and the generic splice tools

Blueprint action `continuation-maps--breaking-preglue` (lane `continuation_breaking_preglue`).

`ChordFlowCoordinates P L₀ L₁ γ V` records, for an endpoint strip datum `P` with boundary sets
`L₀`, `L₁` and a full matched chord path `γ`, the chord-flow coordinates in which a continuation
breaking is spliced: a jointly smooth Hamiltonian flow `flow` of `P` from time `0` with a jointly
smooth inverse family `back`, the full time-dependent chord `γ t = flow t (γ 0)`, and ONE chart at
`γ 0` that flattens both `L₀` and the moved upper boundary `flow 1 ⁻¹' L₁`. One ordinary target
chart covering the whole chord is not assumed.

`NegativeExactCollar` / `PositiveExactCollar` record that a continuation datum `K` together with
its two boundary tracks is EXACTLY the endpoint datum `P` with boundary sets `L₀`, `L₁` on the
negative collar (`s ≤ 0` and the compactified end `chordStart`) or the positive collar (`s ≥ 1`
and `chordFinish`).

The remaining declarations are generic tools for the construction in `Main`:
* `ChordFlowCoordinates.straight` / `straightC`: a compactified map moved back by the flow;
  `tendsto_straight_atBot/atTop`: its uniform convergence to `γ 0` at an end whose face is `γ`;
* `compactifyStrip f a b`: the compactified map equal to `a` at `chordStart`, to `b` at
  `chordFinish` and to the strip map `f` inside; continuous whenever `f` is continuous on the closed
  strip and agrees with `stripMap a` far left and `stripMap b` far right (`continuous_compactifyStrip`);
* `chartPreglue_neck_mem`: on its neck the chart splice of two maps stays in a flattened set;
* `continuationNativeResidual_eq_of_germ` and `continuationNativeResidual_eq_of_exact`: the native
  continuation residual depends only on the germ of the map, and on an exact collar it is the
  ordinary residual of the endpoint datum.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingPreglue

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

section Coordinates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Boundary-compatible chord-flow coordinates at the full matched chord `γ` of the endpoint datum
`P` with boundary sets `L₀`, `L₁`: the actual Hamiltonian flow of `P`, its smooth inverse family,
the full time-dependent chord, and one chart at the chord start flattening both `L₀` and the moved
upper set `flow 1 ⁻¹' L₁`. -/
structure ChordFlowCoordinates (P : StripData form) (L₀ L₁ : Set M) (γ : C(ChordInterval, M))
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The Hamiltonian flow of `P` from time `0` to time `t`. -/
  flow : ℝ → M → M
  /-- The inverse family: from time `t` back to time `0`. -/
  back : ℝ → M → M
  /-- `flow` is a jointly smooth Hamiltonian flow of `P` (initial value and ODE). -/
  hamiltonian_flow : NativeInterface.V2.HamiltonianFlow P flow
  /-- The inverse family is jointly smooth. -/
  back_smooth : ContMDiff ((𝓘(ℝ)).prod I) I ∞ (fun p : ℝ × M ↦ back p.1 p.2)
  flow_back : ∀ t x, flow t (back t x) = x
  back_flow : ∀ t x, back t (flow t x) = x
  /-- The full time-dependent matched chord is the flow of its initial point. -/
  chord_eq : ∀ t : ChordInterval, γ t = flow t.val (γ chordStart)
  /-- The one chart at the chord start. -/
  chart : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞
  center_mem : γ chordStart ∈ chart.source
  center_zero : chart (γ chordStart) = 0
  lowerPlane : Submodule ℝ V
  upperPlane : Submodule ℝ V
  /-- The lower boundary set is a linear plane in the chart. -/
  lower_image : chart.toOpenPartialHomeomorph.IsImage L₀ lowerPlane
  /-- The upper boundary set moved back by the time-one flow is a linear plane in the chart. -/
  upper_image : chart.toOpenPartialHomeomorph.IsImage (flow 1 ⁻¹' L₁) upperPlane

namespace ChordFlowCoordinates

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : StripData form} {L₀ L₁ : Set M} {γ : C(ChordInterval, M)}
  (C : ChordFlowCoordinates P L₀ L₁ γ V)

theorem flow_smooth : ContMDiff ((𝓘(ℝ)).prod I) I ∞ (fun p : ℝ × M ↦ C.flow p.1 p.2) :=
  C.hamiltonian_flow.1

theorem flow_zero (x : M) : C.flow 0 x = x := C.hamiltonian_flow.2.1 x

theorem back_zero (x : M) : C.back 0 x = x := by
  have h := C.back_flow 0 x
  rwa [C.flow_zero] at h

theorem back_chord (t : ChordInterval) : C.back t.val (γ t) = γ chordStart := by
  rw [C.chord_eq t, C.back_flow]

theorem back_mem_upper {y : M} (hy : y ∈ L₁) : C.back 1 y ∈ C.flow 1 ⁻¹' L₁ := by
  change C.flow 1 (C.back 1 y) ∈ L₁
  rw [C.flow_back]
  exact hy

/-- A compactified map moved back to time `0` by the chord flow (compactified form). -/
def straightC (m : C(Square, M)) : C(Square, M) :=
  ⟨fun p ↦ C.back p.2.val (m p),
    C.back_smooth.continuous.comp
      ((continuous_subtype_val.comp continuous_snd).prodMk m.continuous)⟩

/-- A compactified map moved back to time `0` by the chord flow, in strip coordinates. -/
def straight (m : C(Square, M)) (z : Point) : M := C.back z.2 (stripMap m z)

theorem stripMap_straightC (m : C(Square, M)) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (C.straightC m) z = C.straight m z := by
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem (zero_le_one' ℝ) hz)
  change C.back ((chordParameter z.2 : ChordInterval) : ℝ) (stripMap m z) = C.back z.2 (stripMap m z)
  rw [ht]

theorem straight_smooth (m : C(Square, M))
    (hm : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap m) Floer.closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (C.straight m) (univ ×ˢ Width) := by
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) := contDiff_snd.contMDiff
  exact C.back_smooth.comp_contMDiffOn
    (ht.contMDiffOn.prodMk (hm.mono (fun z (hz : z ∈ (univ : Set ℝ) ×ˢ Width) ↦
      show z ∈ Floer.closedStrip from hz.2)))

theorem straight_lower (m : C(Square, M)) (s : ℝ) : C.straight m (s, 0) = stripMap m (s, 0) :=
  C.back_zero _

end ChordFlowCoordinates

end Coordinates

/-! ## Collar points and exact collars -/

/-- A point of the compactified negative collar: `chordStart` or `stripParameter r` with `r ≤ 0`. -/
def NegativeCollarPoint (c : ChordInterval) : Prop :=
  c = chordStart ∨ ∃ r : ℝ, r ≤ 0 ∧ c = stripParameter r

/-- A point of the compactified positive collar: `chordFinish` or `stripParameter r` with `r ≥ 1`. -/
def PositiveCollarPoint (c : ChordInterval) : Prop :=
  c = chordFinish ∨ ∃ r : ℝ, 1 ≤ r ∧ c = stripParameter r

section Collars

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- On the negative collar the continuation datum `K` and its two boundary tracks are exactly the
endpoint datum `P` and its boundary sets `L₀`, `L₁`. -/
structure NegativeExactCollar (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (P : StripData form) (L₀ L₁ : Set M) : Prop where
  coefficients : K.ExactOnStripData P (Iic 0)
  lower_eq : ∀ c, NegativeCollarPoint c → lower c = L₀
  upper_eq : ∀ c, NegativeCollarPoint c → upper c = L₁

/-- On the positive collar the continuation datum `K` and its two boundary tracks are exactly the
endpoint datum `P` and its boundary sets `L₀`, `L₁`. -/
structure PositiveExactCollar (K : ContinuationData form) (lower upper : ChordInterval → Set M)
    (P : StripData form) (L₀ L₁ : Set M) : Prop where
  coefficients : K.ExactOnStripData P (Ici 1)
  lower_eq : ∀ c, PositiveCollarPoint c → lower c = L₀
  upper_eq : ∀ c, PositiveCollarPoint c → upper c = L₁

/-- Restriction of an exact coefficient window to a subset. -/
theorem exactOnStripData_mono {K : ContinuationData form} {P : StripData form}
    {A B : Set ℝ} (h : K.ExactOnStripData P A) (hBA : B ⊆ A) : K.ExactOnStripData P B :=
  ⟨fun s hs ↦ h.hamiltonian s (hBA hs), fun s hs ↦ h.complexStructure s (hBA hs)⟩

/-- Fixed boundary sets and the exact negative coefficient collar give the exact negative collar. -/
theorem negativeExactCollar_of_fixed {K : ContinuationData form} {P : StripData form}
    {L₀ L₁ : Set M} (h : K.ExactOnStripData P (Iic 0)) :
    NegativeExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁ :=
  ⟨h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Fixed boundary sets and the exact positive coefficient collar give the exact positive collar. -/
theorem positiveExactCollar_of_fixed {K : ContinuationData form} {P : StripData form}
    {L₀ L₁ : Set M} (h : K.ExactOnStripData P (Ici 1)) :
    PositiveExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁ :=
  ⟨h, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ## The native continuation residual -/

/-- The native continuation residual at `z` depends only on the germ of the strip map at `z`. -/
theorem continuationNativeResidual_eq_of_germ (K : ContinuationData form)
    (m n : C(Square, M)) {z : Point} (he : stripMap m =ᶠ[𝓝 z] stripMap n) :
    (continuationNativeResidual K m z : E) = (continuationNativeResidual K n z : E) := by
  let d (b : C(Square, M)) : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap b) z
  let J (x : M) : E →L[ℝ] E := K.complexStructure.tangentEndomorphism (z, x)
  let X (x : M) : E := form.hamiltonianVectorField (fun y ↦ K.hamiltonian (z, y)) x
  have hD : d m = d n := by
    unfold d
    rw [he.mfderiv_eq (I := 𝓘(ℝ, Point)) (I' := I)]
    rfl
  change d m (1, 0) + J (stripMap m z) (d m (0, 1) - X (stripMap m z)) =
    d n (1, 0) + J (stripMap n z) (d n (0, 1) - X (stripMap n z))
  rw [hD, he.eq_of_nhds]

/-- On an exact coefficient window the native continuation residual is the ordinary residual of
the endpoint datum. -/
theorem continuationNativeResidual_eq_of_exact {K : ContinuationData form} {P : StripData form}
    {A : Set ℝ} (hK : K.ExactOnStripData P A) (m : C(Square, M)) {z : Point} (hz : z.1 ∈ A) :
    (continuationNativeResidual K m z : E) =
      mfderiv 𝓘(ℝ, Point) I (stripMap m) z (1, 0) +
        P.complexStructure.tangentEndomorphism (z.2, stripMap m z) (stripTimeDerivative P m z) := by
  obtain ⟨s, t⟩ := z
  have hH : (fun y ↦ K.hamiltonian ((s, t), y)) = (fun y ↦ P.hamiltonian (t, y)) :=
    funext fun y ↦ hK.hamiltonian s hz t y
  have hJ : K.complexStructure.tangentEndomorphism ((s, t), stripMap m (s, t)) =
      P.complexStructure.tangentEndomorphism (t, stripMap m (s, t)) :=
    hK.complexStructure s hz t _
  let d : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap m) (s, t)
  let x : M := stripMap m (s, t)
  let XK : E := form.hamiltonianVectorField (fun y ↦ K.hamiltonian ((s, t), y)) x
  let XP : E := form.hamiltonianVectorField (fun y ↦ P.hamiltonian (t, y)) x
  let JK : E →L[ℝ] E := K.complexStructure.tangentEndomorphism ((s, t), x)
  let JP : E →L[ℝ] E := P.complexStructure.tangentEndomorphism (t, x)
  have hX : XK = XP := congrArg (fun g : M → ℝ ↦ (form.hamiltonianVectorField g x : E)) hH
  have hJ' : JK = JP := hJ
  change d (1, 0) + JK (d (0, 1) - XK) = d (1, 0) + JP (d (0, 1) - XP)
  rw [hX, hJ']

end Collars

/-! ## End convergence of compactified maps -/

section Topology

variable {M : Type} [TopologicalSpace M]

/-- A compactified map whose `chordStart` face is the point `x` converges to `x` at `-∞`,
uniformly over the closed width. -/
theorem tendsto_stripMap_atBot_of_face (m : C(Square, M)) {x : M}
    (h : ∀ t, m (chordStart, t) = x) :
    Tendsto (stripMap m) (atBot ×ˢ 𝓟 Width) (𝓝 x) := by
  intro N hN
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.mp hN
  have hopen : IsOpen (m ⁻¹' O) := hO.preimage m.continuous
  have hsub : ({chordStart} : Set ChordInterval) ×ˢ (univ : Set ChordInterval) ⊆ m ⁻¹' O := by
    rintro ⟨c, t⟩ ⟨hc, _⟩
    have hc' : c = chordStart := hc
    subst hc'
    change m (chordStart, t) ∈ O
    rw [h t]
    exact hxO
  obtain ⟨U₁, U₂, hU₁, _, hce, hU₂u, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  have hev : ∀ᶠ s in atBot, stripParameter s ∈ U₁ :=
    stripParameter_tendsto_atBot.eventually (hU₁.mem_nhds (hce (mem_singleton chordStart)))
  have hmem : ∀ᶠ z in atBot ×ˢ 𝓟 Width, stripMap m z ∈ O :=
    eventually_prod_principal_iff.mpr (hev.mono fun s hs t _ ↦
      hProd ⟨hs, hU₂u (mem_univ (chordParameter t))⟩)
  exact mem_of_superset hmem fun z hz ↦ hON hz

/-- A compactified map whose `chordFinish` face is the point `x` converges to `x` at `+∞`,
uniformly over the closed width. -/
theorem tendsto_stripMap_atTop_of_face (m : C(Square, M)) {x : M}
    (h : ∀ t, m (chordFinish, t) = x) :
    Tendsto (stripMap m) (atTop ×ˢ 𝓟 Width) (𝓝 x) := by
  intro N hN
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.mp hN
  have hopen : IsOpen (m ⁻¹' O) := hO.preimage m.continuous
  have hsub : ({chordFinish} : Set ChordInterval) ×ˢ (univ : Set ChordInterval) ⊆ m ⁻¹' O := by
    rintro ⟨c, t⟩ ⟨hc, _⟩
    have hc' : c = chordFinish := hc
    subst hc'
    change m (chordFinish, t) ∈ O
    rw [h t]
    exact hxO
  obtain ⟨U₁, U₂, hU₁, _, hce, hU₂u, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
  have hev : ∀ᶠ s in atTop, stripParameter s ∈ U₁ :=
    stripParameter_tendsto_atTop.eventually (hU₁.mem_nhds (hce (mem_singleton chordFinish)))
  have hmem : ∀ᶠ z in atTop ×ˢ 𝓟 Width, stripMap m z ∈ O :=
    eventually_prod_principal_iff.mpr (hev.mono fun s hs t _ ↦
      hProd ⟨hs, hU₂u (mem_univ (chordParameter t))⟩)
  exact mem_of_superset hmem fun z hz ↦ hON hz

/-! ## Compactification by local agreement -/

/-- The longitudinal compactified parameter is strictly monotone. -/
theorem stripParameter_strictMono : StrictMono stripParameter := by
  have h : StrictMono stripParameterHomeomorph := by
    refine stripParameterHomeomorph.continuous.strictMono_of_inj_boundedOrder ?_
      stripParameterHomeomorph.injective
    rw [stripParameterHomeomorph_bot, stripParameterHomeomorph_top]
    exact zero_le_one
  intro a b hab
  simpa only [stripParameterHomeomorph_coe] using h (EReal.coe_lt_coe_iff.mpr hab)

/-- The finite coordinate of a finite compactified point is the original coordinate. -/
theorem finiteStripParameter_stripParameter (s : ℝ) :
    V4.finiteStripParameter (stripParameter s) = s :=
  stripParameter_strictMono.injective
    (V4.stripParameter_finiteStripParameter _ (V4.stripParameter_val_mem_Ioo s))

/-- Every interior compactified point is a finite one. -/
theorem eq_stripParameter_of_mem_Ioo (c : ChordInterval) (hc : (c : ℝ) ∈ Ioo (0 : ℝ) 1) :
    c = stripParameter (V4.finiteStripParameter c) :=
  (V4.stripParameter_finiteStripParameter c hc).symm

/-- The compactified map equal to `a` at the `chordStart` face, to `b` at the `chordFinish` face
and to the strip map `f` at every finite point. -/
def compactifyStrip (f : Point → M) (a b : C(Square, M)) (p : Square) : M :=
  if (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 then f (V4.finiteStripParameter p.1, (p.2 : ℝ)) else
    if (p.1 : ℝ) ≤ 0 then a p else b p

theorem compactifyStrip_start (f : Point → M) (a b : C(Square, M)) (t : ChordInterval) :
    compactifyStrip f a b (chordStart, t) = a (chordStart, t) := by
  simp [compactifyStrip]

theorem compactifyStrip_finish (f : Point → M) (a b : C(Square, M)) (t : ChordInterval) :
    compactifyStrip f a b (chordFinish, t) = b (chordFinish, t) := by
  simp [compactifyStrip]

theorem compactifyStrip_finite (f : Point → M) (a b : C(Square, M)) (s : ℝ) (t : ChordInterval) :
    compactifyStrip f a b (stripParameter s, t) = f (s, t) := by
  simp only [compactifyStrip, V4.stripParameter_val_mem_Ioo s, ↓reduceIte,
    finiteStripParameter_stripParameter]

theorem compactifyStrip_stripParameter (f : Point → M) (a b : C(Square, M)) {z : Point}
    (hz : z ∈ Floer.closedStrip) :
    compactifyStrip f a b (stripParameter z.1, chordParameter z.2) = f z := by
  rw [compactifyStrip_finite]
  have ht : ((chordParameter z.2 : ChordInterval) : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem (zero_le_one' ℝ) hz)
  rw [ht]

/-- The compactification is continuous as soon as the strip map is continuous on the closed strip
and agrees with `stripMap a` far to the left and with `stripMap b` far to the right. -/
theorem continuous_compactifyStrip {f : Point → M} {a b : C(Square, M)} {c₁ c₂ : ℝ}
    (hf : ContinuousOn f Floer.closedStrip)
    (ha : ∀ z ∈ Floer.closedStrip, z.1 ≤ c₁ → f z = stripMap a z)
    (hb : ∀ z ∈ Floer.closedStrip, c₂ ≤ z.1 → f z = stripMap b z) :
    Continuous (compactifyStrip f a b) := by
  have hfin (q : Square) :
      (V4.finiteStripParameter q.1, (q.2 : ℝ)) ∈ Floer.closedStrip := q.2.property
  have hread (g : C(Square, M)) (q : Square) (hq : (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
      stripMap g (V4.finiteStripParameter q.1, (q.2 : ℝ)) = g q := by
    change g (stripParameter (V4.finiteStripParameter q.1), chordParameter (q.2 : ℝ)) = g q
    rw [V4.stripParameter_finiteStripParameter q.1 hq,
      show chordParameter (q.2 : ℝ) = q.2 from projIcc_val zero_le_one q.2]
  have hfst : Continuous (fun q : Square ↦ (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · have hO : IsOpen {q : Square | (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage hfst
    have hg : ContinuousOn (fun q : Square ↦ f (V4.finiteStripParameter q.1, (q.2 : ℝ)))
        {q : Square | (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      refine hf.comp (ContinuousOn.prodMk ?_ ?_) (fun q _ ↦ hfin q)
      · exact (V4.contDiffOn_finiteStripParameter (n := 0)).continuousOn.comp hfst.continuousOn
          (fun q hq ↦ hq)
      · exact (continuous_subtype_val.comp continuous_snd).continuousOn
    have heq : compactifyStrip f a b =ᶠ[𝓝 p]
        fun q : Square ↦ f (V4.finiteStripParameter q.1, (q.2 : ℝ)) := by
      filter_upwards [hO.mem_nhds hp] with q hq
      have hq' : ((q.1 : ℝ) ∈ Ioo (0 : ℝ) 1) := hq
      simp only [compactifyStrip, hq', ↓reduceIte]
    exact (hg.continuousAt (hO.mem_nhds hp)).congr heq.symm
  by_cases hp0 : (p.1 : ℝ) ≤ 0
  · have hO : IsOpen {q : Square | (q.1 : ℝ) < (stripParameter c₁ : ℝ)} :=
      isOpen_lt hfst continuous_const
    have hpO : p ∈ {q : Square | (q.1 : ℝ) < (stripParameter c₁ : ℝ)} :=
      lt_of_le_of_lt hp0 (V4.stripParameter_val_mem_Ioo c₁).1
    have heq : compactifyStrip f a b =ᶠ[𝓝 p] a := by
      filter_upwards [hO.mem_nhds hpO] with q hq
      have hq' : (q.1 : ℝ) < (stripParameter c₁ : ℝ) := hq
      by_cases hqi : (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [compactifyStrip, hqi, ↓reduceIte]
        have hlt : stripParameter (V4.finiteStripParameter q.1) < stripParameter c₁ := by
          rw [V4.stripParameter_finiteStripParameter q.1 hqi]
          exact hq'
        rw [ha _ (hfin q) (stripParameter_strictMono.lt_iff_lt.mp hlt).le, hread a q hqi]
      · have hq0 : (q.1 : ℝ) ≤ 0 := by
          by_contra hcon
          exact hqi ⟨lt_of_not_ge hcon, lt_trans hq' (V4.stripParameter_val_mem_Ioo c₁).2⟩
        simp only [compactifyStrip, hqi, hq0, ↓reduceIte]
    exact a.continuous.continuousAt.congr heq.symm
  · have hp1 : 1 ≤ (p.1 : ℝ) := by
      by_contra hcon
      exact hp ⟨lt_of_not_ge hp0, lt_of_not_ge hcon⟩
    have hO : IsOpen {q : Square | (stripParameter c₂ : ℝ) < (q.1 : ℝ)} :=
      isOpen_lt continuous_const hfst
    have hpO : p ∈ {q : Square | (stripParameter c₂ : ℝ) < (q.1 : ℝ)} :=
      lt_of_lt_of_le (V4.stripParameter_val_mem_Ioo c₂).2 hp1
    have heq : compactifyStrip f a b =ᶠ[𝓝 p] b := by
      filter_upwards [hO.mem_nhds hpO] with q hq
      have hq' : (stripParameter c₂ : ℝ) < (q.1 : ℝ) := hq
      by_cases hqi : (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [compactifyStrip, hqi, ↓reduceIte]
        have hlt : stripParameter c₂ < stripParameter (V4.finiteStripParameter q.1) := by
          rw [V4.stripParameter_finiteStripParameter q.1 hqi]
          exact hq'
        rw [hb _ (hfin q) (stripParameter_strictMono.lt_iff_lt.mp hlt).le, hread b q hqi]
      · have hq0 : ¬ (q.1 : ℝ) ≤ 0 := fun h ↦
          absurd (lt_of_lt_of_le (V4.stripParameter_val_mem_Ioo c₂).1 hq'.le) (not_lt.mpr h)
        simp only [compactifyStrip, hqi, hq0, ↓reduceIte]
    exact b.continuous.continuousAt.congr heq.symm

/-- On the region left of `c₁` the compactification is `a` (both faces and finite points). -/
theorem compactifyStrip_eq_left {f : Point → M} {a b : C(Square, M)} {c₁ : ℝ}
    (ha : ∀ z ∈ Floer.closedStrip, z.1 ≤ c₁ → f z = stripMap a z) (p : Square)
    (hp : p.1 ≤ stripParameter c₁) : compactifyStrip f a b p = a p := by
  by_cases hqi : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · simp only [compactifyStrip, hqi, ↓reduceIte]
    have hle : stripParameter (V4.finiteStripParameter p.1) ≤ stripParameter c₁ := by
      rw [V4.stripParameter_finiteStripParameter p.1 hqi]
      exact hp
    rw [ha _ p.2.property (stripParameter_strictMono.le_iff_le.mp hle)]
    change a (stripParameter (V4.finiteStripParameter p.1), chordParameter (p.2 : ℝ)) = a p
    rw [V4.stripParameter_finiteStripParameter p.1 hqi,
      show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  · have hq0 : (p.1 : ℝ) ≤ 0 := by
      by_contra hcon
      have hp' : (p.1 : ℝ) ≤ (stripParameter c₁ : ℝ) := hp
      exact hqi ⟨lt_of_not_ge hcon, lt_of_le_of_lt hp' (V4.stripParameter_val_mem_Ioo c₁).2⟩
    simp only [compactifyStrip, hqi, hq0, ↓reduceIte]

/-- On the region right of `c₂` the compactification is `b` (both faces and finite points). -/
theorem compactifyStrip_eq_right {f : Point → M} {a b : C(Square, M)} {c₂ : ℝ}
    (hb : ∀ z ∈ Floer.closedStrip, c₂ ≤ z.1 → f z = stripMap b z) (p : Square)
    (hp : stripParameter c₂ ≤ p.1) : compactifyStrip f a b p = b p := by
  by_cases hqi : (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1
  · simp only [compactifyStrip, hqi, ↓reduceIte]
    have hle : stripParameter c₂ ≤ stripParameter (V4.finiteStripParameter p.1) := by
      rw [V4.stripParameter_finiteStripParameter p.1 hqi]
      exact hp
    rw [hb _ p.2.property (stripParameter_strictMono.le_iff_le.mp hle)]
    change b (stripParameter (V4.finiteStripParameter p.1), chordParameter (p.2 : ℝ)) = b p
    rw [V4.stripParameter_finiteStripParameter p.1 hqi,
      show chordParameter (p.2 : ℝ) = p.2 from projIcc_val zero_le_one p.2]
  · have hq0 : ¬ (p.1 : ℝ) ≤ 0 := fun h ↦ by
      have hp' : (stripParameter c₂ : ℝ) ≤ (p.1 : ℝ) := hp
      exact absurd (lt_of_lt_of_le (V4.stripParameter_val_mem_Ioo c₂).1 hp') (not_lt.mpr h)
    simp only [compactifyStrip, hqi, hq0, ↓reduceIte]

/-! ## The chart splice on its neck -/

section Neck

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On its neck `|s| ≤ 1` the chart splice of two maps stays in a set that the chart flattens,
provided both maps lie in that set at the spliced points and the neck lies in the chart. -/
theorem chartPreglue_neck_mem (ψ : OpenPartialHomeomorph M V) (u v : Point → M) (R t : ℝ)
    (L : Set M) (Q : Submodule ℝ V) (hflat : ψ.IsImage L Q)
    (hneck : ∀ s ∈ Icc (-1 : ℝ) 1, u ((s, t) + (R, 0)) ∈ ψ.source ∧
      v ((s, t) - (R, 0)) ∈ ψ.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R (s, t) ∈ ψ.target)
    (hu : ∀ s ∈ Icc (-1 : ℝ) 1, u ((s, t) + (R, 0)) ∈ L)
    (hv : ∀ s ∈ Icc (-1 : ℝ) 1, v ((s, t) - (R, 0)) ∈ L) :
    ∀ s ∈ Icc (-1 : ℝ) 1, StripGluing.chartPreglue ψ u v R (s, t) ∈ L := by
  intro s hs
  by_cases hl : s ≤ -1
  · rw [StripGluing.chartPreglue_left ψ u v (z := (s, t)) hl]
    exact hu s hs
  by_cases hr : 1 ≤ s
  · rw [StripGluing.chartPreglue_right ψ u v (z := (s, t)) hr]
    exact hv s hs
  obtain ⟨hsu, hsv, htg⟩ := hneck s hs
  have hpu : ψ (u ((s, t) + (R, 0))) ∈ Q := (hflat hsu).mpr (hu s hs)
  have hpv : ψ (v ((s, t) - (R, 0))) ∈ Q := (hflat hsv).mpr (hv s hs)
  have hmem : TauCeti.Floer.preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R (s, t) ∈ Q := by
    simp only [TauCeti.Floer.preglue, comp_apply, sub_zero, zero_add]
    exact Q.add_mem (Q.smul_mem _ hpu) (Q.smul_mem _ hpv)
  have hchart : StripGluing.chartPreglue ψ u v R (s, t) =
      ψ.symm (TauCeti.Floer.preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) R (s, t)) := by
    simp only [StripGluing.chartPreglue, hl, hr, ↓reduceIte]
  rw [hchart]
  apply (hflat (ψ.map_target htg)).mp
  rw [ψ.right_inv htg]
  exact hmem

end Neck

end Topology

end JainFirst.Unconditional.ContinuationBreakingPreglue
