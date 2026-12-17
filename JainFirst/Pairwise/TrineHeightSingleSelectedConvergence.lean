module

public import JainFirst.Pairwise.TrineHeightSelectedConservation
public import JainFirst.Pairwise.TrineHeightSelectedNonempty
public import JainFirst.Floer.NativeStripSelectedCuts
public import JainFirst.Floer.NativeStripFiniteNeckCloseness
public import JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.Floer.FiniteStripPhysicalSewnClass
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.StripLevelsMatching
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Uniform native convergence to a single selected trine profile

A single selected profile without concentration determines the actual
external chords. The moving body cuts and uniform outer-neck estimates
then give uniform convergence on the entire compactified strip after
longitudinal translation. The original quotient topology therefore gives
convergence of the unshifted native moduli points.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000

local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

/-- Growing body windows and true outer-tail control give convergence in
the original compactified-map topology. Endpoint matching is derived from
the selected family, not assumed. -/
theorem exists_prescribedHeight_singleSelected_tendsto_map
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : TrineSelectedStripProfile u c χ) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - c n| → (u n).longitudinalWindowMass s 2 < η) :
    output = p.output ∧ p.input = input ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun n ↦ ((u (σ n)).longitudinalShift (c (σ n))).map) atTop
          (𝓝 p.strip.map) := by
  let centers : Fin 1 → ℕ → ℝ := fun _ ↦ c
  let profiles : ∀ i, TrineSelectedStripProfile u (centers i) χ := fun _ ↦ p
  have hOrder : ∀ i j : Fin 1, i < j →
      Tendsto (fun n ↦ centers j n - centers i n) atTop atTop := by
    intro i j hij
    have he : i = j := Subsingleton.elim _ _
    exact (hij.ne he).elim
  have hResidual : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - centers i n|) → (u n).longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R, hR, hTail⟩ := hSmall η hη
    exact ⟨R, hR, hTail.mono (fun n hn s hs ↦ hn s (hs 0))⟩
  obtain ⟨hOut, _, hIn, _, _⟩ := prescribedHeight_selected_finite_endpoints_energy_class
    ε D hH hε hπ hA profiles hOrder hResidual (fun _ ↦ hZ)
  change output = p.output at hOut
  change p.input = input at hIn
  refine ⟨hOut, hIn, ?_⟩
  obtain ⟨σ, R, hσ, hR, hRtop, _, _, hCutR, hBody, _, hNeck⟩ :=
    exists_nativeStrip_selected_movingCuts profiles hOrder hResidual
  let a : Fin 1 → ℕ → ℝ := fun _ n ↦ c (σ n) - R n
  let b : Fin 1 → ℕ → ℝ := fun _ n ↦ c (σ n) + R n
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≤ a 0 n,
      (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hNeck η hη] with n hn s hs
    apply hn s
    intro i
    change R n ≤ |s - c (σ n)|
    change s ≤ c (σ n) - R n at hs
    exact (by linarith only [hs] : R n ≤ -(s - c (σ n))).trans (neg_le_abs _)
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ≥ b (Fin.last 0) n,
      (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hNeck η hη] with n hn s hs
    apply hn s
    intro i
    change R n ≤ |s - c (σ n)|
    change c (σ n) + R n ≤ s at hs
    exact (by linarith only [hs] : R n ≤ s - c (σ n)).trans (le_abs_self _)
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  obtain ⟨hLeft, hRight, _⟩ := nativeStrip_selected_finite_neck_close
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion hω
    (prescribedHeight_nativeNondegenerate D ε hH hε hπ) hL₀.symm hL₁.symm
    (prescribedHeight_chordInitial_discrete ε D hH hε hπ)
    (u ∘ σ) (fun n ↦ hA (σ n)) a b (fun i ↦ i.elim0)
    hMassL hMassR (fun i ↦ i.elim0) (fun _ ↦ p.input) hCutR
  refine ⟨σ, hσ, Metric.tendsto_nhds.2 fun η hη ↦ ?_⟩
  have hη₂ : 0 < η / 2 := half_pos hη
  filter_upwards [hBody 0 hZ η hη, hLeft (η / 2) hη₂, hRight (η / 2) hη₂,
    Floer.eventually_compact_left_tail p.strip hRtop hη₂,
    Floer.eventually_compact_right_tail p.strip hRtop hη₂]
    with n hnBody hnLeft hnRight hnProfileL hnProfileR
  apply (ContinuousMap.dist_lt_iff hη).2
  rintro ⟨x, t⟩
  rcases param_cases x with rfl | rfl | ⟨s, rfl⟩
  · change dist (((u (σ n)).longitudinalShift (c (σ n))).map (chordStart, t))
      (p.strip.map (chordStart, t)) < η
    rw [((u (σ n)).longitudinalShift (c (σ n))).atOutput, p.strip.atOutput,
      congrArg (fun q : HamiltonianChord D globalTrine globalEquators ↦ q.val t) hOut,
      dist_self]
    exact hη
  · change dist (((u (σ n)).longitudinalShift (c (σ n))).map (chordFinish, t))
      (p.strip.map (chordFinish, t)) < η
    rw [((u (σ n)).longitudinalShift (c (σ n))).atInput, p.strip.atInput, hIn,
      dist_self]
    exact hη
  rw [Strip.longitudinalShift_map, compactStripShift_finite]
  by_cases hsL : s ≤ -R n
  · have hs : stripParameter (s + c (σ n)) ≤ stripParameter (a 0 n) :=
      stripParameter_strictMono.monotone (by dsimp [a]; linarith only [hsL])
    have h₁ := hnLeft _ hs t
    have h₂ := hnProfileL _ (stripParameter_strictMono.monotone hsL) t
    rw [congrArg (fun q : HamiltonianChord D globalTrine globalEquators ↦ q.val t)
      hOut.symm] at h₂
    exact (dist_triangle _ (output.val t) _).trans_lt (by
      rw [dist_comm (output.val t)]
      exact (add_lt_add h₁ h₂).trans_eq (add_halves η))
  by_cases hsR : R n ≤ s
  · have hs : stripParameter (b (Fin.last 0) n) ≤ stripParameter (s + c (σ n)) :=
      stripParameter_strictMono.monotone (by dsimp [b]; linarith only [hsR])
    have h₁ := hnRight _ hs t
    have h₂ := hnProfileR _ (stripParameter_strictMono.monotone hsR) t
    rw [congrArg (fun q : HamiltonianChord D globalTrine globalEquators ↦ q.val t)
      hIn] at h₂
    exact (dist_triangle _ (input.val t) _).trans_lt (by
      rw [dist_comm (input.val t)]
      exact (add_lt_add h₁ h₂).trans_eq (add_halves η))
  exact hnBody s ⟨(lt_of_not_ge hsL).le, (lt_of_not_ge hsR).le⟩ t

/-- The same native convergence produces an actual same-ended limit strip
and convergence in the original translation quotient. The original sequence
is not replaced by a new carrier or a weaker topology. -/
theorem exists_prescribedHeight_singleSelected_tendsto_quotient
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : TrineSelectedStripProfile u c χ) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hNonstationary : ∀ n, (u n).Nonstationary) (hZ : p.concentration = ∅)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - c n| → (u n).longitudinalWindowMass s 2 < η) :
    ∃ (σ : ℕ → ℕ) (v : Strip D input output) (hv : v.Nonstationary),
      StrictMono σ ∧ v.map = p.strip.map ∧
        Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c (σ n))) atTop (𝓝 v) ∧
        Tendsto (fun n ↦ stripPoint D input output ⟨u (σ n), hNonstationary (σ n)⟩)
          atTop (𝓝 (stripPoint D input output ⟨v, hv⟩)) := by
  obtain ⟨hOut, hIn, σ, hσ, hMap⟩ :=
    exists_prescribedHeight_singleSelected_tendsto_map ε D hH hε hπ p hA hZ hSmall
  let v : Strip D input output := {
    p.strip with
    atOutput := fun t ↦ by rw [p.strip.atOutput, ← hOut]
    atInput := fun t ↦ by rw [p.strip.atInput, hIn] }
  have hv : v.Nonstationary :=
    trineSelectedStripProfile_nonstationary_of_concentration_empty p hZ
  have hStrip : Tendsto (fun n ↦ (u (σ n)).longitudinalShift (c (σ n))) atTop (𝓝 v) := by
    rw [(IsInducing.induced (fun w : Strip D input output ↦ w.map)).tendsto_nhds_iff]
    exact hMap
  refine ⟨σ, v, hv, hσ, rfl, hStrip, ?_⟩
  let w (n : ℕ) : {w : Strip D input output // w.Nonstationary} :=
    shiftNativeStrip D input output (c (σ n)) ⟨u (σ n), hNonstationary (σ n)⟩
  have hw : Tendsto w atTop (𝓝 ⟨v, hv⟩) := by
    rw [tendsto_subtype_rng]
    exact hStrip
  have hq := ((isQuotientMap_stripPoint D input output).continuous.tendsto ⟨v, hv⟩).comp hw
  simpa only [Function.comp_def, w, stripPoint_shiftNativeStrip] using hq

end JainFirst.Pairwise.TrineAmbient
