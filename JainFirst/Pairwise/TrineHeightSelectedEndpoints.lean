module

public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Floer.NativeStripSelectedCuts
public import JainFirst.NativeStripExteriorCuts
public import JainFirst.NativeStripNeckMatching
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Endpoints of selected trine profiles with concentration retained

The actual complementary necks match every internal and exterior chord of
the ordered finite profile family. Concentration inside the profile bodies
does not enter the neck argument and is retained without restriction.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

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

/-- Every nonempty ordered selected family for the prescribed height matches
its original exterior and adjacent profile chords. Its concentration sets
may be nonempty and the original energy bound is unrestricted. -/
theorem prescribedHeight_selected_finite_endpoints
    (ε : ℝ) (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, TrineSelectedStripProfile u (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - c i n|) → (u n).longitudinalWindowMass s 2 < η) :
    output = (p 0).output ∧
      (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
      (p (Fin.last N)).input = input := by
  obtain ⟨σ, R, _, hR, _, hOrd, hLeft, hRight, _, _, hSmall'⟩ :=
    exists_nativeStrip_selected_movingCuts p hOrder hSmall
  let center (i : Fin (N + 1)) (n : ℕ) := c i (σ n)
  let a (i : Fin (N + 1)) (n : ℕ) := center i n - R n
  let b (i : Fin (N + 1)) (n : ℕ) := center i n + R n
  have hGap (i : Fin N) (n : ℕ) : b i.castSucc n < a i.succ n :=
    hOrd i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)) n
  have hMono (n : ℕ) : Monotone (fun i ↦ center i n) := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · have h' := hOrd i j h n
      change center i n + R n < center j n - R n at h'
      linarith only [h', hR n]
    · rfl
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≤ a 0 n, (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hSmall' η hη] with n hn s hs
    apply hn s
    intro i
    have hl := hMono n (Fin.zero_le i)
    change s ≤ center 0 n - R n at hs
    exact (by linarith only [hs, hl] : R n ≤ -(s - center i n)).trans (neg_le_abs _)
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ≥ b (Fin.last N) n, (u (σ n)).longitudinalWindowMass s 2 < η := by
    intro η hη
    filter_upwards [hSmall' η hη] with n hn s hs
    apply hn s
    intro i
    have hr := hMono n (Fin.le_last i)
    change center (Fin.last N) n + R n ≤ s at hs
    exact (by linarith only [hs, hr] : R n ≤ s - center i n).trans (le_abs_self _)
  have hMassM (i : Fin N) :=
    nativeStrip_local_mass_between_selected_cuts σ R hR hOrd hSmall' i.castSucc i.succ rfl
  obtain ⟨l, r, hBounds, hOut, hIn, _, _⟩ :=
    exists_hamiltonianStrip_exterior_cuts hω (u ∘ σ) (a 0) (b (Fin.last N))
  have hLocalL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (l n) (a 0 n), (u (σ n)).longitudinalWindowMass s 2 < η :=
    fun η hη ↦ (hMassL η hη).mono fun _ hn s hs ↦ hn s hs.2
  have hLocalR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ s ∈ Icc (b (Fin.last N) n) (r n), (u (σ n)).longitudinalWindowMass s 2 < η :=
    fun η hη ↦ (hMassR η hη).mono fun _ hn s hs ↦ hn s hs.1
  have hL₀ : globalTrine = range (B false).embedding := (trineArcBrane_support false).symm
  have hL₁ : globalEquators = range (B true).embedding := (trineArcBrane_support true).symm
  have hDisc := prescribedHeight_chordInitial_discrete ε D hH hε hπ
  have hOutEq := (hamiltonianStrip_neck_chords_match_of_local_mass D
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion hω
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true) hL₀ hL₁ hDisc
    output (p 0).output (u ∘ σ) (fun n ↦ hA (σ n)) l (a 0)
    (Eventually.of_forall fun n ↦ (hBounds n).1.le) hLocalL hOut (hLeft 0)).1
  have hInEq := (hamiltonianStrip_neck_chords_match_of_local_mass D
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion hω
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true) hL₀ hL₁ hDisc
    (p (Fin.last N)).input input (u ∘ σ) (fun n ↦ hA (σ n)) (b (Fin.last N)) r
    (Eventually.of_forall fun n ↦ (hBounds n).2.le) hLocalR (hRight (Fin.last N)) hIn).1
  refine ⟨hOutEq, fun i ↦ ?_, hInEq⟩
  exact (hamiltonianStrip_neck_chords_match_of_local_mass D
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion hω
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true) hL₀ hL₁ hDisc
    (p i.castSucc).input (p i.succ).output (u ∘ σ) (fun n ↦ hA (σ n))
    (b i.castSucc) (a i.succ) (Eventually.of_forall fun n ↦ (hGap i n).le)
    (hMassM i) (hRight i.castSucc) (hLeft i.succ)).1

end JainFirst.Pairwise.TrineAmbient
