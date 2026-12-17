module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Packages
public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Realization
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Assembly of the general split transfer (survey `dst`)

`splitDiagonalTransfer_of_sameFibreSplit : SameFibreSplit D → SplitDiagonalTransfer D`, with proved theorems only:

1. the certified product frame `F = id ⊕ K` of the strip `u`
   (`exists_mixedStageCobordismRelativeCertifiedRoundProductFrame`, from the end readout jets of the Fredholm shape);
2. the weighted Fredholm section `C` of `u` in that frame (the hypothesis `ProductFrameFredholmAt`);
3. the compact companion `Dc` (package `SameFibreSplit`): `C` Fredholm ⇒ `Dc` Fredholm;
4. chart independence on the compact factor (`compact_surjective_of_actualStripStateRegular`, proved): `v` regular ⇒
   `Dc` onto;
5. `Dc` onto ⇒ `C` onto (package `SameFibreSplit`);
6. realization of the chart (`Stationary.actualStripStateRegular_of_surjective_linearization`, proved).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

local instance diagonalAssemblyFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance diagonalAssemblyVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance diagonalAssemblySphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance diagonalAssemblyRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint

variable {B₀ H₀ N₀ B₁ H₁ N₁ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- **The general split transfer from the same-fibre split.** Every other step is a proved theorem. -/
theorem splitDiagonalTransfer_of_sameFibreSplit
    (hS : SameFibreSplit D (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (N₀ := N₀) (N₁ := N₁) (N₂ := N₂)) :
    SplitDiagonalTransfer D (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (N₀ := N₀) (N₁ := N₁) (N₂ := N₂) := by
  intro A hA Q hQ σ hσ y₀ m hm hneg Z hZ hcZ hSplit k₀ j₁ k₁ hL₁ hK₁ hUpper L₀ L₁ hRange₀ hRange₁
    input output u x y v huv δ hδ hδm hFred hreg
  subst hRange₀ hRange₁
  obtain ⟨r, hr, hJets, hSec⟩ := hFred
  have hFace : ∀ (b : Bool) (t : ChordInterval), u.map (side b, t) = u.map (side b, mid) := by
    intro b t
    cases b
    · have h₀' := (u.atOutput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian A hA output t)
      have h₁' := (u.atOutput mid).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian A hA output mid)
      exact h₀'.trans h₁'.symm
    · have h₀' := (u.atInput t).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian A hA input t)
      have h₁' := (u.atInput mid).trans
        (Native.Gluing.chord_constant_of_zeroHamiltonian A hA input mid)
      exact h₀'.trans h₁'.symm
  obtain ⟨F, -, hProf, -, hCommon, K, hFK, hMK⟩ :=
    exists_mixedStageCobordismRelativeCertifiedRoundProductFrame D u.map u.smooth
      (fun d ↦ u.map (side d, mid)) hFace hr hJets
  obtain ⟨T, C, hC0, hCz, hCd, hCF⟩ := hSec F hCommon hProf
  obtain ⟨h₀, h₁, Tc, Dc, -, -, -, hFD, hSD⟩ :=
    hS A hA Q hQ hσ y₀ m hm hneg Z hZ hcZ hSplit k₀ j₁ k₁ hL₁ hK₁ hUpper rfl rfl u v huv F K
      hFK hMK T δ hδ.le hδm C hC0 hCz hCd
  have hv : v.map = cobordismFixedBoundary_compactCentre D u.map := by
    ext q : 1
    rw [huv]
    rfl
  have hDs := compact_surjective_of_actualStripStateRegular D hQ v _ hv K h₀ h₁ Tc Dc (hFD hCF) hreg
  exact Stationary.actualStripStateRegular_of_surjective_linearization hA
    (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D) hδ C hCz hCd (hSD hDs)

section Members

open JainFirst.Analysis JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndData

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "W'" => bufferedWindow W

local instance diagonalAssemblyTraceCharted : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance diagonalAssemblyTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The transfer for one family of end data, from its packages.** The same-fibre split (package S, at the model
types of the brane carriers of every stage and end), the end frame transport (package T), the joint Fredholm window of
the families (package FJ) and the correspondence (package MC) give `EndsDiagonalTransfer`; the cap is the minimum of the
joint window and the planar cap of the three crossings (`exists_crossing_planarCap`, proved), and every other step is a
proved theorem. -/
theorem endsDiagonalTransfer_of_packages
    (hS : ∀ (s : Finset E) (k : Fin 3), SameFibreSplit RD (I₀ := IV)
      (I₁ := (IT).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1))
    (hT : EndFrameTransport G φ edge hR) (a : Dart E → Vec3) {Λ : Type}
    (ends : Λ → Finset E × Bool → StripData (sphereProductForm (Dart E)))
    (Fam : ∀ (p : Λ) (s : Finset E),
      NativeCylindricalAdmissible.Family RD W'
        (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im)))
    (hJ : EndsJointFredholm G φ edge hRef upper hUpper hR W a ends Fam)
    (hC : EndsCorrespondence G φ edge hRef upper hUpper hR W a ends Fam) :
    EndsDiagonalTransfer G φ edge hRef upper hUpper hR W a ends Fam := by
  obtain ⟨η, hη, hFred⟩ := hJ
  obtain ⟨ε, hε, hεo, hεt, hεa, -⟩ := exists_crossing_planarCap (W')
  have hcase : ∀ (δ : ℝ), 0 < δ → δ < min η ε → ∀ p : Λ, EndsRegular G φ edge hR (ends p) δ →
      ∀ (s : Finset E) (b : HilbertParameters) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile),
      (profile = (W').outgoingProfile ∨ (profile = (W').incomingProfile ∧ edge ∉ s)) →
      ∀ {input output : HamiltonianChord ((Fam p s).data b)
          (cobordismFixedBoundaryLower profile (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
          (cobordismFixedBoundaryUpper hR (remainingStage edge s))}
        (u : Strip ((Fam p s).data b) input output), StripClass.diagonal.mem u →
        ActualStripStateRegular
          (cobordismFixedBoundary_embeddingBrane
            (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false)) hprofile))
          (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
    intro δ hδ hδβ p hreg s b profile hprofile hprof input output u hu
    obtain ⟨k, y₀, m, hm, hneg, hslope, Z, hZ, hcZ, hSplit, hUp, x, y, v, huv, x₁, y₁, w, hw, hk₀, hvw⟩ :=
      hC p s b hprofile hprof u hu
    have hδm : δ < -Real.arctan m := by
      have hδε : δ < ε := hδβ.trans_le (min_le_right _ _)
      rcases hslope with h | h | h <;> rw [h]
      · exact hδε.trans_le hεo
      · exact hδε.trans_le hεt
      · exact hδε.trans_le hεa
    have hregv := hT (ends p (endIndex edge s k)) (endIndex edge s k) w
      (movedLowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false))) hk₀ v hvw δ
      (hreg s k w hw)
    have hZero : ∀ t z, ((Fam p s).data b).hamiltonian (t, z) = 0 := fun t z ↦ by
      rw [(Fam p s).sameHamiltonian b]
      rfl
    have hK₁ := compactEndParam_isLagrangian edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k)
    rw [← compactEndEmbedding_coe edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k)] at hK₁
    exact splitDiagonalTransfer_of_sameFibreSplit RD (hS s k) ((Fam p s).data b) hZero
      (endsCompactData edge (ends p) s k) (fun _ _ ↦ rfl) hprofile y₀ m hm hneg Z hZ hcZ
      hSplit (movedLowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false)))
      (upperEmbedding edge hR s) (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))
      (upperEmbedding_isLagrangian edge hR s) hK₁ hUp
      (lowerEmbedding_range G φ edge (originalHeightData hRef upper hUpper a (∅,false)) hprofile)
      (upperEmbedding_range edge hR s) u v huv δ hδ hδm
      (hFred δ hδ (hδβ.trans_le (min_le_left _ _)) p s b hprofile hprof u) hregv
  refine ⟨min η ε, lt_min hη hε, fun δ hδ hδβ p hreg ↦ ⟨?_, ?_⟩⟩
  · intro s _ b input output u hu
    exact hcase δ hδ hδβ p hreg s b _ (Or.inl rfl) u hu
  · intro s hs b input output u hu
    exact hcase δ hδ hδβ p hreg s b _ (Or.inr ⟨rfl, hs⟩) u hu

/-- **The action re-typed to the end family, from its packages** (S, T, FJ for the members, MC for the members). -/
theorem memberDiagonalTransfer_of_packages
    (hS : ∀ (s : Finset E) (k : Fin 3), SameFibreSplit RD (I₀ := IV)
      (I₁ := (IT).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1))
    (hT : EndFrameTransport G φ edge hR)
    (hJ : MemberJointFredholm G φ edge hRef upper hUpper hR W)
    (hC : MemberCorrespondence G φ edge hRef upper hUpper hR W) :
    MemberDiagonalTransfer G φ edge hRef upper hUpper hR W := by
  intro a hEnd hFinite U hU Q hQ Fam
  exact endsDiagonalTransfer_of_packages G φ edge hRef upper hUpper hR W hS hT a Q.data Fam
    (hJ a hEnd hFinite U hU Q hQ Fam) (hC a U Q hQ Fam)

/-- **The instance over the Cayley seed families** (the compiled `CylindricalRegularity.DiagonalTransfer`), from the
packages S, T and the seed forms of FJ and MC (both provable now from proved declarations). The seed baseline
`actualSharedData` is definitionally `endsSharedData … (P a)`; "every `b`" gives the residual form. -/
theorem diagonalTransfer_of_packages
    (hS : ∀ (s : Finset E) (k : Fin 3), SameFibreSplit RD (I₀ := IV)
      (I₁ := (IT).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1))
    (hT : EndFrameTransport G φ edge hR)
    (hJ : SeedJointFredholm G φ edge hRef upper hUpper hR W)
    (hC : SeedCorrespondence G φ edge hRef upper hUpper hR W) :
    DiagonalTransfer G φ edge hRef upper hUpper hR W := by
  intro a hEnd hFinite Fam
  obtain ⟨β, hβ, h⟩ := endsDiagonalTransfer_of_packages (Λ := Unit) G φ edge hRef upper hUpper hR W hS hT a
    (fun _ ↦ originalHeightData hRef upper hUpper a) (fun _ s ↦ Fam s) (hJ a hEnd hFinite Fam) (hC a Fam)
  refine ⟨β, hβ, fun δ hδ hδβ hreg ↦ ?_⟩
  obtain ⟨ho, hi⟩ := h δ hδ hδβ () hreg
  exact ⟨fun s hs ↦ Filter.Eventually.of_forall fun b ↦ ho s hs b,
    fun s hs ↦ Filter.Eventually.of_forall fun b ↦ hi s hs b⟩

end Members

end JainFirst.Unconditional.CylindricalRegularity.Diagonal
