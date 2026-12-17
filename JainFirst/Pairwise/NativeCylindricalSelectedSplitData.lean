module

public import JainFirst.Pairwise.NativeCylindricalTestConfiguration
public import JainFirst.Pairwise.NativeCylindricalSplitData

/-!
# The same datum at the actual selected planar crossings

The spatial plateaux are attached to the unique crossings constructed from
the entire native trace. This keeps both whole selected graphs and every
member of their moving family at the same actual lower reference structure.
No desired curve, crossing or ambient extension is supplied.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- Outgoing, incoming torus, incoming antidiagonal: the SAME unique actual
crossings used by the full native incidence theorem. -/
def nativeCylindricalSelectedEndPoint : Fin 3 → ℂ :=
  ![cobordismFixedPlanarParam W.outgoingProfile W.outgoingCrossing,
    cobordismFixedPlanarParam W.incomingProfile W.torusCrossing,
    cobordismFixedPlanarParam W.incomingProfile W.antidiagonalCrossing]

theorem nativeCylindricalSelectedEndPoint_height (i : Fin 3) :
    (nativeCylindricalSelectedEndPoint W i).im =
      nativeCylindricalEndHeight (R * horizontalTraceRotation.im) i := by
  fin_cases i
  · change W.outgoingProfile W.outgoingCrossing = -4 * (R * horizontalTraceRotation.im)
    calc
      _ = -4 * R * horizontalTraceRotation.im :=
        (W.outgoing_level_iff W.outgoingCrossing).mpr rfl
      _ = _ := by ring
  · change W.incomingProfile W.torusCrossing = 0
    exact (W.torus_level_iff W.torusCrossing).mpr rfl
  · change W.incomingProfile W.antidiagonalCrossing = 8 * (R * horizontalTraceRotation.im)
    calc
      _ = 8 * R * horizontalTraceRotation.im :=
        (W.antidiagonal_level_iff W.antidiagonalCrossing).mpr rfl
      _ = _ := by ring

/-- Each open plateau contains the whole corresponding selected compact
fibre, since its definition places no restriction on the compact factor. -/
theorem nativeCylindricalSelectedEndPoint_mem_neighborhood (i : Fin 3) :
    nativeCylindricalSelectedEndPoint W i ∈
      nativeCylindricalEndNeighborhood (R * horizontalTraceRotation.im) i :=
  mem_nativeCylindricalEndNeighborhood_of_height (nativeCylindricalEndScale_pos hR) i
    (nativeCylindricalSelectedEndPoint_height W i)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {σ : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  (h₀ : σ.Compatible J₀) (Q : Fin 3 → StripData σ)

local notation "IA" => ModelWithCorners.prod (𝓘(ℝ, ℂ)) I

/-- The literal original compact end Hamiltonian and full-time ACS both read
back on the selected fibre. Actual final-frame Q supplies `hZero` literally. -/
theorem nativeCylindricalSelectedSplitData_at_end
    (hZero : ∀ i t x, (Q i).hamiltonian (t, x) = 0)
    (i : Fin 3) (t : ℝ) (x : M)
    (v : TangentSpace IA (nativeCylindricalSelectedEndPoint W i, x)) :
    let c := R * horizontalTraceRotation.im
    let D := NativeCylindricalSplit.data h₀ Q c
    D.hamiltonian (t, (nativeCylindricalSelectedEndPoint W i, x)) = (Q i).hamiltonian (t, x) ∧
    D.complexStructure.tangentEndomorphism (t, (nativeCylindricalSelectedEndPoint W i, x)) v =
      (Complex.I * v.1, (Q i).complexStructure.tangentEndomorphism (t, x) v.2) := by
  exact ⟨NativeCylindricalSplit.data_at_zeroHamiltonian_end h₀ Q _ i (hZero i) t _ x,
    NativeCylindricalSplit.data_at_end h₀ Q (nativeCylindricalEndScale_pos hR) i t
      (nativeCylindricalSelectedEndPoint_mem_neighborhood W i) x v⟩

/-- Both entire static graphs and the entire affine moving family have the
same prescribed lower-boundary product structure, not merely a finite list
of planar crossings. -/
theorem nativeCylindricalSelectedSplitData_at_moving_lower
    (hLower : ∀ i, (Q i).complexStructure.freezeSmooth 0 = J₀)
    (r x : ℝ) (m : M)
    (v : TangentSpace IA
      (cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m)) :
    let D := NativeCylindricalSplit.data h₀ Q (R * horizontalTraceRotation.im)
    D.complexStructure.tangentEndomorphism
      (0, (cobordismFixedPlanarParam
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile r) x, m)) v =
      (Complex.I * v.1, J₀.toEndomorphism m v.2) :=
  NativeCylindricalSplit.data_at_lower h₀ Q _ hLower _ v

end JainFirst.Pairwise
