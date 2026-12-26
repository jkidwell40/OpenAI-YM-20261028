import WilsonContinuumLorentzBoost

/-!
# Stage 9C — Discharge positive-coupling and seed-normalization premises

Compilation candidate after verified Stage 9B, commit
cdb8149d729d5ec5e7986d4613598404fb9ad5c0 (463 audit reports).

The public existence specification already includes WilsonRegularity.
Its positive logarithmic running forces eventual strict positivity of
the actual bare coupling, uniformly over all volume indices.
Partition positivity then follows from the verified finite transfer
trace identity, not from a new seed hypothesis.

The remaining quantitative seed is smallness of the actual Wilson
defect at one fixed physical size, with the dyadic schedule required
by the proved recursion. The dense actual spectral realization
remains an independent, unproved analytic obligation.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open Filter
open scoped Topology

/-- Strict increase of the positive integer denominators gives a
cutoff bound that is independent of all volume choices. -/
theorem wilsonDenominator_ge_succ {g : GaugeGroup} (C : WilsonFamily g) (N : ℕ) :
    N + 1 ≤ (C.denominator N).val := by
  induction N with
  | zero =>
      exact (C.denominator 0).pos
  | succ N ih =>
      have hlt := C.denominatorStrict (Nat.lt_succ_self N)
      change (C.denominator N).val < (C.denominator (N+1)).val at hlt
      omega

/-- The logarithmic scale in the public running law is positive once
the cutoff index is at least one. -/
theorem wilsonLogInvMesh_pos {g : GaugeGroup} (C : WilsonFamily g)
    (N : ℕ) (hN : 1 ≤ N) : 0 < Real.log (C.mesh N)⁻¹ := by
  have hd := wilsonDenominator_ge_succ C N
  have hden : 1 < (C.denominator N).val := by omega
  have hc : (1 : ℝ) < ((C.denominator N).val : ℝ) := by exact_mod_cast hden
  rw [WilsonFamily.mesh, inv_inv]
  exact Real.log_pos hc

/-- A lower logarithmic running bound holds at the same cutoff for
EVERY volume index. In particular the positivity assumption in the
transfer construction is available from the actual public regularity. -/
theorem wilsonBeta_uniformEventually_pos {g : GaugeGroup}
    (C : WilsonFamily g) (hReg : WilsonRegularity C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ p : ℕ, 0 < C.beta N p := by
  obtain ⟨s, hs, hrun⟩ := hReg.running
  obtain ⟨N₀, hclose⟩ := eventually_atTop.1 (hrun (s/2) (by positivity))
  refine ⟨max N₀ 1, ?_⟩
  intro N hN p
  have hlog := wilsonLogInvMesh_pos C N ((le_max_right N₀ 1).trans hN)
  have h := hclose N ((le_max_left N₀ 1).trans hN) p
  have hlo := (abs_lt.mp h).1
  have hquot : s/2 < C.beta N p / Real.log (C.mesh N)⁻¹ := by
    linarith only [hlo]
  have hb := (lt_div_iff₀ hlog).mp hquot
  exact (mul_pos (by positivity : 0 < s/2) hlog).trans hb

/-- The positivity premise in Stage 9B follows at any chosen order,
without assuming that the couplings are constant across volumes. -/
theorem wilsonBeta_eventualNonneg_of_regularity {g : GaugeGroup}
    (C : WilsonFamily g) (order : ℕ → ℕ) (hReg : WilsonRegularity C) :
    ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k) := by
  obtain ⟨N₀, hpos⟩ := wilsonBeta_uniformEventually_pos C hReg
  exact ⟨N₀, fun N hN k => (hpos N hN (order k)).le⟩

/-- The same actual cube partition function used by the defect, with
positivity deduced from the already verified transfer trace result. -/
theorem wilsonCubePartition_pos_of_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    0 < wilsonPartition C N p l := by
  rw [← rectangularWilsonPartition_cube C N p l]
  exact rectangularWilsonPartition_pos_of_beta_nonneg C N p (cubeSides l) hβ

/-- Isolate the remaining quantitative one-scale estimate. This is
not a proven estimate: it includes the dyadic period schedule and
requires smallness uniformly in the cutoff and every selected target
at the target's OWN bare coupling. Partition positivity is omitted
because regularity and the transfer trace imply it. -/
def WilsonDyadicSmallDefect {g : GaugeGroup} (C : WilsonFamily g)
    (order : ℕ → ℕ) : Prop :=
  ∃ base : ℕ+,
    (∀ k : ℕ, ∃ j : ℕ, C.period (order k) = base * (2 : ℕ+) ^ j) ∧
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ,
      wilsonDefect C N (order k) (base * C.denominator N) ≤ (1/4096 : ℝ)

/-- Under the original public regularity the two seed formulations
are equivalent. This changes no defect or constant. -/
theorem wilsonOneScale_iff_smallDefect_of_regularity {g : GaugeGroup}
    (C : WilsonFamily g) (order : ℕ → ℕ) (hReg : WilsonRegularity C) :
    OneScaleDefectBound C order ↔ WilsonDyadicSmallDefect C order := by
  constructor
  · rintro ⟨base,hperiod,N₀,hseed⟩
    exact ⟨base,hperiod,N₀,fun N hN k => (hseed N hN k).2.2⟩
  · rintro ⟨base,hperiod,N₀,hseed⟩
    obtain ⟨Nβ,hβ⟩ := wilsonBeta_eventualNonneg_of_regularity C order hReg
    refine ⟨base,hperiod,max N₀ Nβ,?_⟩
    intro N hN k
    have hb := hβ N ((le_max_right N₀ Nβ).trans hN) k
    have hs := hseed N ((le_max_left N₀ Nβ).trans hN) k
    exact ⟨wilsonCubePartition_pos_of_nonneg C N (order k)
      (base * C.denominator N) hb,
      wilsonCubePartition_pos_of_nonneg C N (order k)
        (2 * (base * C.denominator N)) hb, hs⟩

/-- The existing public regularity and reconstruction plus two
explicit analytic obligations imply the original invariant mass-gap
predicate for the SAME hierarchy.

Neither quantitative seed nor selected-theory spectral realization is
asserted here. No new axioms or alternate mass-gap definition. -/
theorem continuumMassGap_of_regular_seed_realization
    {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ)
    (hReg : WilsonRegularity C) (hP : T.Properties order)
    (hSeed : WilsonDyadicSmallDefect C order)
    (hR : ContinuumSpectralRealization T order) : T.HasMassGap :=
  continuumMassGap_of_oneScale_realization_geometric T order hP
    ((wilsonOneScale_iff_smallDefect_of_regularity C order hReg).mpr hSeed)
    (wilsonBeta_eventualNonneg_of_regularity C order hReg) hR

end YangMills

#print axioms YangMills.wilsonDenominator_ge_succ
#print axioms YangMills.wilsonLogInvMesh_pos
#print axioms YangMills.wilsonBeta_uniformEventually_pos
#print axioms YangMills.wilsonBeta_eventualNonneg_of_regularity
#print axioms YangMills.wilsonCubePartition_pos_of_nonneg
#print axioms YangMills.WilsonDyadicSmallDefect
#print axioms YangMills.wilsonOneScale_iff_smallDefect_of_regularity
#print axioms YangMills.continuumMassGap_of_regular_seed_realization
