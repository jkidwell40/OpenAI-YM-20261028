import Construction
import WilsonContinuumPublicLimit

/-!
# Stage 9R — Literal actual-construction dyadic refinement

Baseline: Stage 9P, commit 0c8a49f04b6eca6581a5d7876afb1ba925f22731.
Requires the two accompanying narrow source patches: Paid.periodFormula
and its proof at the existing Wait.ready witness.

The period registry purchased in the construction is not itself a
dyadic-data hypothesis. The actual calendar Program.book has periods
4 * (M + i + 1). Retain that fact in Paid, then recover it from the
funded Run's own valid certificate. No new family is substituted for
the one used in continuum_with_position_tests.

For ANY anchor index a, request periods L(a)*2^k. An arbitrary
strictly increasing extraction of this request retains a common base.
This does not prove the small-defect estimate at that base, nor the
selected spectral realization.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE.Orbits YM.Nonperturbative

/-- Request exact powers of two times the physical period at anchor a.
The subtraction is safe because the product is at least M+1. -/
def wilsonDyadicRequestedIndex (M a k : ℕ) : ℕ :=
  (M+a+1)*(2 : ℕ)^k - (M+1)

/-- Exact natural-number identity, including the first (anchor) term. -/
theorem wilsonDyadicRequestedIndex_add (M a k : ℕ) :
    M + wilsonDyadicRequestedIndex M a k + 1 = (M+a+1)*(2 : ℕ)^k := by
  have hpos : 0 < (2 : ℕ)^k := by positivity
  have hle : M+1 ≤ (M+a+1)*(2 : ℕ)^k :=
    (show M+1 ≤ M+a+1 by omega).trans (Nat.le_mul_of_pos_right _ hpos)
  unfold wilsonDyadicRequestedIndex
  omega

/-- The requested order is admissible for the public construction. -/
theorem wilsonDyadicRequestedIndex_strict (M a : ℕ) :
    StrictMono (wilsonDyadicRequestedIndex M a) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have hpos : 0 < (2 : ℕ)^k := by positivity
  have hlt : (M+a+1)*(2 : ℕ)^k < (M+a+1)*(2 : ℕ)^(k+1) := by
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by omega) (by omega)
  have h₀ := wilsonDyadicRequestedIndex_add M a k
  have h₁ := wilsonDyadicRequestedIndex_add M a (k+1)
  omega

/-- Coercions of the actual positive-integer dyadic powers. -/
theorem wilsonDyadicTwoPow_val (k : ℕ) :
    ((2 : ℕ+)^k).val = (2 : ℕ)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pow_succ, PNat.mul_coe, ih] <;> rfl

/-- The period equality at all requested indices; no coupling or
cutoff index has been modified. -/
theorem wilsonDyadicRequestedPeriod {g : GaugeGroup}
    (C : WilsonFamily g) (M a k : ℕ)
    (hM : ∀ i : ℕ, (C.period i).val = 4*(M+i+1)) :
    C.period (wilsonDyadicRequestedIndex M a k) =
      C.period a * (2 : ℕ+)^k := by
  have hval : (C.period (wilsonDyadicRequestedIndex M a k)).val =
      (C.period a * (2 : ℕ+)^k).val := by
    calc
      _ = 4*(M+wilsonDyadicRequestedIndex M a k+1) := hM _
      _ = 4*((M+a+1)*(2 : ℕ)^k) := by rw [wilsonDyadicRequestedIndex_add]
      _ = (4*(M+a+1))*(2 : ℕ)^k := by ring
      _ = _ := by rw [PNat.mul_coe, hM a, wilsonDyadicTwoPow_val]
  exact Subtype.ext hval

/-- The exact period geometry of the actual chosen funded Run,
not of another family satisfying the same public existence statement. -/
theorem actualFundedWilson_period_formula (g : GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    ∃ M : ℕ, ∀ i : ℕ,
      ((wilsonFamily (g := g)
        (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family).period i).val =
        4*(M+i+1) := by
  exact (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).alloy.B.valid.periodFormula

/-- The SAME actual constructed family has all public hierarchy
properties on a dyadic volume subsequence from any chosen anchor.
The exponent sequence is itself strictly increasing; refinement
may skip powers, but can never leave the original dyadic ray.

This proof uses the original all-orders extraction on fundedRun,
and the same public Wilson, reconstruction, OPE and trace adapters
as Construction.lean. In particular, neither an arbitrary new
Wilson family nor a replacement hierarchy is introduced.
-/
theorem constructed_with_dyadic_public_hierarchies
    (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ M : ℕ, (∀ i : ℕ, (C.period i).val = 4*(M+i+1)) ∧
        ∀ a : ℕ, ∃ (order exponent : ℕ → ℕ) (T : Hierarchy C),
          StrictMono order ∧ StrictMono exponent ∧
          (∀ k : ℕ, C.period (order k) = C.period a * (2 : ℕ+)^(exponent k)) ∧
          T.Properties order := by
  let R := Independent.fundedRun (GaugeGroup.coreSimple hg) hb
  let C : YM.Family g.core := R.family
  obtain ⟨M,hM⟩ := actualFundedWilson_period_formula g hg b hb
  obtain ⟨_,allOrders⟩ :=
    continuum_with_position_tests.{0,0} (GaugeGroup.coreSimple hg) hb
  refine ⟨wilsonFamily C, regular C hg R.makes, M, hM, ?_⟩
  intro a
  let p : Extraction.Order :=
    ⟨Extraction.Sequence.full,
      ⟨wilsonDyadicRequestedIndex M a, wilsonDyadicRequestedIndex_strict M a⟩⟩
  obtain ⟨q,S,F,L,Q,D,ordered,uv,core,nested,same,contacts,basis,thresholds,
      X,first,four⟩ := allOrders p
  have ope : Headline.SeparatedOPE F Q := by
    refine ⟨core.ope.coefficients, ?_, core.joint⟩
    intro I J _ _ d e x y K η c ε hK hη hc hε D'
    exact core.point x y hK hη hc hε D'
  have trace : Headline.TraceExclusions.{0,0} F :=
    ⟨core.trace.centered, core.trace.identified, core.trace.shortDistance,
      core.trace.positive, core.trace.wick,
      fun n U physical unit translations =>
        core.trace.maxwell n U ⟨physical,unit,translations⟩,
      core.trace.invariant⟩
  refine ⟨(p.refine q).per, q.per, hierarchy F Q,
    (p.refine q).per.monotone, q.per.monotone, ?_, ?_⟩
  · intro k
    change (wilsonFamily C).period (wilsonDyadicRequestedIndex M a (q.per k)) =
      (wilsonFamily C).period a * (2 : ℕ+)^(q.per k)
    exact wilsonDyadicRequestedPeriod (wilsonFamily C) M a (q.per k) hM
  · exact ⟨wilsonLimit F Q ordered,
      publicReconstruction F Q L core.reconstruction,
      publicOPE F Q ope, publicTrace F Q hg trace⟩

/-- Only the genuine quantitative small-defect inequality remains
in the Stage 9C/P seed once the exact dyadic schedule is supplied.
The base is the SAME anchor used in both the geometry and the bound. -/
theorem wilsonDyadicSmallDefect_of_period_and_bound
    {g : GaugeGroup} (C : WilsonFamily g) (order exponent : ℕ → ℕ)
    (base : ℕ+)
    (hPeriod : ∀ k : ℕ, C.period (order k) = base * (2 : ℕ+)^(exponent k))
    (hBound : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ,
      wilsonDefect C N (order k) (base*C.denominator N) ≤ (1/4096 : ℝ)) :
    WilsonDyadicSmallDefect C order :=
  ⟨base, fun k => ⟨exponent k,hPeriod k⟩, hBound⟩

end YangMills

#print axioms YangMills.wilsonDyadicRequestedIndex
#print axioms YangMills.wilsonDyadicRequestedIndex_add
#print axioms YangMills.wilsonDyadicRequestedIndex_strict
#print axioms YangMills.wilsonDyadicTwoPow_val
#print axioms YangMills.wilsonDyadicRequestedPeriod
#print axioms YM.RG.Supply.Wait.ready
#print axioms YangMills.actualFundedWilson_period_formula
#print axioms YangMills.constructed_with_dyadic_public_hierarchies
#print axioms YangMills.wilsonDyadicSmallDefect_of_period_and_bound
