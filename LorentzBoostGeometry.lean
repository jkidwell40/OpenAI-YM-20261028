import YM.Mink.Boost
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Stage 7, checkpoint 2: boost geometry for the mass-gap bridge

STATUS: CANDIDATE; NOT YET COMPILED with Lean 4.32.0.

This file proves only Lorentz geometry. It does not assert a spectral gap,
prove a countable null-set union, or discharge the Yang–Mills mass gap.

The same explicit rapidity works for timelike and lightlike momenta:
  r = log (delta / (E + P)),  E = time p,  P = ||spatial p||.
For a ray aligned with the spatial momentum, the transformed energy is
  (delta + (E^2 - P^2) / delta) / 2.
For p in the forward cone, p != 0, and E^2-P^2 < delta^2, it belongs to
  the open energy strip (0, delta).

The public spectral action is on dual momenta; we return g = dual(boost r),
so dual g is the desired boost (Lorentz.dual_involution).

No sorry / new axioms / additional dynamical assumptions.
-/

set_option autoImplicit false
noncomputable section

namespace YM.Mink
open Real Set
open scoped Topology InnerProductSpace

/-- Elementary rapidity calculation, valid also for null momentum. -/
private theorem log_boost_clock (E P delta : ℝ)
    (hdelta : 0 < delta) (hplus : 0 < E + P) :
    Real.cosh (Real.log (delta / (E + P))) * E +
        Real.sinh (Real.log (delta / (E + P))) * P =
      (delta + (E ^ 2 - P ^ 2) / delta) / 2 := by
  let q : ℝ := delta / (E + P)
  have hq : 0 < q := div_pos hdelta hplus
  have hqinv : q⁻¹ = (E + P) / delta := by
    dsimp [q]
    field_simp [ne_of_gt hplus, ne_of_gt hdelta]
  change Real.cosh (Real.log q) * E + Real.sinh (Real.log q) * P = _
  rw [Real.cosh_log hq, Real.sinh_log hq, hqinv]
  dsimp [q]
  field_simp [ne_of_gt hplus, ne_of_gt hdelta]
  <;> ring

/-- The explicit rapidity gives a strictly positive energy below delta.
This algebraic lemma has no Yang–Mills inputs. -/
theorem log_boost_clock_in_strip (E P delta : ℝ)
    (hE : 0 < E) (hP : 0 ≤ P) (hPE : P ≤ E)
    (hdelta : 0 < delta) (hm : E ^ 2 - P ^ 2 < delta ^ 2) :
    0 < Real.cosh (Real.log (delta / (E + P))) * E +
          Real.sinh (Real.log (delta / (E + P))) * P ∧
      Real.cosh (Real.log (delta / (E + P))) * E +
          Real.sinh (Real.log (delta / (E + P))) * P < delta := by
  have hplus : 0 < E + P := by linarith
  rw [log_boost_clock E P delta hdelta hplus]
  have hmass : 0 ≤ E ^ 2 - P ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hPE) (add_nonneg hE.le hP)]
  have hfrac : 0 ≤ (E ^ 2 - P ^ 2) / delta := div_nonneg hmass hdelta.le
  have hfrac_lt : (E ^ 2 - P ^ 2) / delta < delta := by
    apply (div_lt_iff₀ hdelta).2
    nlinarith [hm]
  constructor <;> linarith

/-- A unit spatial ray parallel to a momentum's spatial component.
The zero-spatial-momentum case uses an arbitrary coordinate ray. -/
theorem exists_aligned_ray (p : E4) :
    ∃ e : Ray, e.along p = ‖spatial p‖ := by
  classical
  by_cases hp : ‖spatial p‖ = 0
  · have hs : spatial p = 0 := norm_eq_zero.mp hp
    refine ⟨Ray.fromAxis 0, ?_⟩
    simp [Ray.along, hs, hp]
  · have hpPos : 0 < ‖spatial p‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hp)
    let e : Ray := ⟨(‖spatial p‖)⁻¹ • spatial p, by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpPos)]
      exact inv_mul_cancel₀ hp⟩
    refine ⟨e, ?_⟩
    change inner ℝ (spatial p) ((‖spatial p‖)⁻¹ • spatial p) = ‖spatial p‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hp]

/-- The energy gap strip is open in momentum space. -/
def energyStrip (delta : ℝ) : Set E4 :=
  {p | 0 < time p ∧ time p < delta}

/-- Forward cone momenta below the invariant-mass threshold, excluding zero. -/
def lowMassCone (delta : ℝ) : Set E4 :=
  {p | p ∈ cone ∧ p ≠ 0 ∧ m p < delta ^ 2}

theorem energyStrip_isOpen (delta : ℝ) : IsOpen (energyStrip delta) := by
  change IsOpen ({p : E4 | 0 < time p} ∩ {p : E4 | time p < delta})
  exact (isOpen_lt continuous_const clock_cont).inter
    (isOpen_lt clock_cont continuous_const)

/-- The same nonzero future-cone momentum can be boosted into the
forbidden energy strip whenever its invariant mass is small enough. -/
theorem exists_dual_boost_into_energyStrip (p : E4)
    (hp : p ∈ cone) (hp0 : p ≠ 0)
    {delta : ℝ} (hdelta : 0 < delta) (hsmall : m p < delta ^ 2) :
    ∃ g : Lorentz,
      Lorentz.act (Lorentz.dual g) p ∈ energyStrip delta := by
  obtain ⟨e, he⟩ := exists_aligned_ray p
  have htime : 0 ≤ time p := (cone_self p).mp hp |>.1
  have hPE : ‖spatial p‖ ≤ time p := hp
  have hE : 0 < time p := by
    by_contra hh
    have ht0 : time p = 0 := le_antisymm (le_of_not_gt hh) htime
    have hnorm : ‖spatial p‖ = 0 := by
      apply le_antisymm
      · simpa only [ht0] using hPE
      · exact norm_nonneg _
    have hs0 : spatial p = 0 := norm_eq_zero.mp hnorm
    apply hp0
    exact ext_by (by simpa using hs0) (by simpa using ht0)
  have hP : 0 ≤ ‖spatial p‖ := norm_nonneg _
  let r : ℝ := Real.log (delta / (time p + ‖spatial p‖))
  let g : Lorentz := Lorentz.dual (e.boost r)
  have hclock : time (Lorentz.act (Lorentz.dual g) p) =
      Real.cosh r * time p + Real.sinh r * ‖spatial p‖ := by
    dsimp only [g]
    rw [Lorentz.dual_involution, Ray.boost_at, Ray.newClock, he]
  have hs := log_boost_clock_in_strip (time p) (‖spatial p‖) delta
    hE hP hPE hdelta (by simpa only [m] using hsmall)
  refine ⟨g, ?_⟩
  change 0 < time (Lorentz.act (Lorentz.dual g) p) ∧
      time (Lorentz.act (Lorentz.dual g) p) < delta
  rw [hclock]
  exact hs

/-- Set-theoretic coverage by *open* dual-boost preimages of the strip.
This is NOT used as an unjustified uncountable union of null sets: the
next spectral step must use supports or a countable subcover. -/
theorem lowMassCone_covered (delta : ℝ) (hdelta : 0 < delta) :
    lowMassCone delta ⊆
      ⋃ g : Lorentz, (Lorentz.act (Lorentz.dual g)) ⁻¹' energyStrip delta := by
  intro p hp
  change p ∈ cone ∧ p ≠ 0 ∧ m p < delta ^ 2 at hp
  obtain ⟨g, hg⟩ := exists_dual_boost_into_energyStrip p hp.1 hp.2.1 hdelta hp.2.2
  exact Set.mem_iUnion.mpr ⟨g, hg⟩

/-- Each set in the covering is an open neighborhood. -/
theorem energyStrip_preimage_isOpen (delta : ℝ) (g : Lorentz) :
    IsOpen ((Lorentz.act (Lorentz.dual g)) ⁻¹' energyStrip delta) :=
  (energyStrip_isOpen delta).preimage (Lorentz.act (Lorentz.dual g)).continuous

end YM.Mink

#check @YM.Mink.log_boost_clock_in_strip
#check @YM.Mink.exists_aligned_ray
#check @YM.Mink.exists_dual_boost_into_energyStrip
#check @YM.Mink.lowMassCone_covered
#check @YM.Mink.energyStrip_preimage_isOpen
#print axioms YM.Mink.log_boost_clock_in_strip
#print axioms YM.Mink.exists_aligned_ray
#print axioms YM.Mink.exists_dual_boost_into_energyStrip
#print axioms YM.Mink.lowMassCone_covered
#print axioms YM.Mink.energyStrip_preimage_isOpen
