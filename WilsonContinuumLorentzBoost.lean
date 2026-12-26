import WilsonContinuumLorentzCovariance

/-!
# Stage 9B — Close the pointwise Lorentz boost geometry

COMPILATION CANDIDATE after verified Stage 9A:
1fee94df40d0788f6e5cd1fb8186435047c52f97 (431 audits).

Construct the actual public ProperLorentz transformations using two
future-preserving Lorentz reflections. Each reflection is an involution,
preserves the Minkowski square and forward cone, and has determinant
independent of its nonzero timelike axis (rank-one determinant identity).
Their product has determinant one.

For Q(p)>0, reflect p to the rest momentum sqrt(Q(p)) e_t.
For Q(p)=0, reflect p to a small positive multiple of spatial parity(p).
The sum of initial and target momenta is future timelike in both cases.
A final reflection about e_t leaves the time component unchanged and
makes the full map proper. This includes the nonzero lightlike case.

The conclusion discharges the last geometric premise of Stage 9A,
not the analytic spectral realization or uniform weak-coupling seed.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 9000000

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped Topology BigOperators InnerProductSpace

/-! ## The real Minkowski bilinear form in the public coordinates -/

theorem continuumMinkowski_inner_split (x y : Spacetime) :
    inner ℝ x (continuumParity y) =
      time x * time y - inner ℝ (spatial x) (spatial y) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
  change (∑ i : SpaceAxis, continuumParity y i.castSucc * x i.castSucc) +
      continuumParity y timeAxis * x timeAxis =
    time x * time y - ∑ i : SpaceAxis, spatial y i * spatial x i
  have hs : (∑ i : SpaceAxis, continuumParity y i.castSucc * x i.castSucc) =
      -(∑ i : SpaceAxis, spatial y i * spatial x i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [continuumParity_apply, if_neg (Fin.castSucc_ne_last i)]
    change -y i.castSucc * x i.castSucc = -(y i.castSucc * x i.castSucc)
    ring
  rw [hs, continuumParity_apply, if_pos rfl]
  unfold time
  ring

theorem continuumMinkowski_add (x y : Spacetime) :
    minkowskiSquare (x+y) =
      minkowskiSquare x + minkowskiSquare y + 2 * inner ℝ x (continuumParity y) := by
  simp only [← continuumParity_quadratic, map_add, inner_add_left, inner_add_right]
  rw [continuumParity_inner_comm y x]
  ring

theorem continuumMinkowski_smul (a : ℝ) (x : Spacetime) :
    minkowskiSquare (a • x) = a^2 * minkowskiSquare x := by
  simp only [← continuumParity_quadratic, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem continuumTime_add (x y : Spacetime) : time (x+y) = time x + time y := rfl

theorem continuumTime_sub (x y : Spacetime) : time (x-y) = time x - time y := rfl

theorem continuumTime_smul (a : ℝ) (x : Spacetime) : time (a • x) = a * time x := rfl

theorem continuumSpatial_smul (a : ℝ) (x : Spacetime) :
    spatial (a • x) = a • spatial x := by
  ext i
  rfl

theorem continuumCone_square_nonneg (x : Spacetime) (hx : x ∈ forwardCone) :
    0 ≤ minkowskiSquare x := by
  change ‖spatial x‖ ≤ time x at hx
  unfold minkowskiSquare
  linarith only [pow_le_pow_left₀ (norm_nonneg (spatial x)) hx 2]

theorem continuumTimelike_norm_lt (v : Spacetime)
    (hvq : 0 < minkowskiSquare v) (hvt : 0 < time v) : ‖spatial v‖ < time v := by
  by_contra! hn
  have h := pow_le_pow_left₀ hvt.le hn 2
  unfold minkowskiSquare at hvq
  linarith only [h,hvq]

/-- A future timelike vector tests the time orientation of every
nonspacelike vector by the Minkowski pairing, including zero. -/
theorem continuumCone_iff_timelike_pair (v x : Spacetime)
    (hvq : 0 < minkowskiSquare v) (hvt : 0 < time v) :
    x ∈ forwardCone ↔
      0 ≤ minkowskiSquare x ∧ 0 ≤ inner ℝ x (continuumParity v) := by
  have hv := continuumTimelike_norm_lt v hvq hvt
  constructor
  · intro hx
    refine ⟨continuumCone_square_nonneg x hx, ?_⟩
    change ‖spatial x‖ ≤ time x at hx
    have ht : 0 ≤ time x := (norm_nonneg _).trans hx
    have h₁ := real_inner_le_norm (spatial x) (spatial v)
    have h₂ := mul_le_mul hx hv.le (norm_nonneg (spatial v)) ht
    rw [continuumMinkowski_inner_split]
    linarith only [h₁,h₂]
  · rintro ⟨hQ,hB⟩
    by_cases ht : 0 ≤ time x
    · change ‖spatial x‖ ≤ time x
      by_contra! hn
      have h := pow_lt_pow_left₀ hn ht (by decide : (2:ℕ) ≠ 0)
      unfold minkowskiSquare at hQ
      linarith only [h,hQ]
    · have ht' : time x < 0 := lt_of_not_ge ht
      have hs : ‖spatial x‖ ≤ -time x := by
        by_contra! hn
        have h := pow_lt_pow_left₀ hn (neg_nonneg.mpr ht'.le) (by decide : (2:ℕ) ≠ 0)
        unfold minkowskiSquare at hQ
        nlinarith only [h,hQ]
      have hprod : ‖spatial x‖ * ‖spatial v‖ < (-time x) * time v :=
        calc
          _ ≤ (-time x) * ‖spatial v‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
          _ < _ := mul_lt_mul_of_pos_left hv (neg_pos.mpr ht')
      have hinner := neg_le_of_abs_le (abs_real_inner_le_norm (spatial x) (spatial v))
      rw [continuumMinkowski_inner_split] at hB
      exfalso
      linarith only [hprod,hinner,hB]

/-! ## Construct actual Lorentz reflections -/

/-- The rank-one functional used to define the reflection. -/
def continuumReflectionFunctional (v : Spacetime) : Spacetime →ₗ[ℝ] ℝ where
  toFun := fun x => (2 / minkowskiSquare v) * inner ℝ x (continuumParity v)
  map_add' := by
    intro x y
    change (2 / minkowskiSquare v) * inner ℝ (x+y) (continuumParity v) =
      (2 / minkowskiSquare v) * inner ℝ x (continuumParity v) +
        (2 / minkowskiSquare v) * inner ℝ y (continuumParity v)
    rw [inner_add_left, mul_add]
  map_smul' := by
    intro a x
    change (2 / minkowskiSquare v) * inner ℝ (a • x) (continuumParity v) =
      a * ((2 / minkowskiSquare v) * inner ℝ x (continuumParity v))
    rw [real_inner_smul_left]
    ring

def continuumReflectionLine (v : Spacetime) : ℝ →ₗ[ℝ] Spacetime :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v

/-- Reflection about the timelike line of v. It fixes v and negates
its Minkowski-orthogonal subspace. Two such reflections form a proper
Lorentz transformation; no determinant assertion is made by definition. -/
def continuumReflection (v : Spacetime) : Spacetime →L[ℝ] Spacetime :=
  ((continuumReflectionLine v).comp (continuumReflectionFunctional v) -
    LinearMap.id).toContinuousLinearMap

theorem continuumReflection_apply (v x : Spacetime) :
    continuumReflection v x =
      ((2 / minkowskiSquare v) * inner ℝ x (continuumParity v)) • v - x := rfl

theorem continuumReflection_pair (v x : Spacetime) (hq : minkowskiSquare v ≠ 0) :
    inner ℝ (continuumReflection v x) (continuumParity v) =
      inner ℝ x (continuumParity v) := by
  rw [continuumReflection_apply, inner_sub_left, real_inner_smul_left,
    continuumParity_quadratic]
  field_simp [hq] <;> ring

theorem continuumReflection_involution (v x : Spacetime) (hq : minkowskiSquare v ≠ 0) :
    continuumReflection v (continuumReflection v x) = x := by
  rw [continuumReflection_apply v (continuumReflection v x),
    continuumReflection_pair v x hq, continuumReflection_apply v x]
  abel

theorem continuumReflection_square (v x : Spacetime) (hq : minkowskiSquare v ≠ 0) :
    minkowskiSquare (continuumReflection v x) = minkowskiSquare x := by
  rw [← continuumParity_quadratic (continuumReflection v x), continuumReflection_apply]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [continuumParity_inner_comm v x, continuumParity_quadratic v,
    continuumParity_quadratic x]
  field_simp [hq] <;> ring

theorem continuumReflection_cone (v x : Spacetime)
    (hq : 0 < minkowskiSquare v) (ht : 0 < time v) :
    continuumReflection v x ∈ forwardCone ↔ x ∈ forwardCone := by
  rw [continuumCone_iff_timelike_pair v (continuumReflection v x) hq ht,
    continuumCone_iff_timelike_pair v x hq ht,
    continuumReflection_square v x hq.ne', continuumReflection_pair v x hq.ne']

def continuumReflectionUnit (v : Spacetime) (hq : minkowskiSquare v ≠ 0) :
    (Spacetime →L[ℝ] Spacetime)ˣ :=
  ⟨continuumReflection v, continuumReflection v,
    ContinuousLinearMap.ext fun x => continuumReflection_involution v x hq,
    ContinuousLinearMap.ext fun x => continuumReflection_involution v x hq⟩

/-- The one-dimensional reverse rank-one product is exactly twice the
identity. This is the only quantity needed in the determinant lemma. -/
theorem continuumReflection_reverse_rankOne (v : Spacetime) (hq : minkowskiSquare v ≠ 0) :
    (continuumReflectionFunctional v).comp (continuumReflectionLine v) =
      (2 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
  apply LinearMap.ext
  intro a
  change (2 / minkowskiSquare v) * inner ℝ (a • v) (continuumParity v) = 2*a
  rw [real_inner_smul_left, continuumParity_quadratic]
  field_simp [hq] <;> ring

/-- Rectangular determinant lemma, using a genuine one-dimensional
basis on the scalar factor and an arbitrary basis on spacetime. -/
theorem continuumReflection_det (v : Spacetime) (hq : minkowskiSquare v ≠ 0) :
    LinearMap.det (continuumReflection v).toLinearMap =
      (-1 : ℝ) ^ Module.finrank ℝ Spacetime * (-1) := by
  classical
  let b := Module.finBasis ℝ Spacetime
  let e := Module.Basis.singleton Unit ℝ
  let U := continuumReflectionLine v
  let V := continuumReflectionFunctional v
  have hdet : LinearMap.det ((LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) - U.comp V) =
      LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) - V.comp U) := by
    rw [← LinearMap.det_toMatrix b, ← LinearMap.det_toMatrix e]
    simp only [map_sub, LinearMap.toMatrix_id, LinearMap.toMatrix_comp b e b,
      LinearMap.toMatrix_comp e b e]
    exact Matrix.det_one_sub_mul_comm _ _
  have hz : (LinearMap.id : ℝ →ₗ[ℝ] ℝ) - V.comp U =
      (-1 : ℝ) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
    rw [continuumReflection_reverse_rankOne v hq]
    apply LinearMap.ext
    intro a
    change a - 2*a = -1*a
    ring
  have hsmall : LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) - V.comp U) = -1 := by
    rw [hz, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_self, pow_one]
  rw [hsmall] at hdet
  change LinearMap.det (U.comp V - LinearMap.id) = _
  have hneg : U.comp V - LinearMap.id =
      (-1 : ℝ) • ((LinearMap.id : Spacetime →ₗ[ℝ] Spacetime) - U.comp V) := by
    rw [neg_one_smul, neg_sub]
  rw [hneg, LinearMap.det_smul, hdet]

/-- Product of two future timelike line reflections, with determinant
one derived from equal determinants and the involution property. -/
def continuumReflectionProduct (v w : Spacetime)
    (hvq : 0 < minkowskiSquare v) (hvt : 0 < time v)
    (hwq : 0 < minkowskiSquare w) (hwt : 0 < time w) : ProperLorentz := by
  refine ⟨continuumReflectionUnit w hwq.ne' * continuumReflectionUnit v hvq.ne', ?_, ?_, ?_⟩
  · change LinearMap.det ((continuumReflection w).toLinearMap *
      (continuumReflection v).toLinearMap) = 1
    have heq : LinearMap.det (continuumReflection w).toLinearMap =
        LinearMap.det (continuumReflection v).toLinearMap :=
      (continuumReflection_det w hwq.ne').trans (continuumReflection_det v hvq.ne').symm
    have hi : (continuumReflection v).toLinearMap * (continuumReflection v).toLinearMap = 1 := by
      apply LinearMap.ext
      intro x
      exact continuumReflection_involution v x hvq.ne'
    rw [map_mul, heq, ← map_mul, hi, map_one]
  · intro x
    change minkowskiSquare (continuumReflection w (continuumReflection v x)) = minkowskiSquare x
    rw [continuumReflection_square w _ hwq.ne', continuumReflection_square v _ hvq.ne']
  · intro x
    change continuumReflection w (continuumReflection v x) ∈ forwardCone ↔ x ∈ forwardCone
    rw [continuumReflection_cone w _ hwq hwt, continuumReflection_cone v _ hvq hvt]

/-! ## Choose the actual boost targets -/

def continuumTimeUnitVector : Spacetime :=
  WithLp.toLp 2 (fun i => if i = timeAxis then (1 : ℝ) else 0)

theorem continuumTimeUnitVector_time : time continuumTimeUnitVector = 1 := by
  change (if timeAxis = timeAxis then (1 : ℝ) else 0) = 1
  simp

theorem continuumTimeUnitVector_spatial : spatial continuumTimeUnitVector = 0 := by
  ext i
  change (if i.castSucc = timeAxis then (1:ℝ) else 0) = 0
  rw [if_neg (Fin.castSucc_ne_last i)]

theorem continuumTimeUnitVector_square : minkowskiSquare continuumTimeUnitVector = 1 := by
  simp [minkowskiSquare, continuumTimeUnitVector_time, continuumTimeUnitVector_spatial]

theorem continuumTimeReflection_time (x : Spacetime) :
    time (continuumReflection continuumTimeUnitVector x) = time x := by
  rw [continuumReflection_apply, continuumTime_sub, continuumTime_smul,
    continuumTimeUnitVector_time, continuumTimeUnitVector_square, continuumMinkowski_inner_split,
    continuumTimeUnitVector_time, continuumTimeUnitVector_spatial, inner_zero_right]
  ring

/-- Equal-square momenta whose sum is timelike can be interchanged by
the reflection about that sum. -/
theorem continuumReflection_sum_map (p q : Spacetime)
    (hq : minkowskiSquare p = minkowskiSquare q)
    (hs : minkowskiSquare (p+q) ≠ 0) : continuumReflection (p+q) p = q := by
  have hb : inner ℝ p (continuumParity (p+q)) =
      minkowskiSquare p + inner ℝ p (continuumParity q) := by
    rw [map_add, inner_add_right, continuumParity_quadratic]
  have hcoef : (2 / minkowskiSquare (p+q)) * inner ℝ p (continuumParity (p+q)) = 1 := by
    rw [hb]
    field_simp [hs]
    rw [continuumMinkowski_add, ← hq]
    ring
  rw [continuumReflection_apply, hcoef, one_smul]
  abel

/-- A second reflection about the time unit vector makes the boost
proper and keeps the target time coordinate. -/
theorem continuumBoost_equal_square (p q : Spacetime)
    (hQ : minkowskiSquare p = minkowskiSquare q)
    (hSq : 0 < minkowskiSquare (p+q)) (hSt : 0 < time (p+q)) :
    ∃ A : ProperLorentz, time (A.val.val p) = time q := by
  let A := continuumReflectionProduct (p+q) continuumTimeUnitVector hSq hSt
    (by rw [continuumTimeUnitVector_square]; norm_num)
    (by rw [continuumTimeUnitVector_time]; norm_num)
  refine ⟨A, ?_⟩
  change time (continuumReflection continuumTimeUnitVector (continuumReflection (p+q) p)) = _
  rw [continuumTimeReflection_time, continuumReflection_sum_map p q hQ hSq.ne']

/-- Pointwise proper boost existence for every nonzero future momentum
whose invariant square is below δ². Includes both timelike and
lightlike momenta. -/
theorem continuumLowMass_pointwiseBoost (δ : ℝ) (hδ : 0 < δ)
    (p : Spacetime) (hp : p ∈ forwardCone) (ht : 0 < time p)
    (hm : minkowskiSquare p < δ^2) :
    ∃ A : ProperLorentz, 0 < time (A.val.val p) ∧ time (A.val.val p) < δ := by
  have hQ := continuumCone_square_nonneg p hp
  by_cases hpos : 0 < minkowskiSquare p
  · let r := Real.sqrt (minkowskiSquare p)
    let q := r • continuumTimeUnitVector
    have hr : 0 < r := Real.sqrt_pos.2 hpos
    have hsq : r^2 = minkowskiSquare p := Real.sq_sqrt hQ
    have hrd : r < δ := by
      by_contra! hn
      have h := pow_le_pow_left₀ hδ.le hn 2
      linarith only [h,hsq,hm]
    have hqt : time q = r := by
      dsimp only [q]
      rw [continuumTime_smul, continuumTimeUnitVector_time, mul_one]
    have hqq : minkowskiSquare q = minkowskiSquare p := by
      dsimp only [q]
      rw [continuumMinkowski_smul, continuumTimeUnitVector_square, mul_one, hsq]
    have hpair : 0 < inner ℝ p (continuumParity q) := by
      rw [continuumMinkowski_inner_split, hqt]
      have hsp : spatial q = 0 := by
        dsimp only [q]
        rw [continuumSpatial_smul, continuumTimeUnitVector_spatial, smul_zero]
      rw [hsp, inner_zero_right, sub_zero]
      exact mul_pos ht hr
    have hsum : 0 < minkowskiSquare (p+q) := by
      rw [continuumMinkowski_add,hqq]
      linarith only [hpos,hpair]
    have hst : 0 < time (p+q) := by
      rw [continuumTime_add,hqt]
      exact add_pos ht hr
    obtain ⟨A,hA⟩ := continuumBoost_equal_square p q hqq.symm hsum hst
    rw [hqt] at hA
    refine ⟨A, ?_, ?_⟩ <;> linarith only [hA,hr,hrd]
  · have hzero : minkowskiSquare p = 0 := le_antisymm (not_lt.mp hpos) hQ
    let a := δ / (2*time p)
    let q := a • continuumParity p
    have ha : 0 < a := div_pos hδ (mul_pos (by norm_num) ht)
    have hap : a*time p = δ/2 := by
      dsimp only [a]
      field_simp [ht.ne'] <;> ring
    have hqt : time q = δ/2 := by
      dsimp only [q]
      rw [continuumTime_smul, continuumParity_time, hap]
    have hqq : minkowskiSquare q = 0 := by
      dsimp only [q]
      rw [continuumMinkowski_smul, continuumParity_square, hzero, mul_zero]
    have hpne : p ≠ 0 := by
      intro h
      subst p
      simp [time] at ht
    have hpair : 0 < inner ℝ p (continuumParity q) := by
      dsimp only [q]
      rw [map_smul, continuumParity_involution, real_inner_smul_right]
      exact mul_pos ha (real_inner_self_pos.mpr hpne)
    have hsum : 0 < minkowskiSquare (p+q) := by
      rw [continuumMinkowski_add,hzero,hqq]
      linarith only [hpair]
    have hst : 0 < time (p+q) := by
      rw [continuumTime_add,hqt]
      linarith only [ht,hδ]
    obtain ⟨A,hA⟩ := continuumBoost_equal_square p q (hzero.trans hqq.symm) hsum hst
    rw [hqt] at hA
    refine ⟨A, ?_, ?_⟩ <;> linarith only [hA,hδ]

/-- Fully discharged geometric boost cover of Stage 9. -/
theorem continuumLowMassBoostCover_holds (δ : ℝ) (hδ : 0 < δ) :
    ContinuumLowMassBoostCover δ :=
  continuumLowMassBoostCover_of_pointwise δ (continuumLowMass_pointwiseBoost δ hδ)

/-- The continuum theorem after closing the Lorentz spectral and
geometric hypotheses. Only existing lattice seed, eventual nonnegative
coupling, and dense actual spectral realization remain as extra premises. -/
theorem continuumMassGap_of_oneScale_realization_geometric
    {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) (hP : T.Properties order)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k))
    (hR : ContinuumSpectralRealization T order) : T.HasMassGap :=
  continuumMassGap_of_oneScale_realization_pointwiseBoost T order hP hH hβ hR
    continuumLowMass_pointwiseBoost

end YangMills

#print axioms YangMills.continuumMinkowski_inner_split
#print axioms YangMills.continuumMinkowski_add
#print axioms YangMills.continuumMinkowski_smul
#print axioms YangMills.continuumTime_add
#print axioms YangMills.continuumTime_sub
#print axioms YangMills.continuumTime_smul
#print axioms YangMills.continuumSpatial_smul
#print axioms YangMills.continuumCone_square_nonneg
#print axioms YangMills.continuumTimelike_norm_lt
#print axioms YangMills.continuumCone_iff_timelike_pair
#print axioms YangMills.continuumReflectionFunctional
#print axioms YangMills.continuumReflectionLine
#print axioms YangMills.continuumReflection
#print axioms YangMills.continuumReflection_apply
#print axioms YangMills.continuumReflection_pair
#print axioms YangMills.continuumReflection_involution
#print axioms YangMills.continuumReflection_square
#print axioms YangMills.continuumReflection_cone
#print axioms YangMills.continuumReflectionUnit
#print axioms YangMills.continuumReflection_reverse_rankOne
#print axioms YangMills.continuumReflection_det
#print axioms YangMills.continuumReflectionProduct
#print axioms YangMills.continuumTimeUnitVector
#print axioms YangMills.continuumTimeUnitVector_time
#print axioms YangMills.continuumTimeUnitVector_spatial
#print axioms YangMills.continuumTimeUnitVector_square
#print axioms YangMills.continuumTimeReflection_time
#print axioms YangMills.continuumReflection_sum_map
#print axioms YangMills.continuumBoost_equal_square
#print axioms YangMills.continuumLowMass_pointwiseBoost
#print axioms YangMills.continuumLowMassBoostCover_holds
#print axioms YangMills.continuumMassGap_of_oneScale_realization_geometric
