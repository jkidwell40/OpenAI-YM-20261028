import WilsonTransferAllDirections

/-!
# Stage 8.8A — Conditional physical-scale spectral estimate

COMPILATION CANDIDATE, following Stage 8.7F (324 verified axiom reports).
Source checkpoint dad64a251ca7b4a4452180a5b94042b0ceab8239.

Turn the actual defect-to-spectrum result into an explicit sufficient
defect threshold for a chosen physical energy m. Use the PUBLIC Wilson
family's mesh and lattice side, not a free rescaling of the operator.

No estimate of the defect is supplied here. The hypothesis on the
defect is the remaining analytic challenge, and the continuum bridge
is still separate.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Matrix.Norms.Frobenius

/-- Sufficient defect threshold for a desired physical energy m and
physical side length t. -/
def transferPhysicalDefectThreshold (m t : ℝ) : ℝ :=
  8 * Real.log (1 + Real.exp (-m * t))

/-- Exact conversion from the defect threshold to the exponential bound. -/
theorem transferPhysicalDefectThreshold_exp_le (D m t : ℝ)
    (hD : D ≤ transferPhysicalDefectThreshold m t) :
    Real.exp (D / 8) - 1 ≤ Real.exp (-m * t) := by
  have hlog : D / 8 ≤ Real.log (1 + Real.exp (-m * t)) := by
    unfold transferPhysicalDefectThreshold at hD
    linarith
  have hpos : 0 < 1 + Real.exp (-m * t) := by positivity
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hpos] at he
  linarith

/-- Remove the positive integer power in the finite-volume spectral
ratio bound: the time step is the stated lattice mesh a. -/
theorem transferRatio_le_exp_of_physicalDefect (l : ℕ+) (r D m a : ℝ)
    (hp : r ^ l.val ≤ Real.exp (D / 8) - 1)
    (hD : D ≤ transferPhysicalDefectThreshold m ((l.val : ℝ) * a)) :
    r ≤ Real.exp (-m * a) := by
  have heq : (Real.exp (-m * a)) ^ l.val =
      Real.exp (-m * ((l.val : ℝ) * a)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hpow : r ^ l.val ≤ (Real.exp (-m * a)) ^ l.val :=
    hp.trans ((transferPhysicalDefectThreshold_exp_le D m
      ((l.val : ℝ) * a) hD).trans_eq heq.symm)
  by_contra! h
  exact (not_lt_of_ge hpow)
    (pow_lt_pow_left₀ h (Real.exp_pos _).le (Nat.ne_of_gt l.pos))

/-- The public lattice spacing is strictly positive. -/
theorem wilsonTransferPublicMesh_pos {g : GaugeGroup} (C : WilsonFamily g)
    (N : ℕ) : 0 < C.mesh N := by
  unfold WilsonFamily.mesh
  exact inv_pos.mpr (by exact_mod_cast (C.denominator N).pos)

/-- On the public discrete torus, mesh times side in lattice steps is
exactly the public physical period. -/
theorem wilsonTransferPublicSide_mul_mesh {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) :
    ((C.period p * C.denominator N).val : ℝ) * C.mesh N =
      ((C.period p).val : ℝ) := by
  have hd : ((C.denominator N).val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (C.denominator N).pos)
  change (↑((C.period p).val * (C.denominator N).val) : ℝ) *
      ((C.denominator N).val : ℝ)⁻¹ = ((C.period p).val : ℝ)
  rw [Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hd, mul_one]

/-- Iterating a ratio bounded by exp(-m*a) decays at physical time n*a. -/
theorem transferRatio_pow_le_physical_exp (r m a : ℝ)
    (hr : 0 ≤ r) (h : r ≤ Real.exp (-m * a)) (n : ℕ) :
    r ^ n ≤ Real.exp (-m * ((n : ℝ) * a)) := by
  calc
    _ ≤ (Real.exp (-m * a)) ^ n := pow_le_pow_left₀ hr h n
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- Conditional finite-lattice energy scale for the concrete Wilson
transfer operator of the public family. Every competing eigenmode has
a ratio strictly below one and a uniform-in-n physical-time bound.
The required defect smallness at the SAME bare coupling is explicit. -/
theorem wilsonTransferOperator_public_physicalDecay_of_defect {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (m : ℝ) (hm : 0 < m)
    (hβ : 0 ≤ C.beta N p)
    (hD : wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m ((C.period p).val : ℝ)) :
    ∃ (ι : Type)
      (b : HilbertBasis ι ℂ
        (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
      (a : ι → ℝ) (i : ι),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
        (b j) = (a j : ℂ) • b j) ∧
      0 < a i ∧ (∀ j, a j ≤ a i) ∧
      (∀ j, j ≠ i → a j / a i ≤ Real.exp (-m * C.mesh N)) ∧
      (∀ j, j ≠ i → a j / a i < 1) ∧
      (∀ j, j ≠ i → ∀ n : ℕ,
        (a j / a i)^n ≤ Real.exp (-m * ((n : ℝ) * C.mesh N))) := by
  let l : ℕ+ := C.period p * C.denominator N
  obtain ⟨ι,b,a,i,hn,he,hi,hmax,hb⟩ :=
    wilsonTransferOperator_cube_defect_bound_of_beta_nonneg C N p l hβ
  have hD' : wilsonDefect C N p l ≤
      transferPhysicalDefectThreshold m ((l.val : ℝ) * C.mesh N) := by
    change wilsonDefect C N p (C.period p * C.denominator N) ≤ _
    change _ ≤ transferPhysicalDefectThreshold m
      (((C.period p * C.denominator N).val : ℝ) * C.mesh N)
    rw [wilsonTransferPublicSide_mul_mesh C N p]
    exact hD
  have hratio (j : ι) (hj : j ≠ i) :
      a j / a i ≤ Real.exp (-m * C.mesh N) :=
    transferRatio_le_exp_of_physicalDefect l (a j / a i)
      (wilsonDefect C N p l) m (C.mesh N) (hb j hj) hD'
  have hstrict : Real.exp (-m * C.mesh N) < 1 := by
    calc
      _ < Real.exp 0 := Real.exp_lt_exp.mpr
        (mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (wilsonTransferPublicMesh_pos C N))
      _ = _ := Real.exp_zero
  refine ⟨ι,b,a,i,hn,he,hi,hmax,hratio,?_,?_⟩
  · intro j hj
    exact (hratio j hj).trans_lt hstrict
  · intro j hj n
    exact transferRatio_pow_le_physical_exp (a j / a i) m (C.mesh N)
      (div_nonneg (hn j) hi.le) (hratio j hj) n

end YangMills

#print axioms YangMills.transferPhysicalDefectThreshold
#print axioms YangMills.transferPhysicalDefectThreshold_exp_le
#print axioms YangMills.transferRatio_le_exp_of_physicalDefect
#print axioms YangMills.wilsonTransferPublicMesh_pos
#print axioms YangMills.wilsonTransferPublicSide_mul_mesh
#print axioms YangMills.transferRatio_pow_le_physical_exp
#print axioms YangMills.wilsonTransferOperator_public_physicalDecay_of_defect
