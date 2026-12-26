import WilsonTransferPhysicalScale

/-!
# Stage 8.8B — Quadratic improvement of one-direction Wilson defects

COMPILATION CANDIDATE following Stage 8.8A (331 audited declarations),
commit aff1d84fa1866ff899b10b79517f8c7829d56636.

The algebra is a log-defect version of the directional purity-squaring
step used in the finite-volume purity-bootstrap literature. We use the
existing actual Wilson trace moments and permit an arbitrary zero
eigenspace. The bound is intentionally conservative:
  psi(D_a s) <= 8*psi(s)^2 if psi(s) <= 1/2.
No smallness assumption at the weak-coupling base scale is asserted.
The four-axis bootstrap and the quantitative base-scale estimate are
distinct further steps.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 7000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Matrix.Norms.Frobenius

/-- The logarithmic second difference of two positive trace moments. -/
def transferLogDefect (S Q : ℝ) : ℝ := 2 * Real.log S - Real.log Q

theorem transferLogDefect_exp (S Q : ℝ) (hS : 0 < S) (hQ : 0 < Q) :
    Real.exp (transferLogDefect S Q) = S^2 / Q := by
  have h : transferLogDefect S Q = Real.log (S^2 / Q) := by
    rw [transferLogDefect, Real.log_div (pow_ne_zero 2 hS.ne') hQ.ne',
      Real.log_pow] <;> norm_num
  rw [h, Real.exp_log (div_pos (pow_pos hS 2) hQ)]

/-- The squared excited tail is bounded by the square of its total.
No finite-rank or countability premise is necessary. -/
theorem transferExcitedSquare_le {ι : Type*} (x : ι → ℝ) (S Q : ℝ)
    (hn : ∀ j, 0 ≤ x j) (hx : HasSum x S)
    (hy : HasSum (fun j => x j ^ 2) Q) (i : ι) :
    Q - x i ^ 2 ≤ (S - x i)^2 := by
  classical
  let y : ι → ℝ := fun j => if j = i then 0 else x j
  have hyn (j : ι) : 0 ≤ y j := by
    by_cases h : j = i <;> simp [y, h, hn j]
  have hsingle : HasSum (fun j : ι => if j = i then x i else 0) (x i) := by
    simpa [eq_comm] using (hasSum_ite_eq i (x i))
  have hsingle2 : HasSum (fun j : ι => if j = i then x i ^ 2 else 0) (x i ^ 2) := by
    simpa [eq_comm] using (hasSum_ite_eq i (x i ^ 2))
  have hfun : y = (fun j : ι => x j - (if j = i then x i else 0)) := by
    funext j
    by_cases h : j = i <;> simp [y, h]
  have hfun2 : (fun j : ι => y j ^ 2) =
      (fun j : ι => x j ^ 2 - (if j = i then x i ^ 2 else 0)) := by
    funext j
    by_cases h : j = i <;> simp [y, h]
  have hY : HasSum y (S - x i) := by
    rw [hfun]
    exact hx.sub hsingle
  have hY2 : HasSum (fun j => y j ^ 2) (Q - x i ^ 2) := by
    rw [hfun2]
    exact hy.sub hsingle2
  have hle : Q - x i ^ 2 ≤ (S - x i) * (S - x i) := by
    apply hasSum_le _ hY2 (hY.mul_left (S - x i))
    intro j
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (le_hasSum hY j (fun k _ => hyn k)) (hyn j)
  simpa only [pow_two] using hle

/-- For the same nonnegative operator, the next logarithmic trace defect
is bounded by twice the square of the old trace-ratio excess. -/
theorem transferLogDefect_square_improvement {ι : Type*}
    (x : ι → ℝ) (S Q R : ℝ) (hn : ∀ j, 0 ≤ x j)
    (hx : HasSum x S) (hy : HasSum (fun j => x j ^ 2) Q)
    (hz : HasSum (fun j => x j ^ 4) R) (i : ι)
    (hi : 0 < x i) (hmax : ∀ j, x j ≤ x i) :
    0 ≤ transferLogDefect S Q ∧
    transferLogDefect Q R ≤ 2 * (Real.exp (transferLogDefect S Q) - 1)^2 := by
  obtain ⟨hS,hQ,hRatio,hTail,_⟩ :=
    transferTraceRatio_bound x S Q hn hx hy i hi hmax
  have hfour : x i ^ 4 ≤ R :=
    le_hasSum hz i (fun j _ => pow_nonneg (hn j) 4)
  have hR : 0 < R := (pow_pos hi 4).trans_le hfour
  have hlogR := Real.log_le_log (pow_pos hi 4) hfour
  rw [Real.log_pow] at hlogR
  have hlogQ : Real.log (Q / x i ^ 2) =
      Real.log Q - 2 * Real.log (x i) := by
    rw [Real.log_div hQ.ne' (pow_ne_zero 2 hi.ne'), Real.log_pow] <;> norm_num
  have hlogBound := Real.log_le_sub_one_of_pos (div_pos hQ (pow_pos hi 2))
  have hA : transferLogDefect Q R ≤ 2 * (Q / x i ^ 2 - 1) := by
    rw [transferLogDefect]
    rw [hlogQ] at hlogBound
    norm_num at hlogR
    linarith
  have hB : Q / x i ^ 2 - 1 ≤ (S / x i - 1)^2 := by
    calc
      _ = (Q - x i ^ 2) / x i ^ 2 := by
        rw [sub_div, div_self (pow_ne_zero 2 hi.ne')]
      _ ≤ (S - x i)^2 / x i ^ 2 :=
        div_le_div_of_nonneg_right (transferExcitedSquare_le x S Q hn hx hy i)
          (sq_nonneg _)
      _ = _ := by
        rw [← div_pow, sub_div, div_self hi.ne']
  have hnonneg : 0 ≤ S / x i - 1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hi).mpr (by
      simpa only [one_mul] using le_hasSum hx i (fun j _ => hn j))
  have hC : (S / x i - 1)^2 ≤ (S^2 / Q - 1)^2 :=
    pow_le_pow_left₀ hnonneg hTail 2
  have hExp := transferLogDefect_exp S Q hS hQ
  constructor
  · apply Real.exp_le_exp.mp
    rw [Real.exp_zero, hExp]
    exact hRatio
  · rw [hExp]
    linarith

/-- Elementary small-defect estimate, obtained from exp(-x) >= 1-x. -/
theorem transferExp_sub_one_le_two_mul (x : ℝ) (hx : 0 ≤ x)
    (hsmall : x ≤ 1/2) : Real.exp x - 1 ≤ 2*x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  have h3 : (1-x) * Real.exp x ≤ 1 := by
    simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using h2
  have h4 : 0 ≤ Real.exp x - 1 := by
    have h := Real.exp_le_exp.mpr hx
    rw [Real.exp_zero] at h
    linarith
  nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith) h4]

theorem transferLogDefect_quadratic {ι : Type*}
    (x : ι → ℝ) (S Q R : ℝ) (hn : ∀ j, 0 ≤ x j)
    (hx : HasSum x S) (hy : HasSum (fun j => x j ^ 2) Q)
    (hz : HasSum (fun j => x j ^ 4) R) (i : ι)
    (hi : 0 < x i) (hmax : ∀ j, x j ≤ x i)
    (hsmall : transferLogDefect S Q ≤ 1/2) :
    transferLogDefect Q R ≤ 8 * (transferLogDefect S Q)^2 := by
  obtain ⟨h0,h1⟩ := transferLogDefect_square_improvement x S Q R hn hx hy hz i hi hmax
  have hnExp : 0 ≤ Real.exp (transferLogDefect S Q) - 1 := by
    have h := Real.exp_le_exp.mpr h0
    rw [Real.exp_zero] at h
    linarith
  have hp := pow_le_pow_left₀ hnExp
    (transferExp_sub_one_le_two_mul _ h0 hsmall) 2
  nlinarith

/-! ## The actual Wilson partition functions at time lengths m, 2m, 4m -/

def wilsonDirectionalDefect {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (a : Axis) : ℝ :=
  transferLogDefect (rectangularWilsonPartition C N p s)
    (rectangularWilsonPartition C N p (transferAxisDouble s a))

theorem wilsonDirectionalDefect_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (a : Axis)
    (hβ : 0 ≤ C.beta N p) :
    0 ≤ wilsonDirectionalDefect C N p s a := by
  have h := Real.log_le_log
    (rectangularWilsonPartition_pos_of_beta_nonneg C N p (transferAxisDouble s a) hβ)
    (rectangularWilsonPartition_axisDouble_le_square C N p s a hβ)
  rw [Real.log_pow] at h
  unfold wilsonDirectionalDefect transferLogDefect
  norm_num at h
  linarith

theorem transferAxisDouble_time_eq (s : RectangularSides) :
    transferAxisDouble s timeAxis = transferTimeSides s (2 * s timeAxis) := rfl

theorem transferAxisDouble_time_twice (s : RectangularSides) :
    transferAxisDouble (transferAxisDouble s timeAxis) timeAxis =
      transferTimeSides s (2 * (2 * s timeAxis)) := by
  funext a
  by_cases h : a = timeAxis <;>
    simp [transferAxisDouble, transferTimeSides, h]

theorem rectangularWilsonPartition_timeQuadruple_eq_traceMoment {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p
      (transferAxisDouble (transferAxisDouble s timeAxis) timeAxis) =
      wilsonTransferTraceMoment C N p s ((s timeAxis).val * 4) := by
  rw [transferAxisDouble_time_twice,
    rectangularWilsonPartition_eq_fixedShapeTraceMoment]
  have h : (2 * (2 * s timeAxis)).val = (s timeAxis).val * 4 := by
    change 2 * (2 * (s timeAxis).val) = (s timeAxis).val * 4
    omega
  rw [h]

theorem wilsonDirectionalDefect_timeDouble_quadratic {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p)
    (hsmall : wilsonDirectionalDefect C N p s timeAxis ≤ 1/2) :
    wilsonDirectionalDefect C N p (transferAxisDouble s timeAxis) timeAxis ≤
      8 * (wilsonDirectionalDefect C N p s timeAxis)^2 := by
  let m := (s timeAxis).val
  have hm : 0 < m := (s timeAxis).pos
  let S := wilsonTransferTraceMoment C N p s m
  let Q := wilsonTransferTraceMoment C N p s (m*2)
  let R := wilsonTransferTraceMoment C N p s (m*4)
  have h1 : rectangularWilsonPartition C N p s = S :=
    rectangularWilsonPartition_eq_traceMoment C N p s
  have h2 : rectangularWilsonPartition C N p (transferAxisDouble s timeAxis) = Q := by
    rw [transferAxisDouble_time_eq]
    exact rectangularWilsonPartition_timeDouble_eq_traceMoment C N p s
  have h4 : rectangularWilsonPartition C N p
      (transferAxisDouble (transferAxisDouble s timeAxis) timeAxis) = R :=
    rectangularWilsonPartition_timeQuadruple_eq_traceMoment C N p s
  obtain ⟨ι,b,a,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p s hβ
  have hx : HasSum (fun j => a j ^ m) S :=
    wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b a he m hm
  have hy : HasSum (fun j => (a j ^ m)^2) Q := by
    simpa only [pow_mul] using wilsonTransferTraceMoment_eigenvalue_hasSum
      C N p s hβ b a he (m*2) (Nat.mul_pos hm (by decide))
  have hz : HasSum (fun j => (a j ^ m)^4) R := by
    simpa only [pow_mul] using wilsonTransferTraceMoment_eigenvalue_hasSum
      C N p s hβ b a he (m*4) (Nat.mul_pos hm (by decide))
  unfold wilsonDirectionalDefect at hsmall ⊢
  rw [h1, h2] at hsmall
  rw [h1, h2, h4]
  exact transferLogDefect_quadratic (fun j => a j ^ m) S Q R
    (fun j => pow_nonneg (hn j) _) hx hy hz i (pow_pos hi m)
    (fun j => pow_le_pow_left₀ (hn j) (hmax j) m) hsmall

/-! ## Conjugation to any axis -/

theorem wilsonDirectionalDefect_axisSwap_time {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (a : Axis) :
    wilsonDirectionalDefect C N p s a =
      wilsonDirectionalDefect C N p (axisPermutedSides s (Equiv.swap a timeAxis)) timeAxis := by
  unfold wilsonDirectionalDefect
  rw [transferAxisDouble_time_eq, ← axisPermutedSides_axisDouble_swap s a]
  simp only [rectangularWilsonPartition_axisPermute]

theorem wilsonDirectionalDefect_axisDouble_quadratic {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (a : Axis)
    (hβ : 0 ≤ C.beta N p)
    (hsmall : wilsonDirectionalDefect C N p s a ≤ 1/2) :
    wilsonDirectionalDefect C N p (transferAxisDouble s a) a ≤
      8 * (wilsonDirectionalDefect C N p s a)^2 := by
  rw [wilsonDirectionalDefect_axisSwap_time C N p s a] at hsmall
  rw [wilsonDirectionalDefect_axisSwap_time C N p (transferAxisDouble s a) a,
    wilsonDirectionalDefect_axisSwap_time C N p s a,
    axisPermutedSides_axisDouble_swap]
  exact wilsonDirectionalDefect_timeDouble_quadratic C N p
    (axisPermutedSides s (Equiv.swap a timeAxis)) hβ hsmall

end YangMills

#print axioms YangMills.transferLogDefect
#print axioms YangMills.transferLogDefect_exp
#print axioms YangMills.transferExcitedSquare_le
#print axioms YangMills.transferLogDefect_square_improvement
#print axioms YangMills.transferExp_sub_one_le_two_mul
#print axioms YangMills.transferLogDefect_quadratic
#print axioms YangMills.wilsonDirectionalDefect
#print axioms YangMills.wilsonDirectionalDefect_nonneg
#print axioms YangMills.transferAxisDouble_time_eq
#print axioms YangMills.transferAxisDouble_time_twice
#print axioms YangMills.rectangularWilsonPartition_timeQuadruple_eq_traceMoment
#print axioms YangMills.wilsonDirectionalDefect_timeDouble_quadratic
#print axioms YangMills.wilsonDirectionalDefect_axisSwap_time
#print axioms YangMills.wilsonDirectionalDefect_axisDouble_quadratic
