import WilsonTransferAxisPermutation

/-!
# Stage 8.7F — All-direction doubling and the Wilson defect-to-spectrum bound

COMPILATION CANDIDATE. Stage 8.7E verified at commit
fb84d9b140aeded351bc3f4de57dc25910556cbd (314 cumulative axiom audits).

Conjugate the verified temporal doubling by an exact axis permutation.
Then double the three remaining spatial sides of the time-doubled cube.
All partition functions in this comparison have the same C, N, p, and
hence exactly the same bare coupling C.beta N p.

The final theorem removes the slab-bound hypothesis of Stage 8.7D.
The nonnegative-coupling condition is retained. This is a finite-volume
spectral bound, not an estimate of the defect and not a continuum mass gap.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Matrix.Norms.Frobenius

/-! ## One-direction doubling for any rectangular lattice -/

/-- Double just the specified side of a rectangular four-torus. -/
def transferAxisDouble (s : RectangularSides) (a : Axis) : RectangularSides :=
  fun i => if i = a then 2 * s a else s i

/-- Swapping axis a with the time axis conjugates the two doubling operations. -/
theorem axisPermutedSides_axisDouble_swap (s : RectangularSides) (a : Axis) :
    axisPermutedSides (transferAxisDouble s a) (Equiv.swap a timeAxis) =
      transferTimeSides (axisPermutedSides s (Equiv.swap a timeAxis))
        (2 * axisPermutedSides s (Equiv.swap a timeAxis) timeAxis) := by
  funext i
  have hswap : Equiv.swap a timeAxis timeAxis = a :=
    Equiv.swap_apply_right a timeAxis
  by_cases hi : i = timeAxis
  · subst i
    simp [axisPermutedSides, transferAxisDouble, transferTimeSides, hswap]
  · have hne : Equiv.swap a timeAxis i ≠ a := by
      intro h
      exact hi ((Equiv.swap a timeAxis).injective (h.trans hswap.symm))
    simp only [axisPermutedSides, transferAxisDouble, transferTimeSides,
      if_neg hi, if_neg hne]

/-- Genuine doubling inequality in an arbitrary axis; the coupling is fixed. -/
theorem rectangularWilsonPartition_axisDouble_le_square {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (a : Axis)
    (hβ : 0 ≤ C.beta N p) :
    rectangularWilsonPartition C N p (transferAxisDouble s a) ≤
      (rectangularWilsonPartition C N p s)^2 := by
  have h := rectangularWilsonPartition_timeDouble_le_square C N p
    (axisPermutedSides s (Equiv.swap a timeAxis)) hβ
  rw [← axisPermutedSides_axisDouble_swap s a] at h
  simpa only [rectangularWilsonPartition_axisPermute] using h

/-! ## Three further doublings of the temporal slab -/

theorem transferAxisDouble_doubledSides (l : ℕ+) (d : Finset Axis)
    (a : Axis) (ha : a ∉ d) :
    transferAxisDouble (doubledSides l d) a = doubledSides l (insert a d) := by
  funext i
  by_cases hi : i = a
  · subst i
    simp [transferAxisDouble, doubledSides, ha]
  · simp [transferAxisDouble, doubledSides, hi]

theorem rectangularWilsonPartition_insertDouble_le_square {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (d : Finset Axis)
    (a : Axis) (ha : a ∉ d) (hβ : 0 ≤ C.beta N p) :
    rectangularWilsonPartition C N p (doubledSides l (insert a d)) ≤
      (rectangularWilsonPartition C N p (doubledSides l d))^2 := by
  simpa only [transferAxisDouble_doubledSides l d a ha] using
    rectangularWilsonPartition_axisDouble_le_square C N p (doubledSides l d) a hβ

private def slabD0 : Finset Axis := {timeAxis}
private def slabD1 : Finset Axis := insert (0 : Axis) slabD0
private def slabD2 : Finset Axis := insert (1 : Axis) slabD1
private def slabD3 : Finset Axis := insert (2 : Axis) slabD2

private theorem slabD0_fresh : (0 : Axis) ∉ slabD0 := by decide
private theorem slabD1_fresh : (1 : Axis) ∉ slabD1 := by decide
private theorem slabD2_fresh : (2 : Axis) ∉ slabD2 := by decide
private theorem slabD3_full : slabD3 = Finset.univ := by decide

/-- The exact slab comparison previously supplied as a hypothesis:
  Z(2l,2l,2l,2l) ≤ Z(l,l,l,2l)^8. -/
theorem rectangularWilsonPartition_cubeDouble_le_slabPowEight {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    rectangularWilsonPartition C N p (cubeSides (2*l)) ≤
      (rectangularWilsonPartition C N p (doubledSides l {timeAxis}))^8 := by
  let Z : Finset Axis → ℝ := fun d => rectangularWilsonPartition C N p (doubledSides l d)
  have hn (d : Finset Axis) : 0 ≤ Z d :=
    (rectangularWilsonPartition_pos_of_beta_nonneg C N p (doubledSides l d) hβ).le
  have h1 : Z slabD1 ≤ (Z slabD0)^2 :=
    rectangularWilsonPartition_insertDouble_le_square C N p l slabD0 0 slabD0_fresh hβ
  have h2 : Z slabD2 ≤ (Z slabD1)^2 :=
    rectangularWilsonPartition_insertDouble_le_square C N p l slabD1 1 slabD1_fresh hβ
  have h3 : Z slabD3 ≤ (Z slabD2)^2 :=
    rectangularWilsonPartition_insertDouble_le_square C N p l slabD2 2 slabD2_fresh hβ
  have hz : rectangularWilsonPartition C N p (cubeSides (2*l)) = Z slabD3 := by
    change rectangularWilsonPartition C N p (cubeSides (2*l)) =
      rectangularWilsonPartition C N p (doubledSides l slabD3)
    rw [slabD3_full, doubledSides_univ]
  have h12 : (Z slabD1)^2 ≤ ((Z slabD0)^2)^2 :=
    pow_le_pow_left₀ (hn slabD1) h1 2
  have h23 : (Z slabD2)^2 ≤ ((Z slabD1)^2)^2 :=
    pow_le_pow_left₀ (hn slabD2) h2 2
  calc
    _ = Z slabD3 := hz
    _ ≤ (Z slabD2)^2 := h3
    _ ≤ ((Z slabD1)^2)^2 := h23
    _ ≤ (((Z slabD0)^2)^2)^2 := pow_le_pow_left₀ (sq_nonneg _) h12 2
    _ = (Z slabD0)^8 := by ring
    _ = _ := rfl

/-- Doubling all four sides raises the original partition bound to
the sixteenth power, at fixed coupling. -/
theorem rectangularWilsonPartition_cubeDouble_le_powSixteen {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    rectangularWilsonPartition C N p (cubeSides (2*l)) ≤
      (rectangularWilsonPartition C N p (cubeSides l))^16 := by
  have ht := rectangularWilsonPartition_timeDouble_le_square C N p (cubeSides l) hβ
  rw [transferTimeSides_cube_double_eq] at ht
  have hn := (rectangularWilsonPartition_pos_of_beta_nonneg C N p
    (doubledSides l {timeAxis}) hβ).le
  calc
    _ ≤ (rectangularWilsonPartition C N p (doubledSides l {timeAxis}))^8 :=
      rectangularWilsonPartition_cubeDouble_le_slabPowEight C N p l hβ
    _ ≤ ((rectangularWilsonPartition C N p (cubeSides l))^2)^8 :=
      pow_le_pow_left₀ hn ht 8
    _ = _ := by ring

/-! ## Eliminate the geometric hypothesis from the spectral bridge -/

/-- The actual Wilson defect bounds the logarithm of the actual
transfer trace ratio, without a separate geometric hypothesis. -/
theorem wilsonDefect_ge_traceLog_of_beta_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    8 * Real.log (wilsonTransferTraceRatio C N p (cubeSides l) l.val) ≤
      wilsonDefect C N p l :=
  wilsonDefect_ge_traceLog_of_slab_bound C N p l hβ
    (rectangularWilsonPartition_cubeDouble_le_slabPowEight C N p l hβ)

theorem wilsonDefect_nonneg_of_beta_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    0 ≤ wilsonDefect C N p l := by
  have hbig := rectangularWilsonPartition_pos_of_beta_nonneg C N p
    (cubeSides (2*l)) hβ
  have hlog := Real.log_le_log hbig
    (rectangularWilsonPartition_cubeDouble_le_powSixteen C N p l hβ)
  rw [Real.log_pow] at hlog
  rw [wilsonDefect_eq_rectangular]
  norm_num at hlog
  linarith

/-- Main finite-volume theorem of this checkpoint. The concrete Wilson
operator has a complete positive spectral resolution with a positive
largest eigenvalue. Every competing eigenvalue is controlled by the
original four-dimensional cubic Wilson defect. No slab hypothesis
or abstract transfer-operator premise remains. -/
theorem wilsonTransferOperator_cube_defect_bound_of_beta_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C (cubeSides l)))
      (a : ι → ℝ) (i : ι),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, wilsonTransferOperator C N p (cubeSides l) (b j) = (a j : ℂ) • b j) ∧
      0 < a i ∧ (∀ j, a j ≤ a i) ∧
      (∀ j, j ≠ i → (a j / a i)^l.val ≤ Real.exp (wilsonDefect C N p l / 8) - 1) :=
  wilsonTransferOperator_cube_defect_bound C N p l hβ
    (rectangularWilsonPartition_cubeDouble_le_slabPowEight C N p l hβ)

end YangMills

#print axioms YangMills.transferAxisDouble
#print axioms YangMills.axisPermutedSides_axisDouble_swap
#print axioms YangMills.rectangularWilsonPartition_axisDouble_le_square
#print axioms YangMills.transferAxisDouble_doubledSides
#print axioms YangMills.rectangularWilsonPartition_insertDouble_le_square
#print axioms YangMills.rectangularWilsonPartition_cubeDouble_le_slabPowEight
#print axioms YangMills.rectangularWilsonPartition_cubeDouble_le_powSixteen
#print axioms YangMills.wilsonDefect_ge_traceLog_of_beta_nonneg
#print axioms YangMills.wilsonDefect_nonneg_of_beta_nonneg
#print axioms YangMills.wilsonTransferOperator_cube_defect_bound_of_beta_nonneg
