import WilsonTransferDirectionalDefect

/-!
# Stage 8.8C — Four-axis Wilson defect bootstrap

COMPILATION CANDIDATE following Stage 8.8B (345 audited declarations),
verified at commit e9c238d724d85f1e05447b82b378000f057d93d9.

The scalar grid proof uses the exact telescoping of logarithmic
partition defects and the verified one-direction quadratic improvement.
All rectangular Wilson partitions below hold C, N, p fixed.
No comparison of different bare couplings is used.

A sufficient smallness threshold is D(l) <= 1/4096.
The target is D(2*l) <= 2048*D(l)^2. We retain conservative constants
so the recursion can be iterated at the threshold in the bridge spec.
The initial weak-coupling smallness estimate is NOT proved here.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 7000000

noncomputable section

namespace YangMills

/-! ## Scalar log-partition grid, independent of the lattice realization -/

abbrev TransferLogGrid := ℕ → ℕ → ℕ → ℕ → ℝ

def transferGridDefect0 (F : TransferLogGrid) (i j k m : ℕ) : ℝ :=
  2 * F i j k m - F (i+1) j k m

def transferGridDefect1 (F : TransferLogGrid) (i j k m : ℕ) : ℝ :=
  2 * F i j k m - F i (j+1) k m

def transferGridDefect2 (F : TransferLogGrid) (i j k m : ℕ) : ℝ :=
  2 * F i j k m - F i j (k+1) m

def transferGridDefect3 (F : TransferLogGrid) (i j k m : ℕ) : ℝ :=
  2 * F i j k m - F i j k (m+1)

def transferGridCubeDefect (F : TransferLogGrid) (n : ℕ) : ℝ :=
  16 * F n n n n - F (n+1) (n+1) (n+1) (n+1)

/-- Transport direction 1 across doubling of direction 0; the omitted
term is nonnegative by the first-direction doubling inequality. -/
theorem transferGridCross01 (F : TransferLogGrid) (i j k m : ℕ)
    (h : 0 ≤ transferGridDefect0 F i j k m) :
    transferGridDefect1 F (i+1) j k m ≤
      2 * transferGridDefect1 F i j k m +
        transferGridDefect0 F i (j+1) k m := by
  simp only [transferGridDefect0, transferGridDefect1] at h ⊢
  linarith only [h]

/-- Transport direction 2 across doubling of direction 0; the omitted
term is nonnegative by the first-direction doubling inequality. -/
theorem transferGridCross02 (F : TransferLogGrid) (i j k m : ℕ)
    (h : 0 ≤ transferGridDefect0 F i j k m) :
    transferGridDefect2 F (i+1) j k m ≤
      2 * transferGridDefect2 F i j k m +
        transferGridDefect0 F i j (k+1) m := by
  simp only [transferGridDefect0, transferGridDefect2] at h ⊢
  linarith only [h]

/-- Transport direction 3 across doubling of direction 0; the omitted
term is nonnegative by the first-direction doubling inequality. -/
theorem transferGridCross03 (F : TransferLogGrid) (i j k m : ℕ)
    (h : 0 ≤ transferGridDefect0 F i j k m) :
    transferGridDefect3 F (i+1) j k m ≤
      2 * transferGridDefect3 F i j k m +
        transferGridDefect0 F i j k (m+1) := by
  simp only [transferGridDefect0, transferGridDefect3] at h ⊢
  linarith only [h]

/-- Transport direction 2 across doubling of direction 1; the omitted
term is nonnegative by the first-direction doubling inequality. -/
theorem transferGridCross12 (F : TransferLogGrid) (i j k m : ℕ)
    (h : 0 ≤ transferGridDefect1 F i j k m) :
    transferGridDefect2 F i (j+1) k m ≤
      2 * transferGridDefect2 F i j k m +
        transferGridDefect1 F i j (k+1) m := by
  simp only [transferGridDefect1, transferGridDefect2] at h ⊢
  linarith only [h]

/-- Transport direction 3 across doubling of direction 1; the omitted
term is nonnegative by the first-direction doubling inequality. -/
theorem transferGridCross13 (F : TransferLogGrid) (i j k m : ℕ)
    (h : 0 ≤ transferGridDefect1 F i j k m) :
    transferGridDefect3 F i (j+1) k m ≤
      2 * transferGridDefect3 F i j k m +
        transferGridDefect1 F i j k (m+1) := by
  simp only [transferGridDefect1, transferGridDefect3] at h ⊢
  linarith only [h]

/-- Transport direction 3 across doubling of direction 2; the omitted
term is nonnegative by the first-direction doubling inequality. -/
theorem transferGridCross23 (F : TransferLogGrid) (i j k m : ℕ)
    (h : 0 ≤ transferGridDefect2 F i j k m) :
    transferGridDefect3 F i j (k+1) m ≤
      2 * transferGridDefect3 F i j k m +
        transferGridDefect2 F i j k (m+1) := by
  simp only [transferGridDefect2, transferGridDefect3] at h ⊢
  linarith only [h]

/-- The exact telescoping identity along the ordered four-axis path. -/
theorem transferGridCubeDefect_telescope (F : TransferLogGrid) (n : ℕ) :
    transferGridCubeDefect F n =
      8 * transferGridDefect0 F n n n n +
      4 * transferGridDefect1 F (n+1) n n n +
      2 * transferGridDefect2 F (n+1) (n+1) n n +
          transferGridDefect3 F (n+1) (n+1) (n+1) n := by
  unfold transferGridCubeDefect transferGridDefect0 transferGridDefect1
    transferGridDefect2 transferGridDefect3
  ring

/-- Scalar four-axis bootstrap with conservative, explicit constants.
The premises are the nonnegativity and same-axis quadratic bound
on the log-partition differences of a single grid. -/
theorem transferGridCubeDefect_quadratic (F : TransferLogGrid)
    (hn0 : ∀ i j k m, 0 ≤ transferGridDefect0 F i j k m)
    (hn1 : ∀ i j k m, 0 ≤ transferGridDefect1 F i j k m)
    (hn2 : ∀ i j k m, 0 ≤ transferGridDefect2 F i j k m)
    (hn3 : ∀ i j k m, 0 ≤ transferGridDefect3 F i j k m)
    (hq0 : ∀ i j k m, transferGridDefect0 F i j k m ≤ 1/2 →
      transferGridDefect0 F (i+1) j k m ≤
        8 * (transferGridDefect0 F i j k m)^2)
    (hq1 : ∀ i j k m, transferGridDefect1 F i j k m ≤ 1/2 →
      transferGridDefect1 F i (j+1) k m ≤
        8 * (transferGridDefect1 F i j k m)^2)
    (hq2 : ∀ i j k m, transferGridDefect2 F i j k m ≤ 1/2 →
      transferGridDefect2 F i j (k+1) m ≤
        8 * (transferGridDefect2 F i j k m)^2)
    (hq3 : ∀ i j k m, transferGridDefect3 F i j k m ≤ 1/2 →
      transferGridDefect3 F i j k (m+1) ≤
        8 * (transferGridDefect3 F i j k m)^2)
    (hseed : transferGridCubeDefect F 0 ≤ (1/4096 : ℝ)) :
    transferGridCubeDefect F 1 ≤
      2048 * (transferGridCubeDefect F 0)^2 := by
  let d := transferGridCubeDefect F 0
  have hdsmall : d ≤ (1/4096 : ℝ) := hseed
  have hd0 : 0 ≤ d := by
    change 0 ≤ transferGridCubeDefect F 0
    rw [transferGridCubeDefect_telescope]
    -- The four original directional defects are nonnegative.
    exact add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (by norm_num) (hn0 0 0 0 0))
      (mul_nonneg (by norm_num) (hn1 1 0 0 0)))
      (mul_nonneg (by norm_num) (hn2 1 1 0 0))) (hn3 1 1 1 0)
  have hdSq : d^2 ≤ d / 4096 := by
    have h := mul_nonneg hd0 (sub_nonneg.mpr hdsmall)
    nlinarith only [h]
  have hdSq0 : 0 ≤ d^2 := sq_nonneg _

  have hu0 : transferGridDefect0 F 0 1 1 1 ≤ d := by
    have e1 := hn1 0 0 0 0
    have e2 := hn2 0 1 0 0
    have e3 := hn3 0 1 1 0
    simp only [d, transferGridCubeDefect, transferGridDefect0, transferGridDefect1, transferGridDefect2, transferGridDefect3,
      Nat.reduceAdd] at e1 e2 e3 ⊢
    linarith only [e1, e2, e3]
  have hu1 : transferGridDefect1 F 1 0 1 1 ≤ d := by
    have e0 := hn0 0 0 0 0
    have e2 := hn2 1 0 0 0
    have e3 := hn3 1 0 1 0
    simp only [d, transferGridCubeDefect, transferGridDefect0, transferGridDefect1, transferGridDefect2, transferGridDefect3,
      Nat.reduceAdd] at e0 e2 e3 ⊢
    linarith only [e0, e2, e3]
  have hu2 : transferGridDefect2 F 1 1 0 1 ≤ d := by
    have e0 := hn0 0 0 0 0
    have e1 := hn1 1 0 0 0
    have e3 := hn3 1 1 0 0
    simp only [d, transferGridCubeDefect, transferGridDefect0, transferGridDefect1, transferGridDefect2, transferGridDefect3,
      Nat.reduceAdd] at e0 e1 e3 ⊢
    linarith only [e0, e1, e3]
  have hu3 : transferGridDefect3 F 1 1 1 0 ≤ d := by
    have e0 := hn0 0 0 0 0
    have e1 := hn1 1 0 0 0
    have e2 := hn2 1 1 0 0
    simp only [d, transferGridCubeDefect, transferGridDefect0, transferGridDefect1, transferGridDefect2, transferGridDefect3,
      Nat.reduceAdd] at e0 e1 e2 ⊢
    linarith only [e0, e1, e2]

  -- First new-cube edge; the seed edge is already at the correct transverse size.
  have hstep0 : transferGridDefect0 F 1 1 1 1 ≤
      8 * (transferGridDefect0 F 0 1 1 1)^2 :=
    hq0 0 1 1 1 (by linarith only [hu0, hdsmall])
  have hp0 := pow_le_pow_left₀ (hn0 0 1 1 1) hu0 2
  have hb0 : transferGridDefect0 F 1 1 1 1 ≤ 8*d^2 := by
    nlinarith only [hstep0, hp0]

  -- Transport the second seed edge across the enlarged first direction.
  have hc10 : transferGridDefect1 F 2 0 1 1 ≤
      2 * transferGridDefect1 F 1 0 1 1 + transferGridDefect0 F 1 1 1 1 :=
    transferGridCross01 F 1 0 1 1 (hn0 1 0 1 1)
  have hv1 : transferGridDefect1 F 2 0 1 1 ≤ 3*d := by
    linarith only [hc10, hu1, hb0, hdSq, hd0]
  have hstep1 : transferGridDefect1 F 2 1 1 1 ≤
      8 * (transferGridDefect1 F 2 0 1 1)^2 :=
    hq1 2 0 1 1 (by linarith only [hv1, hdsmall])
  have hp1 := pow_le_pow_left₀ (hn1 2 0 1 1) hv1 2
  have hb1 : transferGridDefect1 F 2 1 1 1 ≤ 72*d^2 := by
    nlinarith only [hstep1, hp1]

  -- Transport the third seed edge across two enlarged directions.
  have hc20 : transferGridDefect2 F 2 1 0 1 ≤
      2 * transferGridDefect2 F 1 1 0 1 + transferGridDefect0 F 1 1 1 1 :=
    transferGridCross02 F 1 1 0 1 (hn0 1 1 0 1)
  have hc21 : transferGridDefect2 F 2 2 0 1 ≤
      2 * transferGridDefect2 F 2 1 0 1 + transferGridDefect1 F 2 1 1 1 :=
    transferGridCross12 F 2 1 0 1 (hn1 2 1 0 1)
  have hv2 : transferGridDefect2 F 2 2 0 1 ≤ 5*d := by
    linarith only [hc20, hc21, hu2, hb0, hb1, hdSq, hd0]
  have hstep2 : transferGridDefect2 F 2 2 1 1 ≤
      8 * (transferGridDefect2 F 2 2 0 1)^2 :=
    hq2 2 2 0 1 (by linarith only [hv2, hdsmall])
  have hp2 := pow_le_pow_left₀ (hn2 2 2 0 1) hv2 2
  have hb2 : transferGridDefect2 F 2 2 1 1 ≤ 200*d^2 := by
    nlinarith only [hstep2, hp2]

  -- Transport the fourth seed edge across three enlarged directions.
  have hc30 : transferGridDefect3 F 2 1 1 0 ≤
      2 * transferGridDefect3 F 1 1 1 0 + transferGridDefect0 F 1 1 1 1 :=
    transferGridCross03 F 1 1 1 0 (hn0 1 1 1 0)
  have hc31 : transferGridDefect3 F 2 2 1 0 ≤
      2 * transferGridDefect3 F 2 1 1 0 + transferGridDefect1 F 2 1 1 1 :=
    transferGridCross13 F 2 1 1 0 (hn1 2 1 1 0)
  have hc32 : transferGridDefect3 F 2 2 2 0 ≤
      2 * transferGridDefect3 F 2 2 1 0 + transferGridDefect2 F 2 2 1 1 :=
    transferGridCross23 F 2 2 1 0 (hn2 2 2 1 0)
  have hv3 : transferGridDefect3 F 2 2 2 0 ≤ 9*d := by
    linarith only [hc30, hc31, hc32, hu3, hb0, hb1, hb2, hdSq, hd0]
  have hstep3 : transferGridDefect3 F 2 2 2 1 ≤
      8 * (transferGridDefect3 F 2 2 2 0)^2 :=
    hq3 2 2 2 0 (by linarith only [hv3, hdsmall])
  have hp3 := pow_le_pow_left₀ (hn3 2 2 2 0) hv3 2
  have hb3 : transferGridDefect3 F 2 2 2 1 ≤ 648*d^2 := by
    nlinarith only [hstep3, hp3]

  -- 8*8 + 4*72 + 2*200 + 648 = 1400 <= 2048.
  change transferGridCubeDefect F 1 ≤ 2048*d^2
  rw [transferGridCubeDefect_telescope]
  simp only [Nat.reduceAdd]
  linarith only [hb0, hb1, hb2, hb3, hdSq0]

/-! ## Realize the scalar grid using the exact rectangular Wilson partitions -/

/-- Powers of two times the fixed base lattice side, independently on each axis. -/
def transferDefectGridSides (l : ℕ+) (i j k m : ℕ) : RectangularSides :=
  fun a => (2 : ℕ+) ^ (if a = 0 then i else if a = 1 then j else if a = 2 then k else m) * l

theorem transferDefectGridSides_diag (l : ℕ+) (n : ℕ) :
    transferDefectGridSides l n n n n = cubeSides ((2 : ℕ+)^n*l) := by
  funext a
  simp [transferDefectGridSides, cubeSides]

theorem transferDefectGridSides_double0 (l : ℕ+) (i j k m : ℕ) :
    transferAxisDouble (transferDefectGridSides l i j k m) 0 =
      transferDefectGridSides l (i+1) j k m := by
  funext a
  fin_cases a <;>
    norm_num [transferDefectGridSides, transferAxisDouble, pow_succ', mul_assoc]

theorem transferDefectGridSides_double1 (l : ℕ+) (i j k m : ℕ) :
    transferAxisDouble (transferDefectGridSides l i j k m) 1 =
      transferDefectGridSides l i (j+1) k m := by
  funext a
  fin_cases a <;>
    norm_num [transferDefectGridSides, transferAxisDouble, pow_succ', mul_assoc]

theorem transferDefectGridSides_double2 (l : ℕ+) (i j k m : ℕ) :
    transferAxisDouble (transferDefectGridSides l i j k m) 2 =
      transferDefectGridSides l i j (k+1) m := by
  funext a
  fin_cases a
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 2) (0 : Axis) =
      (transferDefectGridSides l i j (k+1) m) (0 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_neg (by decide : (0 : Axis) ≠ 2),
      if_pos (rfl : (0 : Axis) = 0),
      if_neg (by decide : (0 : Axis) ≠ 1), pow_succ', mul_assoc]
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 2) (1 : Axis) =
      (transferDefectGridSides l i j (k+1) m) (1 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_neg (by decide : (1 : Axis) ≠ 2),
      if_neg (by decide : (1 : Axis) ≠ 0),
      if_pos (rfl : (1 : Axis) = 1), pow_succ', mul_assoc]
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 2) (2 : Axis) =
      (transferDefectGridSides l i j (k+1) m) (2 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_pos (rfl : (2 : Axis) = 2),
      if_neg (by decide : (2 : Axis) ≠ 0),
      if_neg (by decide : (2 : Axis) ≠ 1), pow_succ', mul_assoc]
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 2) (3 : Axis) =
      (transferDefectGridSides l i j (k+1) m) (3 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_neg (by decide : (3 : Axis) ≠ 2),
      if_neg (by decide : (3 : Axis) ≠ 0),
      if_neg (by decide : (3 : Axis) ≠ 1), pow_succ', mul_assoc]

theorem transferDefectGridSides_double3 (l : ℕ+) (i j k m : ℕ) :
    transferAxisDouble (transferDefectGridSides l i j k m) 3 =
      transferDefectGridSides l i j k (m+1) := by
  funext a
  fin_cases a
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 3) (0 : Axis) =
      (transferDefectGridSides l i j k (m+1)) (0 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_neg (by decide : (0 : Axis) ≠ 3),
      if_pos (rfl : (0 : Axis) = 0),
      if_neg (by decide : (0 : Axis) ≠ 1),
      if_neg (by decide : (0 : Axis) ≠ 2), pow_succ', mul_assoc]
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 3) (1 : Axis) =
      (transferDefectGridSides l i j k (m+1)) (1 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_neg (by decide : (1 : Axis) ≠ 3),
      if_neg (by decide : (1 : Axis) ≠ 0),
      if_pos (rfl : (1 : Axis) = 1),
      if_neg (by decide : (1 : Axis) ≠ 2), pow_succ', mul_assoc]
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 3) (2 : Axis) =
      (transferDefectGridSides l i j k (m+1)) (2 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_neg (by decide : (2 : Axis) ≠ 3),
      if_neg (by decide : (2 : Axis) ≠ 0),
      if_neg (by decide : (2 : Axis) ≠ 1),
      if_pos (rfl : (2 : Axis) = 2), pow_succ', mul_assoc]
  · change (transferAxisDouble (transferDefectGridSides l i j k m) 3) (3 : Axis) =
      (transferDefectGridSides l i j k (m+1)) (3 : Axis)
    simp only [transferAxisDouble, transferDefectGridSides,
      if_pos (rfl : (3 : Axis) = 3),
      if_neg (by decide : (3 : Axis) ≠ 0),
      if_neg (by decide : (3 : Axis) ≠ 1),
      if_neg (by decide : (3 : Axis) ≠ 2), pow_succ', mul_assoc]

/-- Every grid point is evaluated at the same family indices N and p. -/
def wilsonTransferDefectGrid {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (l : ℕ+) : TransferLogGrid :=
  fun i j k m => Real.log (rectangularWilsonPartition C N p
    (transferDefectGridSides l i j k m))

theorem wilsonTransferDefectGrid_dir0 {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (i j k m : ℕ) :
    transferGridDefect0 (wilsonTransferDefectGrid C N p l) i j k m =
      wilsonDirectionalDefect C N p (transferDefectGridSides l i j k m) 0 := by
  unfold transferGridDefect0 wilsonTransferDefectGrid wilsonDirectionalDefect transferLogDefect
  rw [transferDefectGridSides_double0]

theorem wilsonTransferDefectGrid_dir1 {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (i j k m : ℕ) :
    transferGridDefect1 (wilsonTransferDefectGrid C N p l) i j k m =
      wilsonDirectionalDefect C N p (transferDefectGridSides l i j k m) 1 := by
  unfold transferGridDefect1 wilsonTransferDefectGrid wilsonDirectionalDefect transferLogDefect
  rw [transferDefectGridSides_double1]

theorem wilsonTransferDefectGrid_dir2 {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (i j k m : ℕ) :
    transferGridDefect2 (wilsonTransferDefectGrid C N p l) i j k m =
      wilsonDirectionalDefect C N p (transferDefectGridSides l i j k m) 2 := by
  unfold transferGridDefect2 wilsonTransferDefectGrid wilsonDirectionalDefect transferLogDefect
  rw [transferDefectGridSides_double2]

theorem wilsonTransferDefectGrid_dir3 {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (i j k m : ℕ) :
    transferGridDefect3 (wilsonTransferDefectGrid C N p l) i j k m =
      wilsonDirectionalDefect C N p (transferDefectGridSides l i j k m) 3 := by
  unfold transferGridDefect3 wilsonTransferDefectGrid wilsonDirectionalDefect transferLogDefect
  rw [transferDefectGridSides_double3]

theorem wilsonTransferDefectGrid_cube {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (n : ℕ) :
    transferGridCubeDefect (wilsonTransferDefectGrid C N p l) n =
      wilsonDefect C N p ((2 : ℕ+)^n*l) := by
  simp only [transferGridCubeDefect, wilsonTransferDefectGrid,
    transferDefectGridSides_diag, wilsonDefect_eq_rectangular, pow_succ', mul_assoc]

/-- The actual four-dimensional Wilson defect obeys quadratic improvement
at a fixed nonnegative coupling, conditional on one small cubic defect. -/
theorem wilsonDefect_cubeDouble_quadratic {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    (hsmall : wilsonDefect C N p l ≤ (1/4096 : ℝ)) :
    wilsonDefect C N p (2*l) ≤ 2048 * (wilsonDefect C N p l)^2 := by
  let F := wilsonTransferDefectGrid C N p l
  have hn0 (i j k m : ℕ) : 0 ≤ transferGridDefect0 F i j k m := by
    simp only [F, wilsonTransferDefectGrid_dir0]
    exact wilsonDirectionalDefect_nonneg C N p (transferDefectGridSides l i j k m) 0 hβ
  have hq0 (i j k m : ℕ) (h : transferGridDefect0 F i j k m ≤ 1/2) :
      transferGridDefect0 F (i+1) j k m ≤ 8 * (transferGridDefect0 F i j k m)^2 := by
    simp only [F, wilsonTransferDefectGrid_dir0] at h ⊢
    rw [← transferDefectGridSides_double0 l i j k m]
    exact wilsonDirectionalDefect_axisDouble_quadratic C N p
      (transferDefectGridSides l i j k m) 0 hβ h
  have hn1 (i j k m : ℕ) : 0 ≤ transferGridDefect1 F i j k m := by
    simp only [F, wilsonTransferDefectGrid_dir1]
    exact wilsonDirectionalDefect_nonneg C N p (transferDefectGridSides l i j k m) 1 hβ
  have hq1 (i j k m : ℕ) (h : transferGridDefect1 F i j k m ≤ 1/2) :
      transferGridDefect1 F i (j+1) k m ≤ 8 * (transferGridDefect1 F i j k m)^2 := by
    simp only [F, wilsonTransferDefectGrid_dir1] at h ⊢
    rw [← transferDefectGridSides_double1 l i j k m]
    exact wilsonDirectionalDefect_axisDouble_quadratic C N p
      (transferDefectGridSides l i j k m) 1 hβ h
  have hn2 (i j k m : ℕ) : 0 ≤ transferGridDefect2 F i j k m := by
    simp only [F, wilsonTransferDefectGrid_dir2]
    exact wilsonDirectionalDefect_nonneg C N p (transferDefectGridSides l i j k m) 2 hβ
  have hq2 (i j k m : ℕ) (h : transferGridDefect2 F i j k m ≤ 1/2) :
      transferGridDefect2 F i j (k+1) m ≤ 8 * (transferGridDefect2 F i j k m)^2 := by
    simp only [F, wilsonTransferDefectGrid_dir2] at h ⊢
    rw [← transferDefectGridSides_double2 l i j k m]
    exact wilsonDirectionalDefect_axisDouble_quadratic C N p
      (transferDefectGridSides l i j k m) 2 hβ h
  have hn3 (i j k m : ℕ) : 0 ≤ transferGridDefect3 F i j k m := by
    simp only [F, wilsonTransferDefectGrid_dir3]
    exact wilsonDirectionalDefect_nonneg C N p (transferDefectGridSides l i j k m) 3 hβ
  have hq3 (i j k m : ℕ) (h : transferGridDefect3 F i j k m ≤ 1/2) :
      transferGridDefect3 F i j k (m+1) ≤ 8 * (transferGridDefect3 F i j k m)^2 := by
    simp only [F, wilsonTransferDefectGrid_dir3] at h ⊢
    rw [← transferDefectGridSides_double3 l i j k m]
    exact wilsonDirectionalDefect_axisDouble_quadratic C N p
      (transferDefectGridSides l i j k m) 3 hβ h
  have hseed : transferGridCubeDefect F 0 ≤ (1/4096 : ℝ) := by
    simpa only [F, wilsonTransferDefectGrid_cube, pow_zero, one_mul] using hsmall
  have h := transferGridCubeDefect_quadratic F hn0 hn1 hn2 hn3 hq0 hq1 hq2 hq3 hseed
  simpa only [F, wilsonTransferDefectGrid_cube, pow_zero, pow_one, one_mul] using h

end YangMills

#print axioms YangMills.TransferLogGrid
#print axioms YangMills.transferGridDefect0
#print axioms YangMills.transferGridDefect1
#print axioms YangMills.transferGridDefect2
#print axioms YangMills.transferGridDefect3
#print axioms YangMills.transferGridCubeDefect
#print axioms YangMills.transferGridCross01
#print axioms YangMills.transferGridCross02
#print axioms YangMills.transferGridCross03
#print axioms YangMills.transferGridCross12
#print axioms YangMills.transferGridCross13
#print axioms YangMills.transferGridCross23
#print axioms YangMills.transferGridCubeDefect_telescope
#print axioms YangMills.transferGridCubeDefect_quadratic
#print axioms YangMills.transferDefectGridSides
#print axioms YangMills.transferDefectGridSides_diag
#print axioms YangMills.transferDefectGridSides_double0
#print axioms YangMills.transferDefectGridSides_double1
#print axioms YangMills.transferDefectGridSides_double2
#print axioms YangMills.transferDefectGridSides_double3
#print axioms YangMills.wilsonTransferDefectGrid
#print axioms YangMills.wilsonTransferDefectGrid_dir0
#print axioms YangMills.wilsonTransferDefectGrid_dir1
#print axioms YangMills.wilsonTransferDefectGrid_dir2
#print axioms YangMills.wilsonTransferDefectGrid_dir3
#print axioms YangMills.wilsonTransferDefectGrid_cube
#print axioms YangMills.wilsonDefect_cubeDouble_quadratic
