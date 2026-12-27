import WilsonContinuumimport WilsonContinuumReflectedPair

/-!
# Stage 9L — Half-period trace excess from the preceding cubic defect

Verified baseline: 48170327e0b28b49134d20c3cf796c2acb9e8aba (602 reports).

The last edge of the four-axis telescoping defect doubles time in a
rectangle with spatial sides already doubled. Thus it controls the trace
of the larger spatial transfer operator at half its cubic time period.
All defects and traces here are at the SAME coupling C.beta N p.
The one-scale smallness hypothesis is not discharged by this file.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal

/-- The last term in the cube telescope is the temporal log defect
for the doubled spatial shape, evaluated at half the full period. -/
theorem wilsonHalfPeriod_logDefect_le_cube {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    transferLogDefect
      (wilsonTransferTraceMoment C N p (cubeSides (2*l)) l.val)
      (wilsonTransferTraceMoment C N p (cubeSides (2*l)) (l.val*2)) ≤
        wilsonDefect C N p l := by
  let F := wilsonTransferDefectGrid C N p l
  have h0 : 0 ≤ transferGridDefect0 F 0 0 0 0 := by
    simp only [F, wilsonTransferDefectGrid_dir0]
    exact wilsonDirectionalDefect_nonneg C N p _ 0 hβ
  have h1 : 0 ≤ transferGridDefect1 F 1 0 0 0 := by
    simp only [F, wilsonTransferDefectGrid_dir1]
    exact wilsonDirectionalDefect_nonneg C N p _ 1 hβ
  have h2 : 0 ≤ transferGridDefect2 F 1 1 0 0 := by
    simp only [F, wilsonTransferDefectGrid_dir2]
    exact wilsonDirectionalDefect_nonneg C N p _ 2 hβ
  have ht : transferGridCubeDefect F 0 =
      8 * transferGridDefect0 F 0 0 0 0 +
      4 * transferGridDefect1 F 1 0 0 0 +
      2 * transferGridDefect2 F 1 1 0 0 +
      transferGridDefect3 F 1 1 1 0 :=
    transferGridCubeDefect_telescope F 0
  have hcube : transferGridCubeDefect F 0 = wilsonDefect C N p l := by
    simp only [F, wilsonTransferDefectGrid_cube, pow_zero, one_mul]
  have hlast : transferGridDefect3 F 1 1 1 0 ≤ wilsonDefect C N p l := by
    linarith only [ht, hcube, h0, h1, h2]
  have hrect : transferDefectGridSides l 1 1 1 0 =
      transferTimeSides (cubeSides (2*l)) l := by
    have ha : timeAxis = (3 : Axis) := rfl
    have hindex : ∀ a : Axis,
        (if a = 0 then (1 : ℕ) else if a = 1 then 1 else if a = 2 then 1 else 0) =
          (if a = timeAxis then 0 else 1) := by
      rw [ha]
      intro a
      fin_cases a <;> decide
    funext a
    simp only [transferDefectGridSides, transferTimeSides, cubeSides]
    rw [hindex a]
    by_cases h : a = timeAxis <;>
      simp only [h, if_true, if_false, pow_zero, pow_one, one_mul]
  simp only [F, wilsonTransferDefectGrid_dir3, hrect] at hlast
  change wilsonDirectionalDefect C N p (transferTimeSides (cubeSides (2*l)) l)
    timeAxis ≤ wilsonDefect C N p l at hlast
  unfold wilsonDirectionalDefect at hlast
  rw [transferAxisDouble_time_eq, transferTimeSides_time] at hlast
  have hdouble : transferTimeSides (transferTimeSides (cubeSides (2*l)) l) (2*l) =
      transferTimeSides (cubeSides (2*l)) (2*l) := by
    funext a
    by_cases ha : a = timeAxis <;> simp [transferTimeSides, ha]
  rw [hdouble, rectangularWilsonPartition_eq_fixedShapeTraceMoment,
    rectangularWilsonPartition_eq_fixedShapeTraceMoment] at hlast
  have hval : (2*l).val = l.val*2 := by
    change 2*l.val = l.val*2
    omega
  simpa only [hval] using hlast

/-- Total normalized trace excess is decreasing in positive time,
for the same operator and same strictly positive largest eigenvalue. -/
theorem wilsonNormalizedTraceExcess_antitone {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {I : Type*} (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) (ev : I → ℝ)
    (i : I) (hn : ∀ j, 0 ≤ ev j)
    (he : ∀ j, wilsonTransferOperator C N p s (b j) = (ev j : ℂ) • b j)
    (hi : 0 < ev i) (hmax : ∀ j, ev j ≤ ev i)
    (t u : ℕ) (ht : 0 < t) (htu : t ≤ u) :
    wilsonTransferTraceMoment C N p s u / (ev i)^u - 1 ≤
      wilsonTransferTraceMoment C N p s t / (ev i)^t - 1 := by
  let r : I → ℝ := fun j => ev j / ev i
  have hr : ∀ j, 0 ≤ r j := fun j => div_nonneg (hn j) hi.le
  have hr1 : ∀ j, r j ≤ 1 := fun j => (div_le_one hi).mpr (hmax j)
  have hsum (v : ℕ) (hv : 0 < v) :
      HasSum (fun j => r j^v) (wilsonTransferTraceMoment C N p s v / (ev i)^v) := by
    have hs := (wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b ev he v hv).div_const ((ev i)^v)
    simpa only [r, div_pow] using hs
  apply sub_le_sub_right _ 1
  apply hasSum_le _ (hsum u (ht.trans_le htu)) (hsum t ht)
  intro j
  have hu : u = t + (u-t) := by omega
  calc
    r j^u = r j^t * r j^(u-t) := by
      conv_lhs => rw [hu, pow_add]
    _ ≤ r j^t := by
      have hp : r j^(u-t) ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (hr j) (hr1 j) (u-t)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (pow_nonneg (hr j) t)

/-- At half the time extent of the doubled cube, the whole excited
trace weight is at most twice the small defect of the preceding cube. -/
theorem wilsonHalfPeriod_traceExcess_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    (hsmall : wilsonDefect C N p l ≤ (1/2 : ℝ))
    (s : RectangularSides) (hs : s = cubeSides (2*l))
    {I : Type*} (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) (ev : I → ℝ)
    (i : I) (hn : ∀ j, 0 ≤ ev j)
    (he : ∀ j, wilsonTransferOperator C N p s (b j) = (ev j : ℂ) • b j)
    (hi : 0 < ev i) (hmax : ∀ j, ev j ≤ ev i)
    (u : ℕ) (hu : l.val ≤ u) :
    wilsonTransferTraceMoment C N p s u / (ev i)^u - 1 ≤
      2 * wilsonDefect C N p l := by
  subst s
  let S := wilsonTransferTraceMoment C N p (cubeSides (2*l)) l.val
  let Q := wilsonTransferTraceMoment C N p (cubeSides (2*l)) (l.val*2)
  have hx : HasSum (fun j => ev j ^ l.val) S :=
    wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides (2*l)) hβ b ev he l.val l.pos
  have hy : HasSum (fun j => (ev j ^ l.val)^2) Q := by
    simpa only [pow_mul] using
      wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides (2*l)) hβ b ev he
        (l.val*2) (Nat.mul_pos l.pos (by decide))
  obtain ⟨hS,hQ,_,hTail,_⟩ := transferTraceRatio_bound (fun j => ev j ^ l.val)
    S Q (fun j => pow_nonneg (hn j) _) hx hy i (pow_pos hi l.val)
    (fun j => pow_le_pow_left₀ (hn j) (hmax j) l.val)
  have hd : transferLogDefect S Q ≤ wilsonDefect C N p l :=
    wilsonHalfPeriod_logDefect_le_cube C N p l hβ
  rw [← transferLogDefect_exp S Q hS hQ] at hTail
  have hd0 := wilsonDefect_nonneg_of_beta_nonneg C N p l hβ
  have hhalf : S / (ev i)^l.val - 1 ≤ 2 * wilsonDefect C N p l :=
    hTail.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hd) 1).trans
      (transferExp_sub_one_le_two_mul (wilsonDefect C N p l) hd0 hsmall))
  exact (wilsonNormalizedTraceExcess_antitone C N p (cubeSides (2*l)) hβ
    b ev i hn he hi hmax l.val u l.pos hu).trans hhalf

/-- The same one-scale seed controls the shorter trace at every
noninitial dyadic public target. There is no new shorter-trace premise. -/
theorem wilsonPublic_halfPeriod_traceExcess_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^(j+1))
    (hseed : wilsonDefect C N p (base * C.denominator N) ≤ (1/4096 : ℝ))
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i)
    (u : ℕ) (hu : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ u) :
    wilsonTransferTraceMoment C N p (cubeSides (C.period p * C.denominator N)) u /
      (ev i)^u - 1 ≤ (1/1024 : ℝ) * (1/2 : ℝ)^(2^j : ℕ) := by
  let l : ℕ+ := (2 : ℕ+)^j*(base*C.denominator N)
  have hfull : C.period p * C.denominator N = 2*l := by
    rw [hperiod, pow_succ' (2 : ℕ+) j]
    dsimp only [l]
    ac_rfl
  obtain ⟨hs,hd⟩ := wilsonDefect_dyadic_bound C N p
    (base*C.denominator N) hβ hseed j
  have hs' : wilsonDefect C N p l ≤ (1/2 : ℝ) := by
    change wilsonDefect C N p l ≤ (1/4096 : ℝ) at hs
    exact hs.trans (by norm_num)
  have htrace := wilsonHalfPeriod_traceExcess_le C N p l hβ hs'
    (cubeSides (C.period p * C.denominator N)) (congrArg cubeSides hfull)
    b ev i hn he hi hmax u hu
  change 2048 * wilsonDefect C N p l ≤ (1/2 : ℝ)^(2^j : ℕ) at hd
  linarith only [htrace, hd]

/-- The spectral decay for a supplied leading eigenbasis follows from
the very same seed as the shorter-trace estimate. -/
theorem wilsonPublic_eigenbasis_decay_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i)
    (q : I) (hq : q ≠ i) (u : ℕ) :
    (ev q / ev i)^u ≤ Real.exp (-wilsonTransferSeedRate base * ((u : ℝ)*C.mesh N)) := by
  let l : ℕ+ := C.period p * C.denominator N
  have hd := wilsonDefect_public_threshold_of_seed C N p base j hβ hperiod hseed
  have hlog := wilsonDefect_ge_traceLog_of_beta_nonneg C N p l hβ
  have hp := wilsonTransferOperator_logDefect_bound C N p (cubeSides l) hβ
    b ev hn he i hi hmax l.val l.pos (wilsonDefect C N p l) hlog q hq
  have hd' : wilsonDefect C N p l ≤
      transferPhysicalDefectThreshold (wilsonTransferSeedRate base) ((l.val : ℝ)*C.mesh N) := by
    change _ ≤ transferPhysicalDefectThreshold (wilsonTransferSeedRate base)
      ((((C.period p * C.denominator N).val : ℝ))*C.mesh N)
    rw [wilsonTransferPublicSide_mul_mesh C N p]
    exact hd
  have hr := transferRatio_le_exp_of_physicalDefect l (ev q / ev i)
    (wilsonDefect C N p l) (wilsonTransferSeedRate base) (C.mesh N) hp hd'
  exact transferRatio_pow_le_physical_exp (ev q / ev i)
    (wilsonTransferSeedRate base) (C.mesh N) (div_nonneg (hn q) hi.le) hr u

/-- Actual reflected-pair thermal comparison with BOTH errors controlled
by the single small seed. Half the total period must be unmarked.
The countable leading eigenbasis and measurable bounded block mark
are explicit; the public localization and continuum limit are separate. -/
theorem wilsonPublicReflectedPair_thermalComparison_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^(j+1))
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hgap : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ (a+1)+(n+1))
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    |(∫ U, wilsonReflectedPairObservable k a n F hL U
        ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).re -
      transferUncenteredDiagonal P (B (b i)) (n+1)| ≤
      M^2 * (Real.exp (-wilsonTransferSeedRate base * (((a+1 : ℕ) : ℝ)*C.mesh N)) +
        (1/512 : ℝ) * (1/2 : ℝ)^(2^j : ℕ)) := by
  let D := Real.exp (-wilsonTransferSeedRate base * (((a+1 : ℕ) : ℝ)*C.mesh N))
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hdec (q : I) (hq : q ≠ i) : (ev q / ev i)^(a+1) ≤ D :=
    wilsonPublic_eigenbasis_decay_of_seed C N p base (j+1) hβ hperiod hseed
      b ev i hn he hi hmax q hq (a+1)
  have hc := wilsonPublicReflectedPair_thermalComparison C N p hβ
    k a n F hF M hM0 hM hL b ev i hn he hi hmax D hD hdec
  have ht := wilsonPublic_halfPeriod_traceExcess_of_seed C N p base j hβ hperiod hseed
    b ev i hn he hi hmax ((a+1)+(n+1)) hgap
  dsimp only at hc ⊢
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
  change D + 2 * (wilsonTransferTraceMoment C N p (cubeSides (C.period p * C.denominator N))
    ((a+1)+(n+1)) / (ev i)^((a+1)+(n+1)) - 1) ≤
      D + (1/512 : ℝ) * (1/2 : ℝ)^(2^j : ℕ)
  linarith only [ht]

end YangMills

#print axioms YangMills.wilsonHalfPeriod_logDefect_le_cube
#print axioms YangMills.wilsonNormalizedTraceExcess_antitone
#print axioms YangMills.wilsonHalfPeriod_traceExcess_le
#print axioms YangMills.wilsonPublic_halfPeriod_traceExcess_of_seed
#print axioms YangMills.wilsonPublic_eigenbasis_decay_of_seed
#print axioms YangMills.wilsonPublicReflectedPair_thermalComparison_of_seed
ReflectedPair

/-!
# Stage 9L — Half-period trace excess from the preceding cubic defect

Verified baseline: 48170327e0b28b49134d20c3cf796c2acb9e8aba (602 reports).

The last edge of the four-axis telescoping defect doubles time in a
rectangle with spatial sides already doubled. Thus it controls the trace
of the larger spatial transfer operator at half its cubic time period.
All defects and traces here are at the SAME coupling C.beta N p.
The one-scale smallness hypothesis is not discharged by this file.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal

/-- The last term in the cube telescope is the temporal log defect
for the doubled spatial shape, evaluated at half the full period. -/
theorem wilsonHalfPeriod_logDefect_le_cube {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p) :
    transferLogDefect
      (wilsonTransferTraceMoment C N p (cubeSides (2*l)) l.val)
      (wilsonTransferTraceMoment C N p (cubeSides (2*l)) (l.val*2)) ≤
        wilsonDefect C N p l := by
  let F := wilsonTransferDefectGrid C N p l
  have h0 : 0 ≤ transferGridDefect0 F 0 0 0 0 := by
    simp only [F, wilsonTransferDefectGrid_dir0]
    exact wilsonDirectionalDefect_nonneg C N p _ 0 hβ
  have h1 : 0 ≤ transferGridDefect1 F 1 0 0 0 := by
    simp only [F, wilsonTransferDefectGrid_dir1]
    exact wilsonDirectionalDefect_nonneg C N p _ 1 hβ
  have h2 : 0 ≤ transferGridDefect2 F 1 1 0 0 := by
    simp only [F, wilsonTransferDefectGrid_dir2]
    exact wilsonDirectionalDefect_nonneg C N p _ 2 hβ
  have ht : transferGridCubeDefect F 0 =
      8 * transferGridDefect0 F 0 0 0 0 +
      4 * transferGridDefect1 F 1 0 0 0 +
      2 * transferGridDefect2 F 1 1 0 0 +
      transferGridDefect3 F 1 1 1 0 :=
    transferGridCubeDefect_telescope F 0
  have hcube : transferGridCubeDefect F 0 = wilsonDefect C N p l := by
    simp only [F, wilsonTransferDefectGrid_cube, pow_zero, one_mul]
  have hlast : transferGridDefect3 F 1 1 1 0 ≤ wilsonDefect C N p l := by
    linarith only [ht, hcube, h0, h1, h2]
  have hrect : transferDefectGridSides l 1 1 1 0 =
      transferTimeSides (cubeSides (2*l)) l := by
    have ha : timeAxis = (3 : Axis) := rfl
    funext a
    fin_cases a <;> norm_num [transferDefectGridSides, transferTimeSides, cubeSides, ha]
  simp only [F, wilsonTransferDefectGrid_dir3, hrect] at hlast
  change wilsonDirectionalDefect C N p (transferTimeSides (cubeSides (2*l)) l)
    timeAxis ≤ wilsonDefect C N p l at hlast
  unfold wilsonDirectionalDefect at hlast
  rw [transferAxisDouble_time_eq, transferTimeSides_time] at hlast
  have hdouble : transferTimeSides (transferTimeSides (cubeSides (2*l)) l) (2*l) =
      transferTimeSides (cubeSides (2*l)) (2*l) := by
    funext a
    by_cases ha : a = timeAxis <;> simp [transferTimeSides, ha]
  rw [hdouble, rectangularWilsonPartition_eq_fixedShapeTraceMoment,
    rectangularWilsonPartition_eq_fixedShapeTraceMoment] at hlast
  have hval : (2*l).val = l.val*2 := by
    change 2*l.val = l.val*2
    omega
  simpa only [hval] using hlast

/-- Total normalized trace excess is decreasing in positive time,
for the same operator and same strictly positive largest eigenvalue. -/
theorem wilsonNormalizedTraceExcess_antitone {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {I : Type*} (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) (ev : I → ℝ)
    (i : I) (hn : ∀ j, 0 ≤ ev j)
    (he : ∀ j, wilsonTransferOperator C N p s (b j) = (ev j : ℂ) • b j)
    (hi : 0 < ev i) (hmax : ∀ j, ev j ≤ ev i)
    (t u : ℕ) (ht : 0 < t) (htu : t ≤ u) :
    wilsonTransferTraceMoment C N p s u / (ev i)^u - 1 ≤
      wilsonTransferTraceMoment C N p s t / (ev i)^t - 1 := by
  let r : I → ℝ := fun j => ev j / ev i
  have hr : ∀ j, 0 ≤ r j := fun j => div_nonneg (hn j) hi.le
  have hr1 : ∀ j, r j ≤ 1 := fun j => (div_le_one hi).mpr (hmax j)
  have hsum (v : ℕ) (hv : 0 < v) :
      HasSum (fun j => r j^v) (wilsonTransferTraceMoment C N p s v / (ev i)^v) := by
    have hs := (wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b ev he v hv).div_const ((ev i)^v)
    simpa only [r, div_pow] using hs
  apply sub_le_sub_right _ 1
  apply hasSum_le _ (hsum u (ht.trans_le htu)) (hsum t ht)
  intro j
  have hu : u = t + (u-t) := by omega
  calc
    r j^u = r j^t * r j^(u-t) := by
      conv_lhs => rw [hu, pow_add]
    _ ≤ r j^t := by
      have hp : r j^(u-t) ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ (hr j) (hr1 j) (u-t)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (pow_nonneg (hr j) t)

/-- At half the time extent of the doubled cube, the whole excited
trace weight is at most twice the small defect of the preceding cube. -/
theorem wilsonHalfPeriod_traceExcess_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    (hsmall : wilsonDefect C N p l ≤ (1/2 : ℝ))
    (s : RectangularSides) (hs : s = cubeSides (2*l))
    {I : Type*} (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) (ev : I → ℝ)
    (i : I) (hn : ∀ j, 0 ≤ ev j)
    (he : ∀ j, wilsonTransferOperator C N p s (b j) = (ev j : ℂ) • b j)
    (hi : 0 < ev i) (hmax : ∀ j, ev j ≤ ev i)
    (u : ℕ) (hu : l.val ≤ u) :
    wilsonTransferTraceMoment C N p s u / (ev i)^u - 1 ≤
      2 * wilsonDefect C N p l := by
  subst s
  let S := wilsonTransferTraceMoment C N p (cubeSides (2*l)) l.val
  let Q := wilsonTransferTraceMoment C N p (cubeSides (2*l)) (l.val*2)
  have hx : HasSum (fun j => ev j ^ l.val) S :=
    wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides (2*l)) hβ b ev he l.val l.pos
  have hy : HasSum (fun j => (ev j ^ l.val)^2) Q := by
    simpa only [pow_mul] using
      wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides (2*l)) hβ b ev he
        (l.val*2) (Nat.mul_pos l.pos (by decide))
  obtain ⟨hS,hQ,_,hTail,_⟩ := transferTraceRatio_bound (fun j => ev j ^ l.val)
    S Q (fun j => pow_nonneg (hn j) _) hx hy i (pow_pos hi l.val)
    (fun j => pow_le_pow_left₀ (hn j) (hmax j) l.val)
  have hd : transferLogDefect S Q ≤ wilsonDefect C N p l :=
    wilsonHalfPeriod_logDefect_le_cube C N p l hβ
  rw [← transferLogDefect_exp S Q hS hQ] at hTail
  have hd0 := wilsonDefect_nonneg_of_beta_nonneg C N p l hβ
  have hhalf : S / (ev i)^l.val - 1 ≤ 2 * wilsonDefect C N p l :=
    hTail.trans ((sub_le_sub_right (Real.exp_le_exp.mpr hd) 1).trans
      (transferExp_sub_one_le_two_mul (wilsonDefect C N p l) hd0 hsmall))
  exact (wilsonNormalizedTraceExcess_antitone C N p (cubeSides (2*l)) hβ
    b ev i hn he hi hmax l.val u l.pos hu).trans hhalf

/-- The same one-scale seed controls the shorter trace at every
noninitial dyadic public target. There is no new shorter-trace premise. -/
theorem wilsonPublic_halfPeriod_traceExcess_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^(j+1))
    (hseed : wilsonDefect C N p (base * C.denominator N) ≤ (1/4096 : ℝ))
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i)
    (u : ℕ) (hu : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ u) :
    wilsonTransferTraceMoment C N p (cubeSides (C.period p * C.denominator N)) u /
      (ev i)^u - 1 ≤ (1/1024 : ℝ) * (1/2 : ℝ)^(2^j : ℕ) := by
  let l : ℕ+ := (2 : ℕ+)^j*(base*C.denominator N)
  have hfull : C.period p * C.denominator N = 2*l := by
    rw [hperiod, pow_succ' (2 : ℕ+) j]
    dsimp only [l]
    ac_rfl
  obtain ⟨hs,hd⟩ := wilsonDefect_dyadic_bound C N p
    (base*C.denominator N) hβ hseed j
  have hs' : wilsonDefect C N p l ≤ (1/2 : ℝ) := by
    change wilsonDefect C N p l ≤ (1/4096 : ℝ) at hs
    exact hs.trans (by norm_num)
  have htrace := wilsonHalfPeriod_traceExcess_le C N p l hβ hs'
    (cubeSides (C.period p * C.denominator N)) (congrArg cubeSides hfull)
    b ev i hn he hi hmax u hu
  change 2048 * wilsonDefect C N p l ≤ (1/2 : ℝ)^(2^j : ℕ) at hd
  linarith only [htrace, hd]

/-- The spectral decay for a supplied leading eigenbasis follows from
the very same seed as the shorter-trace estimate. -/
theorem wilsonPublic_eigenbasis_decay_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i)
    (q : I) (hq : q ≠ i) (u : ℕ) :
    (ev q / ev i)^u ≤ Real.exp (-wilsonTransferSeedRate base * ((u : ℝ)*C.mesh N)) := by
  let l : ℕ+ := C.period p * C.denominator N
  have hd := wilsonDefect_public_threshold_of_seed C N p base j hβ hperiod hseed
  have hlog := wilsonDefect_ge_traceLog_of_beta_nonneg C N p l hβ
  have hp := wilsonTransferOperator_logDefect_bound C N p (cubeSides l) hβ
    b ev hn he i hi hmax l.val l.pos (wilsonDefect C N p l) hlog q hq
  have hd' : wilsonDefect C N p l ≤
      transferPhysicalDefectThreshold (wilsonTransferSeedRate base) ((l.val : ℝ)*C.mesh N) := by
    change _ ≤ transferPhysicalDefectThreshold (wilsonTransferSeedRate base)
      ((((C.period p * C.denominator N).val : ℝ))*C.mesh N)
    rw [wilsonTransferPublicSide_mul_mesh C N p]
    exact hd
  have hr := transferRatio_le_exp_of_physicalDefect l (ev q / ev i)
    (wilsonDefect C N p l) (wilsonTransferSeedRate base) (C.mesh N) hp hd'
  exact transferRatio_pow_le_physical_exp (ev q / ev i)
    (wilsonTransferSeedRate base) (C.mesh N) (div_nonneg (hn q) hi.le) hr u

/-- Actual reflected-pair thermal comparison with BOTH errors controlled
by the single small seed. Half the total period must be unmarked.
The countable leading eigenbasis and measurable bounded block mark
are explicit; the public localization and continuum limit are separate. -/
theorem wilsonPublicReflectedPair_thermalComparison_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^(j+1))
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hgap : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ (a+1)+(n+1))
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    |(∫ U, wilsonReflectedPairObservable k a n F hL U
        ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).re -
      transferUncenteredDiagonal P (B (b i)) (n+1)| ≤
      M^2 * (Real.exp (-wilsonTransferSeedRate base * (((a+1 : ℕ) : ℝ)*C.mesh N)) +
        (1/512 : ℝ) * (1/2 : ℝ)^(2^j : ℕ)) := by
  let D := Real.exp (-wilsonTransferSeedRate base * (((a+1 : ℕ) : ℝ)*C.mesh N))
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hdec (q : I) (hq : q ≠ i) : (ev q / ev i)^(a+1) ≤ D :=
    wilsonPublic_eigenbasis_decay_of_seed C N p base (j+1) hβ hperiod hseed
      b ev i hn he hi hmax q hq (a+1)
  have hc := wilsonPublicReflectedPair_thermalComparison C N p hβ
    k a n F hF M hM0 hM hL b ev i hn he hi hmax D hD hdec
  have ht := wilsonPublic_halfPeriod_traceExcess_of_seed C N p base j hβ hperiod hseed
    b ev i hn he hi hmax ((a+1)+(n+1)) hgap
  dsimp only at hc ⊢
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
  change D + 2 * (wilsonTransferTraceMoment C N p (cubeSides (C.period p * C.denominator N))
    ((a+1)+(n+1)) / (ev i)^((a+1)+(n+1)) - 1) ≤
      D + (1/512 : ℝ) * (1/2 : ℝ)^(2^j : ℕ)
  linarith only [ht]

end YangMills

#print axioms YangMills.wilsonHalfPeriod_logDefect_le_cube
#print axioms YangMills.wilsonNormalizedTraceExcess_antitone
#print axioms YangMills.wilsonHalfPeriod_traceExcess_le
#print axioms YangMills.wilsonPublic_halfPeriod_traceExcess_of_seed
#print axioms YangMills.wilsonPublic_eigenbasis_decay_of_seed
#print axioms YangMills.wilsonPublicReflectedPair_thermalComparison_of_seed
