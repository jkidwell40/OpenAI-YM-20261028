import WilsonTransferCubeBootstrap

/-!
# Stage 8.8D — Dyadic propagation and conditional physical-scale decay

COMPILATION CANDIDATE following verified Stage 8.8C (372 audited
declarations), commit ad72d5137c058605b75e6ef40bd35a11af816d6d.

The only analytic smallness premise is the existing OneScaleDefectBound
on the chosen extraction order. Nonnegative bare coupling is explicit.
At each target pair (N,p), the recursion uses ONLY that pair's coupling.
We obtain one physical decay rate independent of cutoff and target
period, and a normalized total excited trace bound at the public period.

The one-scale weak-coupling seed and the continuum correlation/OS/
spectral reconstruction bridge are NOT proved by this file.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 7000000

noncomputable section

namespace YangMills

/-! ## Exact scalar iteration -/

/-- Normalize by 2048, so one iteration is bounded by squaring.
The initial threshold is invariant under the induction. -/
theorem transferDyadicQuadraticBound (d : ℕ → ℝ) (hn : ∀ j, 0 ≤ d j)
    (hseed : d 0 ≤ (1/4096 : ℝ))
    (hstep : ∀ j : ℕ, d j ≤ (1/4096 : ℝ) →
      d (j+1) ≤ 2048 * (d j)^2) :
    ∀ j : ℕ, d j ≤ (1/4096 : ℝ) ∧
      2048 * d j ≤ (1/2 : ℝ) ^ (2^j : ℕ) := by
  intro j
  induction j with
  | zero =>
      refine ⟨hseed, ?_⟩
      norm_num <;> linarith only [hseed]
  | succ j ih =>
      obtain ⟨hsmall,hprev⟩ := ih
      have hq := hstep j hsmall
      have hsq : (d j)^2 ≤ d j / 4096 := by
        have h := mul_nonneg (hn j) (sub_nonneg.mpr hsmall)
        nlinarith only [h]
      have hs : d (j+1) ≤ (1/4096 : ℝ) := by
        linarith only [hq, hsq, hsmall]
      refine ⟨hs, ?_⟩
      calc
        2048 * d (j+1) ≤ (2048 * d j)^2 := by nlinarith only [hq]
        _ ≤ ((1/2 : ℝ) ^ (2^j : ℕ))^2 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (hn j)) hprev 2
        _ = (1/2 : ℝ) ^ (2^(j+1) : ℕ) := by
          rw [← pow_mul, pow_succ (2 : ℕ) j]

/-- Apply the scalar induction to the actual Wilson cube defect at ONE
fixed pair of family indices, not a succession of retuned couplings. -/
theorem wilsonDefect_dyadic_bound {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    (hseed : wilsonDefect C N p l ≤ (1/4096 : ℝ)) (j : ℕ) :
    wilsonDefect C N p ((2 : ℕ+)^j*l) ≤ (1/4096 : ℝ) ∧
      2048 * wilsonDefect C N p ((2 : ℕ+)^j*l) ≤ (1/2 : ℝ) ^ (2^j : ℕ) := by
  let d : ℕ → ℝ := fun j => wilsonDefect C N p ((2 : ℕ+)^j*l)
  have hn (j : ℕ) : 0 ≤ d j :=
    wilsonDefect_nonneg_of_beta_nonneg C N p _ hβ
  have hs : d 0 ≤ (1/4096 : ℝ) := by
    simpa only [d, pow_zero, one_mul] using hseed
  have hstep (j : ℕ) (h : d j ≤ (1/4096 : ℝ)) :
      d (j+1) ≤ 2048 * (d j)^2 := by
    dsimp only [d] at h ⊢
    rw [pow_succ' (2 : ℕ+) j, mul_assoc]
    exact wilsonDefect_cubeDouble_quadratic C N p ((2 : ℕ+)^j*l) hβ h
  exact transferDyadicQuadraticBound d hn hs hstep j

/-! ## Exact conversion to physical units -/

/-- One positive energy rate, determined entirely by the fixed physical
base period, rather than by the microscopic mesh or target index. -/
def wilsonTransferSeedRate (base : ℕ+) : ℝ :=
  Real.log 2 / (base.val : ℝ)

theorem wilsonTransferSeedRate_pos (base : ℕ+) :
    0 < wilsonTransferSeedRate base := by
  unfold wilsonTransferSeedRate
  exact div_pos (Real.log_pos (by norm_num)) (by exact_mod_cast base.pos)

/-- Cast the dyadic physical periods without assuming a coercion rule for
arbitrary PNat powers. -/
theorem transferDyadicPeriod_val (base : ℕ+) (j : ℕ) :
    ((base * (2 : ℕ+)^j).val : ℝ) = (base.val : ℝ) * ((2^j : ℕ) : ℝ) := by
  induction j with
  | zero =>
      rw [pow_zero, mul_one] <;> norm_num
  | succ j ih =>
      rw [pow_succ (2 : ℕ+) j, ← mul_assoc]
      change (↑((base * (2 : ℕ+)^j).val * 2) : ℝ) =
        (base.val : ℝ) * ((2^(j+1) : ℕ) : ℝ)
      simp only [Nat.cast_mul, ih, pow_succ (2 : ℕ) j, mul_assoc]

/-- The scalar double-exponential bound in j is exactly an exponential
bound in physical side length base*2^j. -/
theorem wilsonTransferSeedRate_exp (base : ℕ+) (j : ℕ) :
    Real.exp (-wilsonTransferSeedRate base * ((base * (2 : ℕ+)^j).val : ℝ)) =
      (1/2 : ℝ) ^ (2^j : ℕ) := by
  have hb : (base.val : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt base.pos)
  rw [transferDyadicPeriod_val]
  have harg :
      -wilsonTransferSeedRate base * ((base.val : ℝ) * ((2^j : ℕ) : ℝ)) =
        ((2^j : ℕ) : ℝ) * (-Real.log 2) := by
    unfold wilsonTransferSeedRate
    field_simp [hb] <;> ring
  simp only [harg, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num : 0 < (2 : ℝ)), one_div]

/-- Convert the small dyadic defect into the already verified sufficient
threshold for a positive physical spectral rate. -/
theorem transferDyadicDefect_le_physicalThreshold (base : ℕ+) (j : ℕ) (d : ℝ)
    (hd : 0 ≤ d) (hsmall : d ≤ (1/4096 : ℝ))
    (hdyadic : 2048 * d ≤ (1/2 : ℝ) ^ (2^j : ℕ)) :
    d ≤ transferPhysicalDefectThreshold (wilsonTransferSeedRate base)
      ((base * (2 : ℕ+)^j).val : ℝ) := by
  let t : ℝ := ((base * (2 : ℕ+)^j).val : ℝ)
  let m := wilsonTransferSeedRate base
  have hexp : Real.exp (d/8) - 1 ≤ 2*(d/8) :=
    transferExp_sub_one_le_two_mul (d/8) (by linarith only [hd])
      (by linarith only [hsmall])
  have hrate : Real.exp (-m*t) = (1/2 : ℝ) ^ (2^j : ℕ) :=
    wilsonTransferSeedRate_exp base j
  have hle : Real.exp (d/8) ≤ 1 + Real.exp (-m*t) := by
    rw [hrate]
    linarith only [hexp, hdyadic, hd]
  have hpos : 0 < 1 + Real.exp (-m*t) := by positivity
  have hlog : d/8 ≤ Real.log (1 + Real.exp (-m*t)) := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log hpos]
    exact hle
  change d ≤ 8 * Real.log (1 + Real.exp (-m*t))
  linarith only [hlog]

/-- At the target's actual physical period, a seed evaluated at its SAME
bare coupling supplies the existing physical spectral threshold. -/
theorem wilsonDefect_public_threshold_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base * C.denominator N) ≤ (1/4096 : ℝ)) :
    wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold (wilsonTransferSeedRate base) ((C.period p).val : ℝ) := by
  let l : ℕ+ := base * C.denominator N
  have hs : C.period p * C.denominator N = (2 : ℕ+)^j*l := by
    rw [hperiod]
    dsimp only [l]
    ac_rfl
  obtain ⟨hsmall,hdyadic⟩ := wilsonDefect_dyadic_bound C N p l hβ hseed j
  rw [hs, hperiod]
  exact transferDyadicDefect_le_physicalThreshold base j _
    (wilsonDefect_nonneg_of_beta_nonneg C N p _ hβ) hsmall hdyadic

/-! ## Total normalized trace excess, not just individual eigenvalues -/

/-- The trace-ratio algebra bounds all excited contributions in aggregate
at the cubic period. This is a trace-weight estimate, not a bound for
arbitrary renormalized field insertions. -/
theorem wilsonTransferTraceExcess_le_exp_of_cube_defect {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (m t : ℝ)
    (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C (cubeSides l)))
    (a : ι → ℝ) (hn : ∀ j, 0 ≤ a j)
    (he : ∀ j, wilsonTransferOperator C N p (cubeSides l) (b j) = (a j : ℂ) • b j)
    (i : ι) (hi : 0 < a i) (hmax : ∀ j, a j ≤ a i)
    (hD : wilsonDefect C N p l ≤ transferPhysicalDefectThreshold m t) :
    wilsonTransferTraceMoment C N p (cubeSides l) l.val / (a i)^l.val - 1 ≤
      Real.exp (-m*t) := by
  let S := wilsonTransferTraceMoment C N p (cubeSides l) l.val
  let Q := wilsonTransferTraceMoment C N p (cubeSides l) (l.val*2)
  let R := wilsonTransferTraceRatio C N p (cubeSides l) l.val
  have hx : HasSum (fun j => a j ^ l.val) S :=
    wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides l) hβ b a he l.val l.pos
  have hy : HasSum (fun j => (a j ^ l.val)^2) Q := by
    simpa only [pow_mul] using
      wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides l) hβ b a he
        (l.val*2) (Nat.mul_pos l.pos (by decide))
  obtain ⟨_,_,hR,hTail,_⟩ := transferTraceRatio_bound (fun j => a j ^ l.val)
    S Q (fun j => pow_nonneg (hn j) _) hx hy i (pow_pos hi l.val)
    (fun j => pow_le_pow_left₀ (hn j) (hmax j) l.val)
  change 1 ≤ R at hR
  change S / (a i)^l.val - 1 ≤ R - 1 at hTail
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hlog := wilsonDefect_ge_traceLog_of_beta_nonneg C N p l hβ
  change 8 * Real.log R ≤ wilsonDefect C N p l at hlog
  have hl : Real.log R ≤ wilsonDefect C N p l / 8 := by
    linarith only [hlog]
  have hExp : R ≤ Real.exp (wilsonDefect C N p l / 8) := by
    calc
      R = Real.exp (Real.log R) := (Real.exp_log hRpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hl
  exact hTail.trans ((sub_le_sub_right hExp 1).trans
    (transferPhysicalDefectThreshold_exp_le (wilsonDefect C N p l) m t hD))

/-- Exact output of the finite-lattice analysis at the given public target.
The last clause controls total excited periodic trace weight relative
to the leading eigenvalue. -/
def WilsonPublicSpectralDecayAt {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (m : ℝ) : Prop :=
  let l : ℕ+ := C.period p * C.denominator N
  ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C (cubeSides l)))
    (a : ι → ℝ) (i : ι),
    (∀ j, 0 ≤ a j) ∧
    (∀ j, wilsonTransferOperator C N p (cubeSides l) (b j) = (a j : ℂ) • b j) ∧
    0 < a i ∧ (∀ j, a j ≤ a i) ∧
    (∀ j, j ≠ i → a j / a i ≤ Real.exp (-m * C.mesh N)) ∧
    (∀ j, j ≠ i → a j / a i < 1) ∧
    (∀ j, j ≠ i → ∀ n : ℕ,
      (a j / a i)^n ≤ Real.exp (-m * ((n : ℝ) * C.mesh N))) ∧
    wilsonTransferTraceMoment C N p (cubeSides l) l.val / (a i)^l.val - 1 ≤
      Real.exp (-m * ((C.period p).val : ℝ))

theorem wilsonTransferOperator_public_spectralDecayAt_of_defect {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (m : ℝ) (hm : 0 < m)
    (hβ : 0 ≤ C.beta N p)
    (hD : wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m ((C.period p).val : ℝ)) :
    WilsonPublicSpectralDecayAt C N p m := by
  obtain ⟨ι,b,a,i,hn,he,hi,hmax,hratio,hstrict,hpow⟩ :=
    wilsonTransferOperator_public_physicalDecay_of_defect C N p m hm hβ hD
  exact ⟨ι,b,a,i,hn,he,hi,hmax,hratio,hstrict,hpow,
    wilsonTransferTraceExcess_le_exp_of_cube_defect C N p
      (C.period p * C.denominator N) m ((C.period p).val : ℝ) hβ
      b a hn he i hi hmax hD⟩

/-! ## Consume the existing one-scale hypothesis verbatim -/

/-- One common positive physical rate after a common cutoff, for EVERY
target index of the selected extraction order. The nonnegative coupling
condition is eventual in cutoff, uniformly in target index. -/
theorem wilsonDefect_uniformPhysicalThreshold_of_oneScale {g : GaugeGroup}
    (C : WilsonFamily g) (order : ℕ → ℕ)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k)) :
    ∃ m : ℝ, 0 < m ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ,
        0 ≤ C.beta N (order k) ∧
        wilsonDefect C N (order k) (C.period (order k) * C.denominator N) ≤
          transferPhysicalDefectThreshold m ((C.period (order k)).val : ℝ) := by
  obtain ⟨base,hperiod,N₀,hseed⟩ := hH
  obtain ⟨Nβ,hβ⟩ := hβ
  refine ⟨wilsonTransferSeedRate base, wilsonTransferSeedRate_pos base, max N₀ Nβ, ?_⟩
  intro N hN k
  have hb : 0 ≤ C.beta N (order k) :=
    hβ N ((le_max_right N₀ Nβ).trans hN) k
  obtain ⟨j,hp⟩ := hperiod k
  have hsmall : wilsonDefect C N (order k) (base * C.denominator N) ≤ (1/4096 : ℝ) :=
    (hseed N ((le_max_left N₀ Nβ).trans hN) k).2.2
  exact ⟨hb, wilsonDefect_public_threshold_of_seed C N (order k) base j hb hp hsmall⟩

/-- Main conditional finite-lattice conclusion: one uniform physical
spectral decay rate and total excited trace estimate from the existing
one-scale hypothesis, no constant-beta-across-targets assumption. -/
theorem wilsonTransferOperator_uniform_physicalDecay_of_oneScale {g : GaugeGroup}
    (C : WilsonFamily g) (order : ℕ → ℕ)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k)) :
    ∃ m : ℝ, 0 < m ∧
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ,
        WilsonPublicSpectralDecayAt C N (order k) m := by
  obtain ⟨m,hm,N₀,hD⟩ := wilsonDefect_uniformPhysicalThreshold_of_oneScale C order hH hβ
  refine ⟨m,hm,N₀,?_⟩
  intro N hN k
  obtain ⟨hb,hd⟩ := hD N hN k
  exact wilsonTransferOperator_public_spectralDecayAt_of_defect C N (order k) m hm hb hd

end YangMills

#print axioms YangMills.transferDyadicQuadraticBound
#print axioms YangMills.wilsonDefect_dyadic_bound
#print axioms YangMills.wilsonTransferSeedRate
#print axioms YangMills.wilsonTransferSeedRate_pos
#print axioms YangMills.transferDyadicPeriod_val
#print axioms YangMills.wilsonTransferSeedRate_exp
#print axioms YangMills.transferDyadicDefect_le_physicalThreshold
#print axioms YangMills.wilsonDefect_public_threshold_of_seed
#print axioms YangMills.wilsonTransferTraceExcess_le_exp_of_cube_defect
#print axioms YangMills.WilsonPublicSpectralDecayAt
#print axioms YangMills.wilsonTransferOperator_public_spectralDecayAt_of_defect
#print axioms YangMills.wilsonDefect_uniformPhysicalThreshold_of_oneScale
#print axioms YangMills.wilsonTransferOperator_uniform_physicalDecay_of_oneScale
