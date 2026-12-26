import WilsonTransferSpectrum

/-!
# Stage 8.7C — Leading eigenvalue and quantitative trace-ratio bound

COMPILATION CANDIDATE. Stage 8.7B verified at commit
b8b554a6c575aa3dbad5bafbf19ebc298cbdb635 (267 cumulative audits).

The nonnegative eigenvalue family is summable, with strictly positive
one-step trace. A largest positive eigenvalue is attained. For the same
operator, let S = Tr(T^m), Q = Tr(T^(2m)), m > 0. With leading basis
index i and any j ≠ i, the inequality
    (a j / a i)^m ≤ S^2 / Q - 1
follows from Q ≤ (a i)^m * S and (a i)^m + (a j)^m ≤ S.

All moments below hold the spatial geometry and coupling fixed. The
conditional defect bound does not supply a small defect, compare
different spatial tori, or assert uniform lattice/continuum mass gap.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Topology

/-! ## Generic nonnegative summable eigenvalue families -/

theorem transferPositiveSum_exists_pos {ι : Type*}
    (a : ι → ℝ) (S : ℝ) (hn : ∀ i, 0 ≤ a i)
    (ha : HasSum a S) (hS : 0 < S) : ∃ i, 0 < a i := by
  by_contra! h
  have hz (i : ι) : a i = 0 := le_antisymm (h i) (hn i)
  have hzero : S = 0 := by
    rw [← ha.tsum_eq]
    simp only [hz, tsum_zero]
  linarith

/-- A summable nonnegative family with positive total attains a positive maximum,
even when the index type includes an arbitrary zero eigenspace. -/
theorem transferPositiveSum_exists_leading {ι : Type*}
    (a : ι → ℝ) (S : ℝ) (hn : ∀ i, 0 ≤ a i)
    (ha : HasSum a S) (hS : 0 < S) :
    ∃ i, 0 < a i ∧ ∀ j, a j ≤ a i := by
  classical
  obtain ⟨k, hk⟩ := transferPositiveSum_exists_pos a S hn ha hS
  have he : ∀ᶠ j in cofinite, a j < a k :=
    ha.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds hk)
  have hf : {j : ι | a k ≤ a j}.Finite := by
    simpa only [Filter.eventually_cofinite, not_lt] using he
  let F := hf.toFinset
  have hkF : k ∈ F := by simp [F]
  obtain ⟨i, hiF, hiMax⟩ := F.exists_max_image a ⟨k, hkF⟩
  have hki : a k ≤ a i := hiMax k hkF
  refine ⟨i, hk.trans_le hki, ?_⟩
  intro j
  by_cases hj : j ∈ F
  · exact hiMax j hj
  · have hnot : ¬ a k ≤ a j := by simpa [F] using hj
    exact (le_of_lt (lt_of_not_ge hnot)).trans hki

/-- A trace-ratio inequality for a nonnegative summable family and its
squares. No assumption of simple largest eigenvalue or finite rank. -/
theorem transferTraceRatio_bound {ι : Type*}
    (x : ι → ℝ) (S Q : ℝ) (hn : ∀ j, 0 ≤ x j)
    (hx : HasSum x S) (hy : HasSum (fun j => x j ^ 2) Q)
    (i : ι) (hi : 0 < x i) (hmax : ∀ j, x j ≤ x i) :
    0 < S ∧ 0 < Q ∧ 1 ≤ S^2 / Q ∧
      S / x i - 1 ≤ S^2 / Q - 1 ∧
      (∀ j, j ≠ i → x j / x i ≤ S^2 / Q - 1) := by
  classical
  have hMS : x i ≤ S := le_hasSum hx i (fun j _ => hn j)
  have hS : 0 < S := hi.trans_le hMS
  have hMQ : x i ^ 2 ≤ Q :=
    le_hasSum hy i (fun j _ => sq_nonneg (x j))
  have hQ : 0 < Q := (pow_pos hi 2).trans_le hMQ
  have hle : Q ≤ x i * S := by
    apply hasSum_le _ hy (hx.mul_left (x i))
    intro j
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hmax j) (hn j)
  have hquot : S / x i ≤ S^2 / Q := by
    apply (div_le_div_iff₀ hi hQ).2
    calc
      S * Q ≤ S * (x i * S) := mul_le_mul_of_nonneg_left hle hS.le
      _ = S^2 * x i := by ring
  have hone : 1 ≤ S / x i := by
    apply (le_div_iff₀ hi).2
    simpa only [one_mul] using hMS
  refine ⟨hS, hQ, hone.trans hquot, sub_le_sub_right hquot 1, ?_⟩
  intro j hj
  have hpair : x j + x i ≤ S := by
    simpa only [Finset.sum_pair hj] using
      (sum_le_hasSum ({j, i} : Finset ι) (fun k _ => hn k) hx)
  have hdiv := div_le_div_of_nonneg_right hpair hi.le
  rw [add_div, div_self (ne_of_gt hi)] at hdiv
  have htail : x j / x i ≤ S / x i - 1 := by linarith
  exact htail.trans (sub_le_sub_right hquot 1)

/-! ## Actual fixed-operator Wilson trace moments -/

/-- For m > 0, this is the trace of the m-th power of the same Wilson
transfer operator (the chain index counts intermediate integrations).
The value at m = 0 is a placeholder and is not used as a trace. -/
def wilsonTransferTraceMoment {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    ∫ A : TransferSpatialLinks g s, wilsonTransferKernelChain C N p s (m-1) (A,A)
      ∂transferSpatialPrior C s

theorem rectangularWilsonPartition_eq_traceMoment {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p s =
      wilsonTransferTraceMoment C N p s (s timeAxis).val := by
  rw [wilsonTransferTraceMoment, if_neg (Nat.ne_of_gt (s timeAxis).pos)]
  exact rectangularWilsonPartition_eq_chainDiagonal C N p s

/-- Integrate a uniform strictly positive lower bound against a probability
measure. Keep measure-theoretic elaboration generic, then instantiate it
with the already verified integrability of the Wilson diagonal. -/
private theorem transferTraceIntegral_pos_of_lower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) (l : ℝ)
    (hf : Integrable f μ) (hl : 0 < l) (h : ∀ x, l ≤ f x) :
    0 < ∫ x, f x ∂μ := by
  have hle : l ≤ ∫ x, f x ∂μ := by
    calc
      l = ∫ _x : X, l ∂μ := by simp [integral_const, measureReal_def]
      _ ≤ _ := integral_mono (integrable_const _) hf h
  exact hl.trans_le hle

theorem wilsonTransferTraceMoment_one_pos {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    0 < wilsonTransferTraceMoment C N p s 1 := by
  rw [wilsonTransferTraceMoment, if_neg (by decide : (1 : ℕ) ≠ 0), Nat.sub_self]
  simp only [wilsonTransferKernelChain_zero]
  letI : IsProbabilityMeasure (transferSpatialPrior C s) :=
    transferSpatialPrior_probability C s
  exact transferTraceIntegral_pos_of_lower (transferSpatialPrior C s)
    (fun A : TransferSpatialLinks g s => wilsonOneStepKernel C N p s A A)
    (Real.exp (-(|C.beta N p| * transferKernelEnergyBound s)))
    (wilsonOneStepKernel_diagonal_integrable C N p s)
    (Real.exp_pos _)
    (fun A => (wilsonOneStepKernel_bounds C N p s A A).1)

theorem wilsonTransferTraceMoment_eigenvalue_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ)
    (he : ∀ i, wilsonTransferOperator C N p s (b i) = (a i : ℂ) • b i)
    (m : ℕ) (hm : 0 < m) :
    HasSum (fun i => a i ^ m) (wilsonTransferTraceMoment C N p s m) := by
  let T := wilsonTransferOperator C N p s
  have hdiag (i : ι) : (⟪b i, (T^m) (b i)⟫_ℂ).re = a i ^ m := by
    have hp := transferEigenvector_pow T (b i) (a i : ℂ) (he i) m
    rw [transferUnitEigenvector_inner (T^m) (b i) ((a i : ℂ)^m)
      (b.orthonormal.norm_eq_one i) hp, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hstep : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have h : HasSum (fun i => (⟪b i, (T^m) (b i)⟫_ℂ).re)
      (wilsonTransferTraceMoment C N p s m) := by
    rw [wilsonTransferTraceMoment, if_neg (Nat.ne_of_gt hm)]
    simpa only [hstep, T] using
      wilsonTransferOperator_powerTrace_hasSum_chainDiagonal C N p s hβ (m-1) b
  simpa only [hdiag] using h

/-- A complete actual eigenbasis with a largest, strictly positive eigenvalue. -/
theorem wilsonTransferOperator_leadingEigenbasis_exists {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ) (i : ι),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, wilsonTransferOperator C N p s (b j) = (a j : ℂ) • b j) ∧
      0 < a i ∧ (∀ j, a j ≤ a i) := by
  obtain ⟨ι,b,a,hn,he⟩ := wilsonTransferOperator_positiveEigenbasis_exists C N p s hβ
  have ha : HasSum a (wilsonTransferTraceMoment C N p s 1) := by
    simpa only [pow_one] using
      wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b a he 1 (by decide)
  obtain ⟨i,hi,hmax⟩ := transferPositiveSum_exists_leading a _ hn ha
    (wilsonTransferTraceMoment_one_pos C N p s)
  exact ⟨ι,b,a,i,hn,he,hi,hmax⟩

/-- The exact moment ratio for one operator with the coupling and spatial
geometry unchanged, for positive m. -/
def wilsonTransferTraceRatio {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (m : ℕ) : ℝ :=
  (wilsonTransferTraceMoment C N p s m)^2 / wilsonTransferTraceMoment C N p s (m*2)

theorem wilsonTransferOperator_traceRatio_bound {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ)
    (hn : ∀ j, 0 ≤ a j)
    (he : ∀ j, wilsonTransferOperator C N p s (b j) = (a j : ℂ) • b j)
    (i : ι) (hi : 0 < a i) (hmax : ∀ j, a j ≤ a i)
    (m : ℕ) (hm : 0 < m) :
    0 < wilsonTransferTraceMoment C N p s m ∧
    0 < wilsonTransferTraceMoment C N p s (m*2) ∧
    1 ≤ wilsonTransferTraceRatio C N p s m ∧
    (∀ j, j ≠ i → (a j / a i)^m ≤ wilsonTransferTraceRatio C N p s m - 1) := by
  let S := wilsonTransferTraceMoment C N p s m
  let Q := wilsonTransferTraceMoment C N p s (m*2)
  have hx : HasSum (fun j => a j ^ m) S :=
    wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b a he m hm
  have hy : HasSum (fun j => (a j ^ m)^2) Q := by
    simpa only [pow_mul] using
      wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b a he (m*2)
        (Nat.mul_pos hm (by decide))
  obtain ⟨hS,hQ,hR,_,hb⟩ := transferTraceRatio_bound (fun j => a j ^ m)
    S Q (fun j => pow_nonneg (hn j) m) hx hy i (pow_pos hi m)
    (fun j => pow_le_pow_left₀ (hn j) (hmax j) m)
  refine ⟨hS,hQ,hR,?_⟩
  intro j hj
  rw [div_pow]
  exact hb j hj

/-- Conditional conversion from a logarithmic defect bound to an eigenvalue
ratio estimate. The defect bound itself is not an assumption-free theorem. -/
theorem wilsonTransferOperator_logDefect_bound {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ)
    (hn : ∀ j, 0 ≤ a j)
    (he : ∀ j, wilsonTransferOperator C N p s (b j) = (a j : ℂ) • b j)
    (i : ι) (hi : 0 < a i) (hmax : ∀ j, a j ≤ a i)
    (m : ℕ) (hm : 0 < m) (D : ℝ)
    (hD : 8 * Real.log (wilsonTransferTraceRatio C N p s m) ≤ D) :
    ∀ j, j ≠ i → (a j / a i)^m ≤ Real.exp (D/8) - 1 := by
  obtain ⟨_,_,hR,hb⟩ := wilsonTransferOperator_traceRatio_bound C N p s hβ
    b a hn he i hi hmax m hm
  let R := wilsonTransferTraceRatio C N p s m
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hl : Real.log R ≤ D/8 := by
    change 8 * Real.log R ≤ D at hD
    linarith
  have hexp : R ≤ Real.exp (D/8) := by
    calc
      R = Real.exp (Real.log R) := (Real.exp_log hRpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hl
  intro j hj
  exact (hb j hj).trans (sub_le_sub_right hexp 1)

end YangMills

#print axioms YangMills.transferPositiveSum_exists_pos
#print axioms YangMills.transferPositiveSum_exists_leading
#print axioms YangMills.transferTraceRatio_bound
#print axioms YangMills.wilsonTransferTraceMoment
#print axioms YangMills.rectangularWilsonPartition_eq_traceMoment
#print axioms YangMills.wilsonTransferTraceMoment_one_pos
#print axioms YangMills.wilsonTransferTraceMoment_eigenvalue_hasSum
#print axioms YangMills.wilsonTransferOperator_leadingEigenbasis_exists
#print axioms YangMills.wilsonTransferTraceRatio
#print axioms YangMills.wilsonTransferOperator_traceRatio_bound
#print axioms YangMills.wilsonTransferOperator_logDefect_bound
