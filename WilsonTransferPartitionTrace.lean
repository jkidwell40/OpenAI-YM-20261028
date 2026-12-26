import WilsonTransferPowerTrace

/-!
# Stage 8.6F — Exact periodic Wilson partition function as a power trace

COMPILATION CANDIDATE. Stage 8.6E verified at commit
0550f5cb497c17b1dd54d053c6d89a5d29ec7cbf (238 cumulative axiom reports).

For each feature, use the verified a.e. action of the operator power
to express its moment as a bounded double integral. Fubini and the
symmetry of the product of identical real features reverse the two
variables without assuming symmetry of the iterated kernel. Sum the
finite tensor features, then integrate the exact Taylor expansion
using the already proved summable uniform majorant. The resulting
series is the next chain diagonal. Combine this with the verified
basis-independent trace and the periodic partition function identity.

No new hypothesis beyond nonnegative Wilson coupling, no spectral
assumptions, no replacement of the Wilson kernel by another model.
The trace below is the convergent real basis sum of positive powers
of the actual complex L² transfer operator.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Bounded feature integrals -/

theorem transferTrace_bounded_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (B : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) :
    Integrable f μ := by
  exact (integrable_const (μ := μ) B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hB)

theorem transferTrace_featureMoment_eq_swappedIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (v : X → ℝ) (hv : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1)
    (L : X × X → ℝ) (hL : Measurable L) (M : ℝ) (hM : 0 ≤ M)
    (hLb : ∀ q, ‖L q‖ ≤ M) (u : Lp ℂ 2 μ)
    (hu : ∀ᵐ x ∂μ, u x = ∫ y, (L (x,y) : ℂ) *
      transferRealFeatureL2 μ v hv hb y ∂μ) :
    (⟪transferRealFeatureL2 μ v hv hb, u⟫_ℂ).re =
      ∫ q : X × X, L (q.2,q.1) * (v q.1 * v q.2) ∂μ.prod μ := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let F : X × X → ℝ := fun q => v q.1 * (L q * v q.2)
  have hF : Measurable F :=
    (hv.comp measurable_fst).mul (hL.mul (hv.comp measurable_snd))
  have hi : Integrable F (μ.prod μ) := by
    apply transferTrace_bounded_integrable (μ.prod μ) F hF M
    intro q
    change ‖v q.1 * (L q * v q.2)‖ ≤ M
    rw [norm_mul, norm_mul]
    calc
      _ ≤ 1 * (M * 1) :=
        mul_le_mul (hb q.1)
          (mul_le_mul (hLb q) (hb q.2) (norm_nonneg _) hM)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = M := by ring
  have hc : ⟪transferRealFeatureL2 μ v hv hb, u⟫_ℂ =
      Complex.ofReal (∫ q : X × X, F q ∂μ.prod μ) := by
    rw [transferRealFeatureL2_inner_eq_moment, integral_prod F hi,
      ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
    have hy : (∫ y, (L (x,y) : ℂ) * transferRealFeatureL2 μ v hv hb y ∂μ) =
        Complex.ofReal (∫ y, L (x,y) * v y ∂μ) := by
      rw [← integral_complex_ofReal]
      apply integral_congr_ae
      filter_upwards [transferRealFeatureL2_ae μ v hv hb] with y hy
      rw [hy, Complex.ofReal_mul]
    rw [hy, ← Complex.ofReal_mul]
    simp only [F, integral_const_mul]
  rw [hc, Complex.ofReal_re]
  calc
    (∫ q : X × X, F q ∂μ.prod μ) =
        ∫ q : X × X, F q.swap ∂μ.prod μ :=
      (integral_prod_swap (μ := μ) (ν := μ) F).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      change v q.2 * (L (q.2,q.1) * v q.1) =
        L (q.2,q.1) * (v q.1 * v q.2)
      ring

/-! ## Apply the exact kernel action to each Wilson feature -/

theorem transferWilsonFeatureL2_powerMoment_eq_integral {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m n : ℕ) (k : TransferWilsonTensorIndex g s n) :
    (⟪transferWilsonFeatureL2 C (C.beta N p) hβ s n k,
      ((wilsonTransferOperator C N p s)^(m+1))
        (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)⟫_ℂ).re =
      ∫ q : TransferSpatialLinks g s × TransferSpatialLinks g s,
        wilsonTransferKernelChain C N p s m (q.2,q.1) *
          (transferWilsonAveragedTensor C (C.beta N p) n q.1 k *
            transferWilsonAveragedTensor C (C.beta N p) n q.2 k)
        ∂(transferSpatialPrior C s).prod (transferSpatialPrior C s) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferTrace_featureMoment_eq_swappedIntegral (transferSpatialPrior C s)
    (fun A => transferWilsonAveragedTensor C (C.beta N p) n A k)
    (transferWilsonAveragedTensor_measurable C (C.beta N p) hβ s n k)
    (fun A => transferWilsonAveragedTensor_norm_le_one C (C.beta N p) hβ s n A k)
    (wilsonTransferKernelChain C N p s m)
    (wilsonTransferKernelChain_measurable C N p s m)
    ((Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(m+1))
    (pow_nonneg (Real.exp_pos _).le _)
    (wilsonTransferKernelChain_norm_le C N p s m)
    (((wilsonTransferOperator C N p s)^(m+1))
      (transferWilsonFeatureL2 C (C.beta N p) hβ s n k))
    (wilsonTransferOperator_power_apply_ae C N p s m
      (transferWilsonFeatureL2 C (C.beta N p) hβ s n k))

theorem transferWilsonMixedTraceTerm_power_eq_integral {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m n : ℕ) :
    transferWilsonMixedTraceTerm C N p s hβ ((wilsonTransferOperator C N p s)^(m+1)) n =
      ∫ q : TransferSpatialLinks g s × TransferSpatialLinks g s,
        wilsonTransferKernelChain C N p s m (q.2,q.1) *
          (transferWilsonTaylorCoeff g s (C.beta N p) n *
            transferWilsonAveragedPower C (C.beta N p) n q.1 q.2)
        ∂(transferSpatialPrior C s).prod (transferSpatialPrior C s) := by
  classical
  let X := TransferSpatialLinks g s
  let μ := transferSpatialPrior C s
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure μ := inferInstance
  let L : X × X → ℝ := fun q => wilsonTransferKernelChain C N p s m (q.2,q.1)
  let M := (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(m+1)
  let a := transferWilsonTaylorCoeff g s (C.beta N p) n
  let v : X → TransferWilsonTensorIndex g s n → ℝ :=
    fun A k => transferWilsonAveragedTensor C (C.beta N p) n A k
  let F : TransferWilsonTensorIndex g s n → X × X → ℝ :=
    fun k q => L q * (v q.1 k * v q.2 k)
  have hL : Measurable L := (wilsonTransferKernelChain_measurable C N p s m).comp
    (measurable_snd.prodMk measurable_fst)
  have hM : 0 ≤ M := pow_nonneg (Real.exp_pos _).le _
  have hv (k : TransferWilsonTensorIndex g s n) : Measurable (fun A => v A k) :=
    transferWilsonAveragedTensor_measurable C (C.beta N p) hβ s n k
  have hb (A : X) (k : TransferWilsonTensorIndex g s n) : ‖v A k‖ ≤ 1 :=
    transferWilsonAveragedTensor_norm_le_one C (C.beta N p) hβ s n A k
  have hi (k : TransferWilsonTensorIndex g s n) :
      Integrable (F k) (μ.prod μ) := by
    apply transferTrace_bounded_integrable (μ.prod μ) (F k)
      (hL.mul (((hv k).comp measurable_fst).mul ((hv k).comp measurable_snd))) M
    intro q
    change ‖L q * (v q.1 k * v q.2 k)‖ ≤ M
    rw [norm_mul, norm_mul]
    calc
      _ ≤ M * (1 * 1) :=
        mul_le_mul (wilsonTransferKernelChain_norm_le C N p s m (q.2,q.1))
          (mul_le_mul (hb q.1 k) (hb q.2 k) (norm_nonneg _) zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM
      _ = M := by ring
  unfold transferWilsonMixedTraceTerm
  simp only [transferWilsonFeatureL2_powerMoment_eq_integral]
  change a * (∑ k, ∫ q, F k q ∂μ.prod μ) = _
  rw [← integral_finsetSum Finset.univ (fun k _ => hi k), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  change a * (∑ k, L q * (v q.1 k * v q.2 k)) =
    L q * (a * transferWilsonAveragedPower C (C.beta N p) n q.1 q.2)
  rw [← Finset.mul_sum, transferWilsonAveragedPower_eq_gram C (C.beta N p) hβ s n]
  change a * (L q * (∑ k, v q.1 k * v q.2 k)) =
    L q * (a * (∑ k, v q.1 k * v q.2 k))
  ring

/-! ## Integrate the actual Taylor series against the reversed chain -/

theorem transferWilsonMixedTraceTerm_power_hasSum_chainDiagonal {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m : ℕ) :
    HasSum (transferWilsonMixedTraceTerm C N p s hβ ((wilsonTransferOperator C N p s)^(m+1)))
      (∫ A : TransferSpatialLinks g s,
        wilsonTransferKernelChain C N p s (m+1) (A,A) ∂transferSpatialPrior C s) := by
  let X := TransferSpatialLinks g s
  let μ := transferSpatialPrior C s
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let β := C.beta N p
  let a := transferWilsonTaylorCoeff g s β
  let P : ℕ → X × X → ℝ := fun n q => transferWilsonAveragedPower C β n q.1 q.2
  let K : X × X → ℝ := fun q => wilsonOneStepKernel C N p s q.1 q.2
  let L : X × X → ℝ := fun q => wilsonTransferKernelChain C N p s m (q.2,q.1)
  let E := Real.exp (|β| * transferKernelEnergyBound s)
  let M := E^(m+1)
  let B : ℕ → ℝ := fun n => a n * (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n
  have hL : Measurable L := (wilsonTransferKernelChain_measurable C N p s m).comp
    (measurable_snd.prodMk measurable_fst)
  have hM : 0 ≤ M := pow_nonneg (Real.exp_pos _).le _
  have hLb (q : X × X) : ‖L q‖ ≤ M := wilsonTransferKernelChain_norm_le C N p s m (q.2,q.1)
  have hK : Measurable K := wilsonOneStepKernel_measurable C N p s
  have hKb (q : X × X) : ‖K q‖ ≤ E := by
    change ‖wilsonOneStepKernel C N p s q.1 q.2‖ ≤ E
    rw [Real.norm_eq_abs, abs_of_pos (wilsonOneStepKernel_pos C N p s q.1 q.2)]
    exact (wilsonOneStepKernel_bounds C N p s q.1 q.2).2
  have hB : Summable B := transferWilsonTaylorMajorant_summable g s β
  have hsum := transferHasSum_integral_uniformMajorant (μ.prod μ)
    (fun n q => L q * (a n * P n q)) (fun q => L q * K q)
    (fun n => M * B n)
    (fun n => (hL.mul (measurable_const.mul
      (transferWilsonAveragedPower_measurable C β hβ s n))).aestronglyMeasurable)
    (by
      intro n q
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)]
      exact mul_le_mul (hLb q)
        (mul_le_mul_of_nonneg_left (transferWilsonAveragedPower_norm_le C β hβ s n q.1 q.2)
          (transferWilsonTaylorCoeff_nonneg g s β hβ n))
        (mul_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n) (norm_nonneg _)) hM)
    (hB.hasSum.mul_left M).summable
    (fun q => (wilsonOneStepKernel_hasSum_averagedPowers C N p s hβ q.1 q.2).mul_left (L q))
  have hi : Integrable (fun q => L q * K q) (μ.prod μ) := by
    apply transferTrace_bounded_integrable (μ.prod μ) _ (hL.mul hK) (M * E)
    intro q
    change ‖L q * K q‖ ≤ M * E
    rw [norm_mul]
    exact mul_le_mul (hLb q) (hKb q) (norm_nonneg _) hM
  have hdiag : (∫ q, L q * K q ∂μ.prod μ) =
      ∫ A : X, wilsonTransferKernelChain C N p s (m+1) (A,A) ∂μ := by
    rw [integral_prod _ hi]
    simp only [wilsonTransferKernelChain_succ]
    apply integral_congr_ae
    filter_upwards with A
    apply integral_congr_ae
    filter_upwards with D
    change wilsonTransferKernelChain C N p s m (D,A) * wilsonOneStepKernel C N p s A D =
      wilsonOneStepKernel C N p s A D * wilsonTransferKernelChain C N p s m (D,A)
    exact mul_comm _ _
  rw [hdiag] at hsum
  have hterm (n : ℕ) :
      (∫ q, L q * (a n * P n q) ∂μ.prod μ) =
        transferWilsonMixedTraceTerm C N p s hβ ((wilsonTransferOperator C N p s)^(m+1)) n :=
    (transferWilsonMixedTraceTerm_power_eq_integral C N p s hβ m n).symm
  simpa only [hterm] using hsum

/-! ## Exact trace of every positive power and periodic partition function -/

theorem wilsonTransferOperator_powerTrace_hasSum_chainDiagonal {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m : ℕ) {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (⟪b i, ((wilsonTransferOperator C N p s)^(m+1)) (b i)⟫_ℂ).re)
      (∫ A : TransferSpatialLinks g s, wilsonTransferKernelChain C N p s m (A,A)
        ∂transferSpatialPrior C s) := by
  cases m with
  | zero =>
    simpa only [zero_add, pow_one, wilsonTransferKernelChain_zero] using
      wilsonTransferOperator_basisTrace_hasSum C N p s hβ b
  | succ m =>
    have h := wilsonTransferOperator_powerTrace_hasSum_features C N p s hβ (m+1) b
    rw [(transferWilsonMixedTraceTerm_power_hasSum_chainDiagonal C N p s hβ m).tsum_eq] at h
    exact h

theorem rectangularWilsonPartition_eq_powerTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (⟪b i, ((wilsonTransferOperator C N p s)^((s timeAxis).val)) (b i)⟫_ℂ).re)
      (rectangularWilsonPartition C N p s) := by
  have hm : (s timeAxis).val - 1 + 1 = (s timeAxis).val :=
    Nat.sub_add_cancel (s timeAxis).pos
  rw [rectangularWilsonPartition_eq_chainDiagonal]
  simpa only [hm] using wilsonTransferOperator_powerTrace_hasSum_chainDiagonal C N p s hβ
    ((s timeAxis).val - 1) b

theorem rectangularWilsonPartition_eq_powerTrace {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    rectangularWilsonPartition C N p s =
      ∑' i, (⟪b i, ((wilsonTransferOperator C N p s)^((s timeAxis).val)) (b i)⟫_ℂ).re :=
  (rectangularWilsonPartition_eq_powerTrace_hasSum C N p s hβ b).tsum_eq.symm

theorem rectangularWilsonPartition_powerTrace_exists {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    ∃ (w : Set (WilsonTransferL2 C s)) (b : HilbertBasis w ℂ (WilsonTransferL2 C s)),
      HasSum (fun i => (⟪b i, ((wilsonTransferOperator C N p s)^((s timeAxis).val)) (b i)⟫_ℂ).re)
        (rectangularWilsonPartition C N p s) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ (WilsonTransferL2 C s)
  exact ⟨w, b, rectangularWilsonPartition_eq_powerTrace_hasSum C N p s hβ b⟩

end YangMills

#print axioms YangMills.transferTrace_bounded_integrable
#print axioms YangMills.transferTrace_featureMoment_eq_swappedIntegral
#print axioms YangMills.transferWilsonFeatureL2_powerMoment_eq_integral
#print axioms YangMills.transferWilsonMixedTraceTerm_power_eq_integral
#print axioms YangMills.transferWilsonMixedTraceTerm_power_hasSum_chainDiagonal
#print axioms YangMills.wilsonTransferOperator_powerTrace_hasSum_chainDiagonal
#print axioms YangMills.rectangularWilsonPartition_eq_powerTrace_hasSum
#print axioms YangMills.rectangularWilsonPartition_eq_powerTrace
#print axioms YangMills.rectangularWilsonPartition_powerTrace_exists
