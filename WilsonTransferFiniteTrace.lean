import WilsonTransferOperatorPositive
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Stage 8.6A — The positive Wilson operator's finite-trace criterion

COMPILATION CANDIDATE. Stage 8.5G was verified at commit
d4d5b1cbb75ee96e3d5906e3a8df2bb8f8f60a41 (170 axiom reports).

For any finite orthonormal family, Bessel's inequality applied to the
actual Haar-averaged tensor features bounds the sum of operator diagonal
entries by the integral of the Wilson kernel diagonal. The exact Taylor
series and uniform majorant justify the infinite sum in this inequality.

For a positive bounded Hilbert-space operator, a uniform finite bound
on these sums is the usual finite-trace criterion for trace class.
We formalize this criterion explicitly (as a quantified inequality),
not as an assumed trace-class instance or as a finite-dimensional trace.
The exact trace equality, powers and cyclic trace identity are subsequent
obligations.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Bounded real features as genuine complex L² vectors -/

theorem transferRealFeature_memLp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ)
    (hm : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1) :
    MemLp (fun x => (v x : ℂ)) 2 μ := by
  refine (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (1 : ℝ)).mono'
    (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Complex.norm_real]
  exact hb x

def transferRealFeatureL2 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ)
    (hm : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1) : Lp ℂ 2 μ :=
  (transferRealFeature_memLp μ v hm hb).toLp (fun x => (v x : ℂ))

theorem transferRealFeatureL2_ae {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ)
    (hm : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1) :
    ⇑(transferRealFeatureL2 μ v hm hb) =ᵐ[μ] (fun x => (v x : ℂ)) :=
  MemLp.coeFn_toLp (transferRealFeature_memLp μ v hm hb)

theorem transferRealFeatureL2_inner_eq_moment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ)
    (hm : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1) (f : Lp ℂ 2 μ) :
    ⟪transferRealFeatureL2 μ v hm hb, f⟫_ℂ =
      ∫ x, (v x : ℂ) * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [transferRealFeatureL2_ae μ v hm hb] with x hx
  rw [RCLike.inner_apply, hx, Complex.conj_ofReal, mul_comm]

theorem transferRealFeatureL2_norm_sq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ)
    (hm : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1) :
    ‖transferRealFeatureL2 μ v hm hb‖^2 = ∫ x, (v x)^2 ∂μ := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
    transferRealFeatureL2_inner_eq_moment]
  change (∫ x, (v x : ℂ) * transferRealFeatureL2 μ v hm hb x ∂μ).re =
    ∫ x, (v x)^2 ∂μ
  have heq : (∫ x, (v x : ℂ) * transferRealFeatureL2 μ v hm hb x ∂μ) =
      ∫ x, ((v x ^ 2 : ℝ) : ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [transferRealFeatureL2_ae μ v hm hb] with x hx
    rw [hx]
    push_cast
    ring
  rw [heq, integral_complex_ofReal (μ := μ) (f := fun x => (v x)^2), Complex.ofReal_re]

theorem transferRealFeature_square_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (v : X → ℝ)
    (hm : Measurable v) (hb : ∀ x, ‖v x‖ ≤ 1) :
    Integrable (fun x => (v x)^2) μ := by
  letI : IsFiniteMeasure μ := inferInstance
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (hm.pow_const (2 : ℕ)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_pow]
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (v x)) (hb x) 2

/-! ## Bessel's inequality for the exact finite Gram kernel -/

theorem transferL2Gram_finiteTrace_le_diagonal {X κ ι : Type*}
    [MeasurableSpace X] [Fintype κ] [Fintype ι]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (v : X → κ → ℝ) (hm : ∀ k, Measurable (fun x => v x k))
    (hb : ∀ x k, ‖v x k‖ ≤ 1)
    (e : ι → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    (∑ i, (transferL2KernelQuadratic μ (e i)
      (fun q => transferRealGram v q.1 q.2)).re) ≤
      ∫ x, transferRealGram v x x ∂μ := by
  classical
  let w : κ → Lp ℂ 2 μ := fun k =>
    transferRealFeatureL2 μ (fun x => v x k) (hm k) (fun x => hb x k)
  have hw (k : κ) (i : ι) :
      ⟪w k, e i⟫_ℂ = ∫ x, (v x k : ℂ) * e i x ∂μ :=
    transferRealFeatureL2_inner_eq_moment μ (fun x => v x k) (hm k) (fun x => hb x k) (e i)
  have hq (i : ι) : (transferL2KernelQuadratic μ (e i)
      (fun q => transferRealGram v q.1 q.2)).re = ∑ k, ‖⟪w k, e i⟫_ℂ‖^2 := by
    rw [transferL2Gram_quadratic_eq_moments μ (e i) v hm hb]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hw k i]
    let z : ℂ := ⟪w k, e i⟫_ℂ
    change (conj z * z).re = ‖z‖^2
    have hn := RCLike.norm_sq_eq_def (z := z)
    change ‖z‖^2 = z.re * z.re + z.im * z.im at hn
    rw [hn, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hdiag : (∑ k, ‖w k‖^2) = ∫ x, transferRealGram v x x ∂μ := by
    unfold transferRealGram
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      change ‖transferRealFeatureL2 μ (fun x => v x k) (hm k) (fun x => hb x k)‖^2 =
        ∫ x, v x k * v x k ∂μ
      rw [transferRealFeatureL2_norm_sq]
      simp only [pow_two]
    · intro k _
      simpa only [pow_two] using
        transferRealFeature_square_integrable μ (fun x => v x k) (hm k) (fun x => hb x k)
  calc
    _ = ∑ i, ∑ k, ‖⟪w k, e i⟫_ℂ‖^2 := by simp only [hq]
    _ = ∑ k, ∑ i, ‖⟪w k, e i⟫_ℂ‖^2 := Finset.sum_comm
    _ ≤ ∑ k, ‖w k‖^2 := by
      apply Finset.sum_le_sum
      intro k _
      calc
        _ = ∑ i, ‖⟪e i, w k⟫_ℂ‖^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [norm_inner_symm (𝕜 := ℂ) (w k) (e i)]
        _ ≤ ‖w k‖^2 := he.sum_inner_products_le (w k) (s := Finset.univ)
    _ = _ := hdiag

/-! ## The actual Wilson Taylor powers and their diagonal integrals -/

theorem transferWilsonAveragedPower_finiteTrace_le_diagonal {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ)
    {ι : Type*} [Fintype ι] (e : ι → WilsonTransferL2 C s) (he : Orthonormal ℂ e) :
    (∑ i, (transferL2KernelQuadratic (transferSpatialPrior C s) (e i)
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re) ≤
      ∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C β n A A
        ∂transferSpatialPrior C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n]
  exact transferL2Gram_finiteTrace_le_diagonal (transferSpatialPrior C s)
    (fun (A : TransferSpatialLinks g s) (k : TransferWilsonTensorIndex g s n) =>
      transferWilsonAveragedTensor C β n A k)
    (transferWilsonAveragedTensor_measurable C β hβ s n)
    (transferWilsonAveragedTensor_norm_le_one C β hβ s n) e he

theorem transferL2KernelQuadratic_realScale {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 2 μ) (K : X × X → ℝ) (a : ℝ) :
    transferL2KernelQuadratic μ f (fun q => a * K q) =
      (a : ℂ) * transferL2KernelQuadratic μ f K := by
  unfold transferL2KernelQuadratic
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  simp only [transferL2KernelPair, Complex.ofReal_mul]
  ring

/-- Exact sum of the nonnegative quadratic-form terms, rather than only
the nonnegativity of their sum. -/
theorem wilsonTransferOperator_quadratic_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (f : WilsonTransferL2 C s) :
    HasSum (fun n : ℕ => transferWilsonTaylorCoeff g s (C.beta N p) n *
      (transferL2KernelQuadratic (transferSpatialPrior C s) f
        (fun q => transferWilsonAveragedPower C (C.beta N p) n q.1 q.2)).re)
      (⟪f, wilsonTransferOperator C N p s f⟫_ℂ).re := by
  let β := C.beta N p
  let μ := transferSpatialPrior C s
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  let a := transferWilsonTaylorCoeff g s β
  let P : ℕ → TransferSpatialLinks g s × TransferSpatialLinks g s → ℝ :=
    fun n q => transferWilsonAveragedPower C β n q.1 q.2
  let b : ℕ → ℝ := fun n => a n * (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n
  have ha (n : ℕ) : 0 ≤ a n := transferWilsonTaylorCoeff_nonneg g s β hβ n
  have hsum := transferL2KernelQuadratic_hasSum μ f (fun n q => a n * P n q)
    (fun q => wilsonOneStepKernel C N p s q.1 q.2) b
    (transferWilsonTaylorMajorant_summable g s β)
    (fun n => mul_nonneg (ha n) (pow_nonneg (by positivity) n))
    (fun n => measurable_const.mul (transferWilsonAveragedPower_measurable C β hβ s n))
    (by
      intro n q
      rw [norm_mul, Real.norm_of_nonneg (ha n)]
      exact mul_le_mul_of_nonneg_left
        (transferWilsonAveragedPower_norm_le C β hβ s n q.1 q.2) (ha n))
    (fun q => wilsonOneStepKernel_hasSum_averagedPowers C N p s hβ q.1 q.2)
  have hre := Complex.hasSum_re hsum
  rw [wilsonTransferOperator_inner_eq_kernelQuadratic]
  simpa only [transferL2KernelQuadratic_realScale, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, β, μ, a, P] using hre

/- The generic diagonal map is elaborated before specializing it to the
   large dependent type of spatial link configurations. -/
private theorem transferFiniteTrace_measurable_diagonal {X : Type*} [MeasurableSpace X]
    (K : X × X → ℝ) (hK : Measurable K) :
    Measurable (fun x : X => K (x, x)) := by
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  exact hK.comp hd

theorem wilsonOneStepKernel_diagonal_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    Integrable (fun A : TransferSpatialLinks g s => wilsonOneStepKernel C N p s A A)
      (transferSpatialPrior C s) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure (transferSpatialPrior C s) := inferInstance
  let M := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
  have hm : Measurable (fun A : TransferSpatialLinks g s => wilsonOneStepKernel C N p s A A) :=
    transferFiniteTrace_measurable_diagonal
      (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
        wilsonOneStepKernel C N p s q.1 q.2)
      (wilsonOneStepKernel_measurable C N p s)
  refine (integrable_const (μ := transferSpatialPrior C s) M).mono' hm.aestronglyMeasurable ?_
  filter_upwards with A
  rw [Real.norm_eq_abs, abs_of_pos (wilsonOneStepKernel_pos C N p s A A)]
  exact (wilsonOneStepKernel_bounds C N p s A A).2

/-- Integrate the exact kernel series on its diagonal, with one spatial
Haar integration (not the product measure of the diagonal subset). -/
theorem wilsonOneStepKernel_diagonal_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    HasSum (fun n : ℕ => transferWilsonTaylorCoeff g s (C.beta N p) n *
      (∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C (C.beta N p) n A A
        ∂transferSpatialPrior C s))
      (∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
        ∂transferSpatialPrior C s) := by
  let β := C.beta N p
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure (transferSpatialPrior C s) := inferInstance
  have hp (n : ℕ) :
      Measurable (fun A : TransferSpatialLinks g s =>
        transferWilsonAveragedPower C β n A A) :=
    transferFiniteTrace_measurable_diagonal
      (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
        transferWilsonAveragedPower C β n q.1 q.2)
      (transferWilsonAveragedPower_measurable C β hβ s n)
  have hm (n : ℕ) :
      Measurable (fun A : TransferSpatialLinks g s =>
        transferWilsonTaylorCoeff g s β n * transferWilsonAveragedPower C β n A A) :=
    measurable_const.mul (hp n)
  have h := transferHasSum_integral_uniformMajorant (transferSpatialPrior C s)
    (fun n A => transferWilsonTaylorCoeff g s β n * transferWilsonAveragedPower C β n A A)
    (fun A => wilsonOneStepKernel C N p s A A)
    (fun n => transferWilsonTaylorCoeff g s β n *
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n)
    (fun n => (hm n).aestronglyMeasurable)
    (by
      intro n A
      rw [norm_mul, Real.norm_of_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)]
      exact mul_le_mul_of_nonneg_left
        (transferWilsonAveragedPower_norm_le C β hβ s n A A)
        (transferWilsonTaylorCoeff_nonneg g s β hβ n))
    (transferWilsonTaylorMajorant_summable g s β)
    (fun A => wilsonOneStepKernel_hasSum_averagedPowers C N p s hβ A A)
  simpa only [integral_const_mul, β] using h

/-! ## Positive finite-trace criterion for the concrete operator -/

theorem wilsonTransferOperator_finiteTrace_le_diagonal {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} [Fintype ι] (e : ι → WilsonTransferL2 C s) (he : Orthonormal ℂ e) :
    (∑ i, (⟪e i, wilsonTransferOperator C N p s (e i)⟫_ℂ).re) ≤
      ∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
        ∂transferSpatialPrior C s := by
  classical
  let β := C.beta N p
  let a := transferWilsonTaylorCoeff g s β
  let Q : ℕ → ι → ℝ := fun n i =>
    (transferL2KernelQuadratic (transferSpatialPrior C s) (e i)
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re
  have hsum : HasSum (fun n : ℕ => ∑ i, a n * Q n i)
      (∑ i, (⟪e i, wilsonTransferOperator C N p s (e i)⟫_ℂ).re) :=
    hasSum_sum (fun i _ => wilsonTransferOperator_quadratic_hasSum C N p s hβ (e i))
  have hdiag := wilsonOneStepKernel_diagonal_hasSum C N p s hβ
  rw [← hsum.tsum_eq, ← hdiag.tsum_eq]
  refine Summable.tsum_le_tsum (fun n => ?_) hsum.summable hdiag.summable
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (transferWilsonAveragedPower_finiteTrace_le_diagonal C β hβ s n e he)
    (transferWilsonTaylorCoeff_nonneg g s β hβ n)

/-- The positive operator has a single real upper bound on all finite
orthonormal diagonal sums, the usual positive finite-trace criterion. -/
theorem wilsonTransferOperator_positive_finiteTrace {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    (wilsonTransferOperator C N p s).IsPositive ∧
    ∃ M : ℝ, ∀ (m : ℕ) (e : Fin m → WilsonTransferL2 C s), Orthonormal ℂ e →
      (∑ i, (⟪e i, wilsonTransferOperator C N p s (e i)⟫_ℂ).re) ≤ M := by
  refine ⟨wilsonTransferOperator_isPositive C N p s hβ,
    ⟨∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
      ∂transferSpatialPrior C s, ?_⟩⟩
  intro m e he
  exact wilsonTransferOperator_finiteTrace_le_diagonal C N p s hβ e he

end YangMills

#print axioms YangMills.transferRealFeature_memLp
#print axioms YangMills.transferRealFeatureL2
#print axioms YangMills.transferRealFeatureL2_ae
#print axioms YangMills.transferRealFeatureL2_inner_eq_moment
#print axioms YangMills.transferRealFeatureL2_norm_sq
#print axioms YangMills.transferRealFeature_square_integrable
#print axioms YangMills.transferL2Gram_finiteTrace_le_diagonal
#print axioms YangMills.transferWilsonAveragedPower_finiteTrace_le_diagonal
#print axioms YangMills.transferL2KernelQuadratic_realScale
#print axioms YangMills.wilsonTransferOperator_quadratic_hasSum
#print axioms YangMills.wilsonOneStepKernel_diagonal_integrable
#print axioms YangMills.wilsonOneStepKernel_diagonal_hasSum
#print axioms YangMills.wilsonTransferOperator_finiteTrace_le_diagonal
#print axioms YangMills.wilsonTransferOperator_positive_finiteTrace
