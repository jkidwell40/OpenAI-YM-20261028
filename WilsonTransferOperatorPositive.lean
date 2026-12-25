import WilsonTransferKernelPositive
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Stage 8.5G — Positivity of the actual complex L² Wilson operator

COMPILATION CANDIDATE. Stage 8.5F was fully verified at commit
2a8cbedd2f1a1a87683916573594e33318dfc99c (154 axiom reports).

The exact series of Haar-averaged finite Gram kernels is integrated
against arbitrary complex L² vectors, with an integrable majorant.
Each Gram quadratic form is a sum of conjugate-moment times moment.
The resulting nonnegative quadratic form is identified with the actual
previously verified transfer operator, not an auxiliary operator.

No trace-class, trace identity, lattice gap estimate or continuum mass
gap is claimed here.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory TopologicalSpace Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Bounded kernel pairings with arbitrary complex L² vectors -/

def transferL2KernelPair {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 2 μ) (K : X × X → ℝ) (q : X × X) : ℂ :=
  conj (f q.1) * ((K q : ℂ) * f q.2)

def transferL2KernelQuadratic {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 2 μ) (K : X × X → ℝ) : ℂ :=
  ∫ q, transferL2KernelPair μ f K q ∂μ.prod μ

theorem transferL2KernelPair_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 2 μ) (K : X × X → ℝ) (hm : Measurable K) :
    Measurable (transferL2KernelPair μ f K) := by
  have hf : Measurable (fun q : X × X => conj (f q.1)) :=
    Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)
  have hk : Measurable (fun q : X × X => (K q : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hm
  exact hf.mul (hk.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd))

theorem transferL2KernelPair_norm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : Lp ℂ 2 μ) (K : X × X → ℝ)
    (b : ℝ) (hb : 0 ≤ b) (q : X × X) (hK : ‖K q‖ ≤ b) :
    ‖transferL2KernelPair μ f K q‖ ≤ b * (‖f q.1‖^2 + ‖f q.2‖^2) := by
  have hk : ‖(K q : ℂ)‖ ≤ b := by
    rw [Complex.norm_real]
    exact hK
  unfold transferL2KernelPair
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc
    _ ≤ ‖f q.1‖ * (b * ‖f q.2‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hk (norm_nonneg _)) (norm_nonneg _)
    _ = b * (‖f q.1‖ * ‖f q.2‖) := by ring
    _ ≤ b * (‖f q.1‖^2 + ‖f q.2‖^2) := by
      apply mul_le_mul_of_nonneg_left _ hb
      nlinarith [sq_nonneg (‖f q.1‖ - ‖f q.2‖), sq_nonneg ‖f q.1‖, sq_nonneg ‖f q.2‖]

theorem transferL2KernelMajorant_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ) :
    Integrable (fun q : X × X => ‖f q.1‖^2 + ‖f q.2‖^2) (μ.prod μ) := by
  have hf : Integrable (fun x => ‖f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  exact (hf.comp_fst μ).add (hf.comp_snd μ)

theorem transferL2KernelPair_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ)
    (K : X × X → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hm : Measurable K) (hK : ∀ q, ‖K q‖ ≤ b) :
    Integrable (transferL2KernelPair μ f K) (μ.prod μ) := by
  refine ((transferL2KernelMajorant_integrable μ f).const_mul b).mono'
    (transferL2KernelPair_measurable μ f K hm).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun q => transferL2KernelPair_norm_le μ f K b hb q (hK q))

/-! ## Exact finite-feature quadratic form as squared moments -/

theorem transferL2Gram_quadratic_eq_moments {X κ : Type*}
    [MeasurableSpace X] [Fintype κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) (v : X → κ → ℝ)
    (hm : ∀ k, Measurable (fun x => v x k)) (hb : ∀ x k, ‖v x k‖ ≤ 1) :
    transferL2KernelQuadratic μ f (fun q => transferRealGram v q.1 q.2) =
      ∑ k, conj (∫ x, (v x k : ℂ) * f x ∂μ) * (∫ x, (v x k : ℂ) * f x ∂μ) := by
  classical
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  have hterm (k : κ) (q : X × X) :
      transferL2KernelPair μ f (fun z => v z.1 k * v z.2 k) q =
        conj ((v q.1 k : ℂ) * f q.1) * ((v q.2 k : ℂ) * f q.2) := by
    simp only [transferL2KernelPair, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  have hi (k : κ) : Integrable (fun q : X × X =>
      conj ((v q.1 k : ℂ) * f q.1) * ((v q.2 k : ℂ) * f q.2)) (μ.prod μ) := by
    have h := transferL2KernelPair_integrable μ f (fun q => v q.1 k * v q.2 k)
      1 zero_le_one (((hm k).comp measurable_fst).mul ((hm k).comp measurable_snd))
      (by
        intro q
        rw [norm_mul]
        calc
          _ ≤ 1 * 1 := mul_le_mul (hb q.1 k) (hb q.2 k) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul _)
    exact h.congr (Filter.Eventually.of_forall (hterm k))
  have hsum (q : X × X) :
      transferL2KernelPair μ f (fun z => transferRealGram v z.1 z.2) q =
        ∑ k, conj ((v q.1 k : ℂ) * f q.1) * ((v q.2 k : ℂ) * f q.2) := by
    unfold transferL2KernelPair transferRealGram
    push_cast
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [map_mul, Complex.conj_ofReal]
    ring
  unfold transferL2KernelQuadratic
  simp only [hsum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    let m : X → ℂ := fun x => (v x k : ℂ) * f x
    change (∫ q : X × X, conj (m q.1) * m q.2 ∂μ.prod μ) =
      conj (∫ x, m x ∂μ) * (∫ x, m x ∂μ)
    calc
      _ = (∫ x, conj (m x) ∂μ) * (∫ x, m x ∂μ) :=
        integral_prod_mul (μ := μ) (ν := μ) (fun x : X => conj (m x)) m
      _ = _ := congrArg (fun z : ℂ => z * (∫ x, m x ∂μ))
        (integral_conj (μ := μ) (f := m))
  · intro k _
    exact hi k

theorem transferL2Gram_quadratic_nonneg {X κ : Type*}
    [MeasurableSpace X] [Fintype κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : Lp ℂ 2 μ) (v : X → κ → ℝ)
    (hm : ∀ k, Measurable (fun x => v x k)) (hb : ∀ x k, ‖v x k‖ ≤ 1) :
    0 ≤ (transferL2KernelQuadratic μ f (fun q => transferRealGram v q.1 q.2)).re := by
  classical
  rw [transferL2Gram_quadratic_eq_moments μ f v hm hb]
  simp only [Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  let z : ℂ := ∫ x, (v x k : ℂ) * f x ∂μ
  change 0 ≤ (conj z * z).re
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

/-! ## Integrate an infinite series against L² vectors -/

theorem transferL2KernelQuadratic_hasSum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : Lp ℂ 2 μ)
    (K : ℕ → X × X → ℝ) (k : X × X → ℝ) (b : ℕ → ℝ)
    (hb : Summable b) (hb0 : ∀ n, 0 ≤ b n)
    (hmeas : ∀ n, Measurable (K n))
    (hbound : ∀ n q, ‖K n q‖ ≤ b n)
    (hpoint : ∀ q, HasSum (fun n => K n q) (k q)) :
    HasSum (fun n => transferL2KernelQuadratic μ f (K n))
      (transferL2KernelQuadratic μ f k) := by
  let D : X × X → ℝ := fun q => ‖f q.1‖^2 + ‖f q.2‖^2
  have hD : Integrable D (μ.prod μ) := transferL2KernelMajorant_integrable μ f
  have hDsum : Integrable (fun q => ∑' n, b n * D q) (μ.prod μ) := by
    have heq : (fun q => ∑' n, b n * D q) = (fun q => (∑' n, b n) * D q) := by
      funext q
      exact (hb.hasSum.mul_right (D q)).tsum_eq
    rw [heq]
    exact hD.const_mul _
  have hlim (q : X × X) :
      HasSum (fun n => transferL2KernelPair μ f (K n) q) (transferL2KernelPair μ f k q) := by
    have h : HasSum (fun n => (K n q : ℂ)) (k q : ℂ) :=
      Complex.hasSum_ofReal.mpr (hpoint q)
    exact (h.mul_right (f q.2)).mul_left (conj (f q.1))
  unfold transferL2KernelQuadratic
  exact MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n q => b n * D q)
    (fun n => (transferL2KernelPair_measurable μ f (K n) (hmeas n)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall
      (fun q => transferL2KernelPair_norm_le μ f (K n) (b n) (hb0 n) q (hbound n q)))
    (Filter.Eventually.of_forall (fun q => (hb.hasSum.mul_right (D q)).summable))
    hDsum (Filter.Eventually.of_forall hlim)

/-! ## Measurability of the exact Haar-averaged features -/

private theorem transferPositiveGauge_secondCountable (g : GaugeGroup) :
    SecondCountableTopology g.image := by
  letI : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  letI : SecondCountableTopology (UnitaryRepresentation g.n) := by
    change SecondCountableTopology
      (↥(Matrix.unitaryGroup (Fin (g.n + 1)) ℂ :
        Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)))
    infer_instance
  change SecondCountableTopology (↥(g.image : Set (UnitaryRepresentation g.n)))
  infer_instance

private theorem transferPositivePi_opensMeasurable {ι : Type*} [Fintype ι]
    (g : GaugeGroup) : OpensMeasurableSpace (ι → g.image) := by
  letI : Countable ι := inferInstance
  letI : SecondCountableTopology g.image := transferPositiveGauge_secondCountable g
  exact Pi.opensMeasurableSpace

theorem transferWilsonAveragedTensor_measurable {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (k : TransferWilsonTensorIndex g s n) :
    Measurable (fun A : TransferSpatialLinks g s => transferWilsonAveragedTensor C β n A k) := by
  letI : OpensMeasurableSpace (TransferSpatialLinks g s) :=
    transferPositivePi_opensMeasurable g
  exact (transferWilsonAveragedTensor_continuous C β hβ s n k).measurable

theorem transferWilsonAveragedPower_measurable {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) :
    Measurable (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      transferWilsonAveragedPower C β n q.1 q.2) := by
  letI : SecondCountableTopology g.image := transferPositiveGauge_secondCountable g
  letI : SecondCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : OpensMeasurableSpace (TransferSpatialLinks g s) :=
    transferPositivePi_opensMeasurable g
  exact (transferWilsonAveragedPower_continuous C β hβ s n).measurable

theorem transferWilsonAveragedPower_L2_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (f : WilsonTransferL2 C s) :
    0 ≤ (transferL2KernelQuadratic (transferSpatialPrior C s) f
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n]
  exact transferL2Gram_quadratic_nonneg (transferSpatialPrior C s) f
    (fun (A : TransferSpatialLinks g s) (k : TransferWilsonTensorIndex g s n) =>
      transferWilsonAveragedTensor C β n A k)
    (transferWilsonAveragedTensor_measurable C β hβ s n)
    (transferWilsonAveragedTensor_norm_le_one C β hβ s n)

/-! ## The entire Wilson quadratic form -/

theorem wilsonOneStepKernel_L2_quadratic_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (f : WilsonTransferL2 C s) :
    0 ≤ (transferL2KernelQuadratic (transferSpatialPrior C s) f
      (fun q => wilsonOneStepKernel C N p s q.1 q.2)).re := by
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
  have hn (n : ℕ) : 0 ≤ (transferL2KernelQuadratic μ f (fun q => a n * P n q)).re := by
    have heq : transferL2KernelQuadratic μ f (fun q => a n * P n q) =
        (a n : ℂ) * transferL2KernelQuadratic μ f (P n) := by
      unfold transferL2KernelQuadratic
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      simp only [transferL2KernelPair, Complex.ofReal_mul]
      ring
    rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (ha n) (transferWilsonAveragedPower_L2_nonneg C β hβ s n f)
  have hre := Complex.hasSum_re hsum
  rw [← hre.tsum_eq]
  exact tsum_nonneg hn

/-! ## Identify the quadratic form with the concrete bounded operator -/

theorem wilsonTransferOperator_inner_eq_kernelQuadratic {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (f : WilsonTransferL2 C s) :
    ⟪f, wilsonTransferOperator C N p s f⟫_ℂ =
      transferL2KernelQuadratic (transferSpatialPrior C s) f
        (fun q => wilsonOneStepKernel C N p s q.1 q.2) := by
  let μ := transferSpatialPrior C s
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let K : TransferSpatialLinks g s × TransferSpatialLinks g s → ℝ :=
    fun q => wilsonOneStepKernel C N p s q.1 q.2
  let M := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
  have hpair : Integrable (transferL2KernelPair μ f K) (μ.prod μ) := by
    apply transferL2KernelPair_integrable μ f K M (Real.exp_pos _).le
      (wilsonOneStepKernel_measurable C N p s)
    intro q
    change ‖wilsonOneStepKernel C N p s q.1 q.2‖ ≤ M
    rw [Real.norm_eq_abs, abs_of_pos (wilsonOneStepKernel_pos C N p s q.1 q.2)]
    exact (wilsonOneStepKernel_bounds C N p s q.1 q.2).2
  rw [L2.inner_def]
  calc
    _ = ∫ A, (∫ B, (K (A,B) : ℂ) * f B ∂μ) * conj (f A) ∂μ := by
      apply integral_congr_ae
      filter_upwards [wilsonTransferOperator_apply_ae C N p s f] with A hA
      rw [RCLike.inner_apply, hA]
    _ = ∫ A, ∫ B, transferL2KernelPair μ f K (A,B) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with A
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with B
      unfold transferL2KernelPair
      ring
    _ = _ := (integral_prod _ hpair).symm

theorem wilsonTransferOperator_quadratic_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (f : WilsonTransferL2 C s) :
    0 ≤ (⟪f, wilsonTransferOperator C N p s f⟫_ℂ).re := by
  rw [wilsonTransferOperator_inner_eq_kernelQuadratic]
  exact wilsonOneStepKernel_L2_quadratic_nonneg C N p s hβ f

/-- Positivity in Mathlib's standard sense for the actual bounded
complex-linear Wilson transfer operator on its full spatial L². -/
theorem wilsonTransferOperator_isPositive {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) :
    (wilsonTransferOperator C N p s).IsPositive := by
  refine ⟨wilsonTransferOperator_symmetric C N p s, ?_⟩
  intro f
  change 0 ≤ (⟪wilsonTransferOperator C N p s f, f⟫_ℂ).re
  have hs := wilsonTransferOperator_symmetric C N p s f f
  change ⟪wilsonTransferOperator C N p s f, f⟫_ℂ =
    ⟪f, wilsonTransferOperator C N p s f⟫_ℂ at hs
  rw [hs]
  exact wilsonTransferOperator_quadratic_nonneg C N p s hβ f

end YangMills

#print axioms YangMills.transferL2KernelPair
#print axioms YangMills.transferL2KernelQuadratic
#print axioms YangMills.transferL2KernelPair_measurable
#print axioms YangMills.transferL2KernelPair_norm_le
#print axioms YangMills.transferL2KernelMajorant_integrable
#print axioms YangMills.transferL2KernelPair_integrable
#print axioms YangMills.transferL2Gram_quadratic_eq_moments
#print axioms YangMills.transferL2Gram_quadratic_nonneg
#print axioms YangMills.transferL2KernelQuadratic_hasSum
#print axioms YangMills.transferWilsonAveragedTensor_measurable
#print axioms YangMills.transferWilsonAveragedPower_measurable
#print axioms YangMills.transferWilsonAveragedPower_L2_nonneg
#print axioms YangMills.wilsonOneStepKernel_L2_quadratic_nonneg
#print axioms YangMills.wilsonTransferOperator_inner_eq_kernelQuadratic
#print axioms YangMills.wilsonTransferOperator_quadratic_nonneg
#print axioms YangMills.wilsonTransferOperator_isPositive
