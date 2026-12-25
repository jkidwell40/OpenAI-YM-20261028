import WilsonTransferBasisTrace

/-!
# Stage 8.6C — Exact iterated kernels of the Wilson operator powers

COMPILATION CANDIDATE. Stage 8.6B was verified at commit
8bbffd64d36656d2b0bda3453835bb79cbb6499c (193 cumulative axiom reports).

The index n of a kernel chain counts its intermediate integrations:
chain 0 = K, chain n = the kernel of T^(n+1). There is deliberately
no function-valued "identity kernel" at zero operator power.

Prove joint measurability, finite uniform bounds and nonnegativity
of the real chains, and a complex Fubini composition formula for
actual L² representatives. Use the already proved a.e. action of the
actual Wilson operator to identify every positive integer power with
its kernel chain. This stage does not use or assume a trace-of-powers
formula, an equality with the rectangular partition function, or a gap.
No sign assumption on beta is needed for the action of powers.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Generic real kernels on a probability space -/

/-- Compose kernels by an actual integration over the middle variable. -/
def transferKernelConvolution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K L : X × X → ℝ) (q : X × X) : ℝ :=
  ∫ y, K (q.1, y) * L (y, q.2) ∂μ

theorem transferKernelConvolution_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : X × X → ℝ) (hK : Measurable K) (hL : Measurable L) :
    Measurable (transferKernelConvolution μ K L) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  have h1 : Measurable (fun p : (X × X) × X => K (p.1.1, p.2)) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun p : (X × X) × X => L (p.2, p.1.2)) :=
    hL.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := (h1.mul h2).stronglyMeasurable.integral_prod_right' (ν := μ)
  exact h.measurable

theorem transferKernelConvolution_norm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : X × X → ℝ) (b c : ℝ) (hb : 0 ≤ b)
    (hK : ∀ q, ‖K q‖ ≤ b) (hL : ∀ q, ‖L q‖ ≤ c) (q : X × X) :
    ‖transferKernelConvolution μ K L q‖ ≤ b * c := by
  unfold transferKernelConvolution
  calc
    _ ≤ ∫ _ : X, b * c ∂μ := by
      apply norm_integral_le_of_norm_le (integrable_const (μ := μ) (b * c))
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul (hK (q.1, y)) (hL (y, q.2)) (norm_nonneg _) hb
    _ = _ := by simp [integral_const, measureReal_def]

theorem transferKernelConvolution_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K L : X × X → ℝ)
    (hK : ∀ q, 0 ≤ K q) (hL : ∀ q, 0 ≤ L q) (q : X × X) :
    0 ≤ transferKernelConvolution μ K L q := by
  unfold transferKernelConvolution
  exact integral_nonneg (fun y => mul_nonneg (hK (q.1, y)) (hL (y, q.2)))

/-- The chain index is one less than the number of kernel factors. -/
def transferKernelChain {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X × X → ℝ) : ℕ → X × X → ℝ
  | 0 => K
  | n + 1 => transferKernelConvolution μ K (transferKernelChain μ K n)

theorem transferKernelChain_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (hK : Measurable K) (n : ℕ) :
    Measurable (transferKernelChain μ K n) := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    exact transferKernelConvolution_measurable μ K (transferKernelChain μ K n) hK ih

theorem transferKernelChain_norm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : X × X → ℝ) (b : ℝ) (hb : 0 ≤ b) (hK : ∀ q, ‖K q‖ ≤ b) (n : ℕ) :
    ∀ q, ‖transferKernelChain μ K n q‖ ≤ b^(n+1) := by
  induction n with
  | zero => simpa only [transferKernelChain, zero_add, pow_one] using hK
  | succ n ih =>
    intro q
    change ‖transferKernelConvolution μ K (transferKernelChain μ K n) q‖ ≤ b^((n+1)+1)
    rw [pow_succ']
    exact transferKernelConvolution_norm_le μ K (transferKernelChain μ K n)
      b (b^(n+1)) hb hK ih q

theorem transferKernelChain_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : X × X → ℝ) (hK : ∀ q, 0 ≤ K q) (n : ℕ) :
    ∀ q, 0 ≤ transferKernelChain μ K n q := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    exact transferKernelConvolution_nonneg μ K (transferKernelChain μ K n) hK ih

/-! ## Composition on the original complex L², by integrable Fubini -/

/-- Actual L² representatives are L¹ on the probability space. The
product-space integrand is bounded by an integrable constant times |f|.
The result therefore interchanges two honest integrals. -/
theorem transferKernelConvolution_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : X × X → ℝ) (hK : Measurable K) (hL : Measurable L)
    (b c : ℝ) (hb : 0 ≤ b)
    (hKb : ∀ q, ‖K q‖ ≤ b) (hLc : ∀ q, ‖L q‖ ≤ c)
    (f : Lp ℂ 2 μ) (x : X) :
    (∫ y, (K (x, y) : ℂ) * (∫ z, (L (y, z) : ℂ) * f z ∂μ) ∂μ) =
      ∫ z, (transferKernelConvolution μ K L (x, z) : ℂ) * f z ∂μ := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let H : X × X → ℂ := fun q => ((K (x, q.1) : ℂ) * (L q : ℂ)) * f q.2
  have hf : Integrable (fun z => f z) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hk : Measurable (fun q : X × X => (K (x, q.1) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (hK.comp (measurable_const.prodMk measurable_fst))
  have hl : Measurable (fun q : X × X => (L q : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hL
  have hm : Measurable H :=
    (hk.mul hl).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hH : Integrable H (μ.prod μ) := by
    refine ((hf.norm.comp_snd μ).const_mul (b*c)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with q
    change ‖((K (x, q.1) : ℂ) * (L q : ℂ)) * f q.2‖ ≤ (b*c) * ‖f q.2‖
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hKb (x, q.1)) (hLc q) (norm_nonneg _) hb) (norm_nonneg _)
  calc
    _ = ∫ y, ∫ z, H (y, z) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change (K (x, y) : ℂ) * ((L (y, z) : ℂ) * f z) =
        ((K (x, y) : ℂ) * (L (y, z) : ℂ)) * f z
      ring
    _ = ∫ z, ∫ y, H (y, z) ∂μ ∂μ :=
      (integral_prod H hH).symm.trans (integral_prod_symm H hH)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold transferKernelConvolution
      rw [← integral_complex_ofReal (μ := μ) (f := fun y => K (x, y) * L (y, z))]
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      change ((K (x, y) : ℂ) * (L (y, z) : ℂ)) * f z =
        ((K (x, y) * L (y, z) : ℝ) : ℂ) * f z
      rw [Complex.ofReal_mul]

/-! ## Specialize without changing the Wilson kernel or its Haar prior -/

/-- The same kernel as the original one-step construction, iterated by
spatial Haar convolution. The index n represents n+1 transfer steps. -/
def wilsonTransferKernelChain {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (n : ℕ) : TransferSpatialLinks g s × TransferSpatialLinks g s → ℝ :=
  transferKernelChain (transferSpatialPrior C s)
    (fun q => wilsonOneStepKernel C N p s q.1 q.2) n

theorem wilsonTransferKernelChain_zero {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (A B : TransferSpatialLinks g s) :
    wilsonTransferKernelChain C N p s 0 (A, B) = wilsonOneStepKernel C N p s A B :=
  rfl

theorem wilsonTransferKernelChain_succ {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (A B : TransferSpatialLinks g s) :
    wilsonTransferKernelChain C N p s (n+1) (A, B) =
      ∫ D : TransferSpatialLinks g s,
        wilsonOneStepKernel C N p s A D * wilsonTransferKernelChain C N p s n (D, B)
          ∂transferSpatialPrior C s :=
  rfl

theorem wilsonTransferKernelChain_measurable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (n : ℕ) :
    Measurable (wilsonTransferKernelChain C N p s n) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferKernelChain_measurable (transferSpatialPrior C s)
    (fun q => wilsonOneStepKernel C N p s q.1 q.2) (wilsonOneStepKernel_measurable C N p s) n

theorem wilsonTransferKernelChain_norm_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
    ‖wilsonTransferKernelChain C N p s n q‖ ≤
      (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(n+1) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferKernelChain_norm_le (transferSpatialPrior C s)
    (fun q => wilsonOneStepKernel C N p s q.1 q.2)
    (Real.exp (|C.beta N p| * transferKernelEnergyBound s)) (Real.exp_pos _).le
    (by
      intro r
      rw [Real.norm_eq_abs, abs_of_pos (wilsonOneStepKernel_pos C N p s r.1 r.2)]
      exact (wilsonOneStepKernel_bounds C N p s r.1 r.2).2) n q

theorem wilsonTransferKernelChain_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
    0 ≤ wilsonTransferKernelChain C N p s n q :=
  transferKernelChain_nonneg (transferSpatialPrior C s)
    (fun r => wilsonOneStepKernel C N p s r.1 r.2)
    (fun r => (wilsonOneStepKernel_pos C N p s r.1 r.2).le) n q

theorem wilsonTransferKernelChain_diagonal_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (n : ℕ) :
    Integrable (fun A : TransferSpatialLinks g s => wilsonTransferKernelChain C N p s n (A, A))
      (transferSpatialPrior C s) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure (transferSpatialPrior C s) := inferInstance
  have hm : Measurable (fun A : TransferSpatialLinks g s =>
      wilsonTransferKernelChain C N p s n (A, A)) :=
    (wilsonTransferKernelChain_measurable C N p s n).comp (measurable_id.prodMk measurable_id)
  refine (integrable_const (μ := transferSpatialPrior C s)
    ((Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(n+1))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with A
  exact wilsonTransferKernelChain_norm_le C N p s n (A, A)

/-! ## Main identification: actual operator powers, not a proxy operator -/

theorem wilsonTransferOperator_power_apply_ae {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (n : ℕ) (f : WilsonTransferL2 C s) :
    ∀ᵐ A ∂transferSpatialPrior C s, (((wilsonTransferOperator C N p s)^(n+1)) f) A =
      ∫ B : TransferSpatialLinks g s, (wilsonTransferKernelChain C N p s n (A, B) : ℂ) * f B
        ∂transferSpatialPrior C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  induction n with
  | zero =>
    simpa only [zero_add, pow_one, wilsonTransferKernelChain_zero] using
      wilsonTransferOperator_apply_ae C N p s f
  | succ n ih =>
    let T := wilsonTransferOperator C N p s
    let u : WilsonTransferL2 C s := (T^(n+1)) f
    have hpow : (T^(n.succ+1)) f = T u := by
      change (T^((n+1)+1)) f = T ((T^(n+1)) f)
      simp only [pow_succ', mul_apply_eq_comp]
    let K : TransferSpatialLinks g s × TransferSpatialLinks g s → ℝ :=
      fun q => wilsonOneStepKernel C N p s q.1 q.2
    let L := wilsonTransferKernelChain C N p s n
    let M := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
    have hKb (q : TransferSpatialLinks g s × TransferSpatialLinks g s) : ‖K q‖ ≤ M := by
      change ‖wilsonOneStepKernel C N p s q.1 q.2‖ ≤ M
      rw [Real.norm_eq_abs, abs_of_pos (wilsonOneStepKernel_pos C N p s q.1 q.2)]
      exact (wilsonOneStepKernel_bounds C N p s q.1 q.2).2
    have hu : ∀ᵐ B ∂transferSpatialPrior C s, u B =
        ∫ D : TransferSpatialLinks g s, (L (B, D) : ℂ) * f D ∂transferSpatialPrior C s := ih
    filter_upwards [wilsonTransferOperator_apply_ae C N p s u] with A hA
    change ((T^(n.succ+1)) f) A = _
    rw [hpow]
    calc
      _ = ∫ B : TransferSpatialLinks g s, (K (A, B) : ℂ) * u B ∂transferSpatialPrior C s := hA
      _ = ∫ B : TransferSpatialLinks g s, (K (A, B) : ℂ) *
          (∫ D : TransferSpatialLinks g s, (L (B, D) : ℂ) * f D ∂transferSpatialPrior C s)
            ∂transferSpatialPrior C s :=
        wilsonTransferIntegral_congr_ae C N p s A hu
      _ = _ :=
        transferKernelConvolution_apply (transferSpatialPrior C s) K L
          (wilsonOneStepKernel_measurable C N p s) (wilsonTransferKernelChain_measurable C N p s n)
          M (M^(n+1)) (Real.exp_pos _).le hKb
          (wilsonTransferKernelChain_norm_le C N p s n) f A

end YangMills

#print axioms YangMills.transferKernelConvolution
#print axioms YangMills.transferKernelConvolution_measurable
#print axioms YangMills.transferKernelConvolution_norm_le
#print axioms YangMills.transferKernelConvolution_nonneg
#print axioms YangMills.transferKernelChain
#print axioms YangMills.transferKernelChain_measurable
#print axioms YangMills.transferKernelChain_norm_le
#print axioms YangMills.transferKernelChain_nonneg
#print axioms YangMills.transferKernelConvolution_apply
#print axioms YangMills.wilsonTransferKernelChain
#print axioms YangMills.wilsonTransferKernelChain_zero
#print axioms YangMills.wilsonTransferKernelChain_succ
#print axioms YangMills.wilsonTransferKernelChain_measurable
#print axioms YangMills.wilsonTransferKernelChain_norm_le
#print axioms YangMills.wilsonTransferKernelChain_nonneg
#print axioms YangMills.wilsonTransferKernelChain_diagonal_integrable
#print axioms YangMills.wilsonTransferOperator_power_apply_ae
