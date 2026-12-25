import WilsonTransferRegularity

/-!
# Stage 8.5B — The concrete complex L² Wilson transfer operator (Fix 1)

COMPILATION CANDIDATE. Stage 8.5A was fully verified at commit
49978b4d6fe09d17c872c629ea039547754c7be1.

Construct a continuous complex-linear integral operator on Mathlib's actual
L² of the original normalized spatial Haar prior. Derive its norm bound,
almost-everywhere action, and self-adjointness by Fubini and kernel symmetry.
No sign condition on beta is needed for these statements.

Self-adjointness and pointwise positive kernel values are not the
positive-semidefinite operator theorem. Hilbert-Schmidt operator status,
trace class, periodic operator trace identity, and mass gap remain separate.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

namespace YangMills
open MeasureTheory TopologicalSpace Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

/-! ## Generic bounded-kernel construction (no operator axioms) -/

private structure TransferBoundedRealKernel (X : Type*) [MeasurableSpace X] where
  eval : X × X → ℝ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  measurable_eval : Measurable eval
  abs_le_bound : ∀ q, |eval q| ≤ bound

section BoundedKernel

variable {X : Type*} [MeasurableSpace X]

private theorem transferBoundedKernel_complex_measurable (K : TransferBoundedRealKernel X) :
    Measurable (fun q : X × X => (K.eval q : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp K.measurable_eval

private theorem transferBoundedKernel_complex_bound (K : TransferBoundedRealKernel X) (q : X × X) :
    ‖(K.eval q : ℂ)‖ ≤ K.bound := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact K.abs_le_bound q

variable (μ : Measure X) [hμ : IsProbabilityMeasure μ]
include hμ

/-- On a probability space, L² embeds in L¹ with norm at most one. -/
private theorem transferL2_integral_norm_le (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have h1 : MemLp (fun x => f x) 1 μ :=
    (Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let f1 : Lp ℂ 1 μ := h1.toLp (fun x => f x)
  calc
    (∫ x, ‖f x‖ ∂μ) = ∫ x, ‖f1 x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp h1] with x hx
      change f1 x = f x at hx
      rw [hx]
    _ = ‖f1‖ := (L1.norm_eq_integral_norm f1).symm
    _ = (eLpNorm (fun x => f x) 1 μ).toReal := Lp.norm_toLp _ h1
    _ ≤ ‖f‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp f).2)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (Lp.aestronglyMeasurable f))

/-- The pointwise formula applied to Mathlib's chosen measurable L² representative. -/
private def transferKernelApply (K : TransferBoundedRealKernel X) (f : Lp ℂ 2 μ)
    (x : X) : ℂ :=
  ∫ y, (K.eval (x, y) : ℂ) * f y ∂μ

private theorem transferKernelSection_integrable (K : TransferBoundedRealKernel X)
    (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => (K.eval (x, y) : ℂ) * f y) μ := by
  have hf : Integrable (fun y => f y) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hk : Measurable (fun y : X => (K.eval (x, y) : ℂ)) :=
    (transferBoundedKernel_complex_measurable K).comp (measurable_const.prodMk measurable_id)
  refine (hf.norm.const_mul K.bound).mono'
    (hk.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (transferBoundedKernel_complex_bound K (x, y))
    (norm_nonneg _)

private theorem transferKernelApply_stronglyMeasurable (K : TransferBoundedRealKernel X)
    (f : Lp ℂ 2 μ) : StronglyMeasurable (transferKernelApply μ K f) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  have hm : Measurable (fun q : X × X => (K.eval q : ℂ) * f q.2) :=
    (transferBoundedKernel_complex_measurable K).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'

private theorem transferKernelApply_bound (K : TransferBoundedRealKernel X)
    (f : Lp ℂ 2 μ) (x : X) : ‖transferKernelApply μ K f x‖ ≤ K.bound * ‖f‖ := by
  have hf : Integrable (fun y => f y) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  unfold transferKernelApply
  calc
    _ ≤ ∫ y, K.bound * ‖f y‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.const_mul K.bound)
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (transferBoundedKernel_complex_bound K (x, y))
        (norm_nonneg _)
    _ = K.bound * (∫ y, ‖f y‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (transferL2_integral_norm_le μ f) K.bound_nonneg

private theorem transferKernelApply_memLp (K : TransferBoundedRealKernel X)
    (f : Lp ℂ 2 μ) : MemLp (transferKernelApply μ K f) 2 μ := by
  refine (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (K.bound * ‖f‖)).mono'
    (transferKernelApply_stronglyMeasurable μ K f).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (transferKernelApply_bound μ K f)

/-- Take the equivalence class of the integral, not a pointwise function space. -/
private def transferKernelLp (K : TransferBoundedRealKernel X) (f : Lp ℂ 2 μ) :
    Lp ℂ 2 μ :=
  (transferKernelApply_memLp μ K f).toLp (transferKernelApply μ K f)

private theorem transferKernelLp_ae (K : TransferBoundedRealKernel X) (f : Lp ℂ 2 μ) :
    ⇑(transferKernelLp μ K f) =ᵐ[μ] transferKernelApply μ K f :=
  MemLp.coeFn_toLp (transferKernelApply_memLp μ K f)

private theorem transferKernelLp_bound (K : TransferBoundedRealKernel X)
    (f : Lp ℂ 2 μ) : ‖transferKernelLp μ K f‖ ≤ K.bound * ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖transferKernelLp μ K f x‖ ≤ K.bound * ‖f‖ := by
    filter_upwards [transferKernelLp_ae μ K f] with x hx
    rw [hx]
    exact transferKernelApply_bound μ K f x
  have hn := Lp.norm_le_of_ae_bound (f := transferKernelLp μ K f)
    (mul_nonneg K.bound_nonneg (norm_nonneg f)) h
  simpa [measureUnivNNReal, measure_univ] using hn

/-! Linearity is checked on equivalence classes using a.e. addition and
scalar-multiplication of their representatives. -/

private theorem transferKernelApply_add (K : TransferBoundedRealKernel X)
    (f g : Lp ℂ 2 μ) (x : X) :
    transferKernelApply μ K (f + g) x =
      transferKernelApply μ K f x + transferKernelApply μ K g x := by
  unfold transferKernelApply
  calc
    _ = ∫ y, (K.eval (x, y) : ℂ) * f y + (K.eval (x, y) : ℂ) * g y ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with y hy
      change (f + g) y = f y + g y at hy
      rw [hy, mul_add]
    _ = _ := integral_add (transferKernelSection_integrable μ K f x)
      (transferKernelSection_integrable μ K g x)

private theorem transferKernelApply_smul (K : TransferBoundedRealKernel X)
    (c : ℂ) (f : Lp ℂ 2 μ) (x : X) :
    transferKernelApply μ K (c • f) x = c * transferKernelApply μ K f x := by
  unfold transferKernelApply
  calc
    _ = ∫ y, c * ((K.eval (x, y) : ℂ) * f y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f] with y hy
      change (c • f) y = c * f y at hy
      rw [hy]
      ring
    _ = _ := integral_const_mul _ _

private def transferKernelLinear (K : TransferBoundedRealKernel X) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := transferKernelLp μ K
  map_add' f g := by
    apply Lp.ext
    filter_upwards [transferKernelLp_ae μ K (f + g),
      Lp.coeFn_add (transferKernelLp μ K f) (transferKernelLp μ K g),
      transferKernelLp_ae μ K f, transferKernelLp_ae μ K g] with x hfg hadd hf hg
    change (transferKernelLp μ K (f + g)) x =
      (transferKernelLp μ K f + transferKernelLp μ K g) x
    change (transferKernelLp μ K f + transferKernelLp μ K g) x =
      transferKernelLp μ K f x + transferKernelLp μ K g x at hadd
    rw [hfg, hadd, hf, hg]
    exact transferKernelApply_add μ K f g x
  map_smul' c f := by
    change transferKernelLp μ K (c • f) = c • transferKernelLp μ K f
    apply Lp.ext
    filter_upwards [transferKernelLp_ae μ K (c • f),
      Lp.coeFn_smul c (transferKernelLp μ K f),
      transferKernelLp_ae μ K f] with x hcf hsmul hf
    change (transferKernelLp μ K (c • f)) x = (c • transferKernelLp μ K f) x
    change (c • transferKernelLp μ K f) x = c * transferKernelLp μ K f x at hsmul
    rw [hcf, hsmul, hf]
    exact transferKernelApply_smul μ K c f x

private def transferKernelOperator (K : TransferBoundedRealKernel X) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (transferKernelLinear μ K).mkContinuous K.bound (transferKernelLp_bound μ K)

private theorem transferKernelOperator_ae (K : TransferBoundedRealKernel X)
    (f : Lp ℂ 2 μ) :
    ⇑(transferKernelOperator μ K f) =ᵐ[μ] transferKernelApply μ K f :=
  transferKernelLp_ae μ K f

private theorem transferKernelOperator_norm_le (K : TransferBoundedRealKernel X) :
    ‖transferKernelOperator μ K‖ ≤ K.bound :=
  (transferKernelOperator μ K).opNorm_le_bound K.bound_nonneg
    (transferKernelLp_bound μ K)

/-! ## Fubini and self-adjointness for a symmetric real kernel -/

private def transferKernelPairing (K : TransferBoundedRealKernel X)
    (f g : Lp ℂ 2 μ) (q : X × X) : ℂ :=
  conj (f q.1) * ((K.eval q : ℂ) * g q.2)

private theorem transferKernelPairing_integrable (K : TransferBoundedRealKernel X)
    (f g : Lp ℂ 2 μ) : Integrable (transferKernelPairing μ K f g) (μ.prod μ) := by
  have hfsq : Integrable (fun x => ‖f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hgsq : Integrable (fun y => ‖g y‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hmajor : Integrable (fun q : X × X =>
      K.bound * (‖f q.1‖^2 + ‖g q.2‖^2)) (μ.prod μ) :=
    ((hfsq.comp_fst μ).add (hgsq.comp_snd μ)).const_mul K.bound
  have hf : Measurable (fun q : X × X => conj (f q.1)) :=
    Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)
  have hg : Measurable (fun q : X × X => (K.eval q : ℂ) * g q.2) :=
    (transferBoundedKernel_complex_measurable K).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hm : Measurable (transferKernelPairing μ K f g) := hf.mul hg
  refine hmajor.mono' hm.aestronglyMeasurable ?_
  filter_upwards with q
  unfold transferKernelPairing
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc
    _ ≤ ‖f q.1‖ * (K.bound * ‖g q.2‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (transferBoundedKernel_complex_bound K q) (norm_nonneg _))
        (norm_nonneg _)
    _ = K.bound * (‖f q.1‖ * ‖g q.2‖) := by ring
    _ ≤ K.bound * (‖f q.1‖^2 + ‖g q.2‖^2) := by
      apply mul_le_mul_of_nonneg_left _ K.bound_nonneg
      nlinarith [sq_nonneg (‖f q.1‖ - ‖g q.2‖), sq_nonneg ‖f q.1‖, sq_nonneg ‖g q.2‖]

private theorem transferKernelOperator_symmetric (K : TransferBoundedRealKernel X)
    (hsymm : ∀ x y, K.eval (x, y) = K.eval (y, x)) :
    (transferKernelOperator μ K : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  intro f g
  change ⟪transferKernelOperator μ K f, g⟫_ℂ =
    ⟪f, transferKernelOperator μ K g⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  let H := transferKernelPairing μ K f g
  have hH : Integrable H (μ.prod μ) := transferKernelPairing_integrable μ K f g
  calc
    _ = ∫ x, g x * conj (transferKernelApply μ K f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [transferKernelOperator_ae μ K f] with x hx
      rw [hx, RCLike.inner_apply]
    _ = ∫ x, ∫ y, H (y, x) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      unfold transferKernelApply
      rw [← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change g x * conj ((K.eval (x, y) : ℂ) * f y) =
        conj (f y) * ((K.eval (y, x) : ℂ) * g x)
      rw [map_mul, Complex.conj_ofReal, hsymm x y]
      ring
    _ = ∫ x, ∫ y, H (x, y) ∂μ ∂μ :=
      (integral_prod_symm H hH).symm.trans (integral_prod H hH)
    _ = ∫ x, transferKernelApply μ K g x * conj (f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      unfold transferKernelApply
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      change conj (f x) * ((K.eval (x, y) : ℂ) * g y) =
        ((K.eval (x, y) : ℂ) * g y) * conj (f x)
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [transferKernelOperator_ae μ K g] with x hx
      rw [hx, RCLike.inner_apply]

end BoundedKernel

/-! ## Instantiate with the original, verified Wilson kernel and spatial prior -/

/-- Full complex spatial L², with the existing normalized product Haar prior.
    This does not yet identify the physical gauge-invariant subspace. -/
abbrev WilsonTransferL2 {g : GaugeGroup} (C : WilsonFamily g) (s : RectangularSides) :=
  Lp ℂ 2 (transferSpatialPrior C s)

private def wilsonBoundedRealKernel {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) :
    TransferBoundedRealKernel (TransferSpatialLinks g s) where
  eval q := wilsonOneStepKernel C N p s q.1 q.2
  bound := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
  bound_nonneg := (Real.exp_pos _).le
  measurable_eval := wilsonOneStepKernel_measurable C N p s
  abs_le_bound q := by
    rw [abs_of_pos (wilsonOneStepKernel_pos C N p s q.1 q.2)]
    exact (wilsonOneStepKernel_bounds C N p s q.1 q.2).2

/-- The actual Wilson transfer operator, bundled as a bounded complex-linear
    map on L². Constructed from the verified kernel; no operator assumption. -/
def wilsonTransferOperator {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) :
    WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferKernelOperator (transferSpatialPrior C s) (wilsonBoundedRealKernel C N p s)

/-- Its actual action, as an equality of representatives almost everywhere. -/
theorem wilsonTransferOperator_apply_ae {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (f : WilsonTransferL2 C s) :
    ∀ᵐ A ∂transferSpatialPrior C s, (wilsonTransferOperator C N p s f) A =
      ∫ B : TransferSpatialLinks g s, (wilsonOneStepKernel C N p s A B : ℂ) * f B
        ∂transferSpatialPrior C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferKernelOperator_ae (transferSpatialPrior C s)
    (wilsonBoundedRealKernel C N p s) f

/-- The formula is independent of any null-set change in the input representative. -/
theorem wilsonTransferIntegral_congr_ae {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (A : TransferSpatialLinks g s)
    {f h : TransferSpatialLinks g s → ℂ}
    (heq : f =ᵐ[transferSpatialPrior C s] h) :
    (∫ B, (wilsonOneStepKernel C N p s A B : ℂ) * f B ∂transferSpatialPrior C s) =
      ∫ B, (wilsonOneStepKernel C N p s A B : ℂ) * h B ∂transferSpatialPrior C s := by
  apply integral_congr_ae
  filter_upwards [heq] with B hB
  rw [hB]

theorem wilsonTransferOperator_norm_le {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) :
    ‖wilsonTransferOperator C N p s‖ ≤
      Real.exp (|C.beta N p| * transferKernelEnergyBound s) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferKernelOperator_norm_le (transferSpatialPrior C s)
    (wilsonBoundedRealKernel C N p s)

theorem wilsonTransferOperator_symmetric {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) :
    (wilsonTransferOperator C N p s : WilsonTransferL2 C s →ₗ[ℂ] WilsonTransferL2 C s).IsSymmetric := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferKernelOperator_symmetric (transferSpatialPrior C s)
    (wilsonBoundedRealKernel C N p s) (wilsonOneStepKernel_symm C N p s)

/-- Self-adjointness, derived from the symmetry of the actual kernel.
    NOT positive-semidefiniteness. -/
theorem wilsonTransferOperator_selfAdjoint {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) :
    IsSelfAdjoint (wilsonTransferOperator C N p s) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (wilsonTransferOperator_symmetric C N p s)

/-- Zero-coupling test: the operator sends f to the constant Haar average. -/
theorem wilsonTransferOperator_zeroBeta {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (hβ : C.beta N p = 0) (f : WilsonTransferL2 C s) :
    ∀ᵐ A ∂transferSpatialPrior C s, (wilsonTransferOperator C N p s f) A =
      ∫ B : TransferSpatialLinks g s, f B ∂transferSpatialPrior C s := by
  filter_upwards [wilsonTransferOperator_apply_ae C N p s f] with A hA
  rw [hA]
  simp [wilsonOneStepKernel_zeroBeta C N p s hβ]

end YangMills

#check @YangMills.wilsonTransferOperator
#print axioms YangMills.wilsonTransferOperator
#print axioms YangMills.wilsonTransferOperator_apply_ae
#print axioms YangMills.wilsonTransferIntegral_congr_ae
#print axioms YangMills.wilsonTransferOperator_norm_le
#print axioms YangMills.wilsonTransferOperator_symmetric
#print axioms YangMills.wilsonTransferOperator_selfAdjoint
#print axioms YangMills.wilsonTransferOperator_zeroBeta
