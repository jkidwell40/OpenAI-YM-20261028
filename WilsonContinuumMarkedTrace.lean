import WilsonContinuumMarkedBlocks
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stage 9H — Exact paired marked-kernel trace

Candidate after verified Stage 9G (7d0217ab88281ef1c8df8c32cd82e8e8557a0027,
530 axiom reports). Prove complex kernel composition and Hilbert-basis
pairing by Parseval and dominated convergence. Specialize to actual
coupled marked Wilson blocks with two positive transfer gaps. The
basis index is explicitly assumed countable. The adjoint here is the
Hilbert-space adjoint; reflection of public lattice observables and
the exact identification of the full periodic Haar integral remain
to be established. No weak-coupling or continuum estimate is assumed.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Complex kernel composition -/
def transferComplexKernelConvolution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K L : X × X → ℂ) (q : X × X) : ℂ :=
  ∫ y, K (q.1, y) * L (y, q.2) ∂μ

theorem transferComplexKernelConvolution_measurable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L) :
    Measurable (transferComplexKernelConvolution μ K L) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  have h1 : Measurable (fun p : (X × X) × X => K (p.1.1, p.2)) :=
    hK.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun p : (X × X) × X => L (p.2, p.1.2)) :=
    hL.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := (h1.mul h2).stronglyMeasurable.integral_prod_right' (ν := μ)
  exact h.measurable

theorem transferComplexKernelConvolution_norm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : X × X → ℂ) (b c : ℝ) (hb : 0 ≤ b)
    (hK : ∀ q, ‖K q‖ ≤ b) (hL : ∀ q, ‖L q‖ ≤ c) (q : X × X) :
    ‖transferComplexKernelConvolution μ K L q‖ ≤ b * c := by
  unfold transferComplexKernelConvolution
  calc
    _ ≤ ∫ _ : X, b * c ∂μ := by
      apply norm_integral_le_of_norm_le (integrable_const (μ := μ) (b * c))
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul (hK (q.1, y)) (hL (y, q.2)) (norm_nonneg _) hb
    _ = _ := by simp [integral_const, measureReal_def]

theorem transferComplexKernelConvolution_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K L : X × X → ℂ) (hK : Measurable K) (hL : Measurable L)
    (b c : ℝ) (hb : 0 ≤ b)
    (hKb : ∀ q, ‖K q‖ ≤ b) (hLc : ∀ q, ‖L q‖ ≤ c)
    (f : Lp ℂ 2 μ) (x : X) :
    (∫ y, K (x, y) * (∫ z, L (y, z) * f z ∂μ) ∂μ) =
      ∫ z, transferComplexKernelConvolution μ K L (x, z) * f z ∂μ := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let H : X × X → ℂ := fun q => (K (x, q.1) * L q) * f q.2
  have hf : Integrable (fun z => f z) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hk : Measurable (fun q : X × X => K (x, q.1)) :=
    hK.comp (measurable_const.prodMk measurable_fst)
  have hl : Measurable (fun q : X × X => L q) :=
    hL
  have hm : Measurable H :=
    (hk.mul hl).mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  have hH : Integrable H (μ.prod μ) := by
    refine ((hf.norm.comp_snd μ).const_mul (b*c)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with q
    change ‖(K (x, q.1) * L q) * f q.2‖ ≤ (b*c) * ‖f q.2‖
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hKb (x, q.1)) (hLc q) (norm_nonneg _) hb) (norm_nonneg _)
  calc
    _ = ∫ y, ∫ z, H (y, z) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change K (x, y) * (L (y, z) * f z) =
        (K (x, y) * L (y, z)) * f z
      ring
    _ = ∫ z, ∫ y, H (y, z) ∂μ ∂μ :=
      (integral_prod H hH).symm.trans (integral_prod_symm H hH)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold transferComplexKernelConvolution
      rw [← integral_mul_const]

/-! ## Realized bounded complex kernels, with the original L2 operators -/

structure TransferRealizedComplexKernel (X : Type*) [MeasurableSpace X]
    (μ : Measure X) where
  kernel : X × X → ℂ
  measurable_kernel : Measurable kernel
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_bound : ∀ q, ‖kernel q‖ ≤ bound
  op : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ
  action : ∀ f : Lp ℂ 2 μ, ∀ᵐ x ∂μ,
    (op f) x = ∫ y, kernel (x,y) * f y ∂μ

namespace TransferRealizedComplexKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- A composition of already realized L2 operators, with its actual complex
kernel. No operator is reconstructed from a symbolic product. -/
def comp (K L : TransferRealizedComplexKernel X μ) :
    TransferRealizedComplexKernel X μ where
  kernel := transferComplexKernelConvolution μ K.kernel L.kernel
  measurable_kernel := transferComplexKernelConvolution_measurable μ _ _
    K.measurable_kernel L.measurable_kernel
  bound := K.bound * L.bound
  bound_nonneg := mul_nonneg K.bound_nonneg L.bound_nonneg
  norm_bound := transferComplexKernelConvolution_norm_le μ _ _ _ _
    K.bound_nonneg K.norm_bound L.norm_bound
  op := K.op.comp L.op
  action f := by
    filter_upwards [K.action (L.op f)] with x hx
    change (K.op (L.op f)) x = _
    rw [hx]
    calc
      _ = ∫ y, K.kernel (x,y) * (∫ z, L.kernel (y,z) * f z ∂μ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [L.action f] with y hy
        rw [hy]
      _ = _ := transferComplexKernelConvolution_apply μ _ _
        K.measurable_kernel L.measurable_kernel _ _ K.bound_nonneg K.norm_bound
        L.norm_bound f x

private theorem row_memLp (K : TransferRealizedComplexKernel X μ) (x : X) :
    MemLp (fun y => conj (K.kernel (x,y))) 2 μ := by
  refine (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) K.bound).mono'
    (Complex.continuous_conj.measurable.comp
      (K.measurable_kernel.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
  filter_upwards with y
  rw [RCLike.norm_conj, Real.norm_of_nonneg K.bound_nonneg]
  exact K.norm_bound (x,y)

/-- The conjugated row is an honest L2 vector. -/
private def row (K : TransferRealizedComplexKernel X μ) (x : X) : Lp ℂ 2 μ :=
  (row_memLp μ K x).toLp (fun y => conj (K.kernel (x,y)))

private theorem row_ae (K : TransferRealizedComplexKernel X μ) (x : X) :
    ⇑(row μ K x) =ᵐ[μ] (fun y => conj (K.kernel (x,y))) :=
  MemLp.coeFn_toLp (row_memLp μ K x)

private theorem row_norm_le (K : TransferRealizedComplexKernel X μ) (x : X) :
    ‖row μ K x‖ ≤ K.bound := by
  have h : ∀ᵐ y ∂μ, ‖row μ K x y‖ ≤ K.bound := by
    filter_upwards [row_ae μ K x] with y hy
    rw [hy, RCLike.norm_conj]
    exact K.norm_bound (x,y)
  have hn := Lp.norm_le_of_ae_bound (f := row μ K x) K.bound_nonneg h
  simpa [measureUnivNNReal, measure_univ] using hn

private theorem row_inner (K : TransferRealizedComplexKernel X μ)
    (x : X) (f : Lp ℂ 2 μ) :
    ⟪row μ K x, f⟫_ℂ = ∫ y, K.kernel (x,y) * f y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [row_ae μ K x] with y hy
  rw [RCLike.inner_apply, hy]
  simp [mul_comm]

private theorem row_pair (K L : TransferRealizedComplexKernel X μ) (x : X) :
    ⟪row μ L x, row μ K x⟫_ℂ =
      ∫ y, conj (K.kernel (x,y)) * L.kernel (x,y) ∂μ := by
  rw [row_inner μ L]
  apply integral_congr_ae
  filter_upwards [row_ae μ K x] with y hy
  rw [hy, mul_comm]

private theorem coefficient_measurable (K : TransferRealizedComplexKernel X μ)
    (f : Lp ℂ 2 μ) :
    Measurable (fun x => ∫ y, K.kernel (x,y) * f y ∂μ) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SFinite μ := inferInstance
  have h : Measurable (fun q : X × X => K.kernel q * f q.2) :=
    K.measurable_kernel.mul ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem pair_measurable (K L : TransferRealizedComplexKernel X μ) :
    Measurable (fun q => conj (K.kernel q) * L.kernel q) :=
  (Complex.continuous_conj.measurable.comp K.measurable_kernel).mul L.measurable_kernel

private theorem row_norm_sq_measurable (K : TransferRealizedComplexKernel X μ) :
    Measurable (fun x => ‖row μ K x‖^2) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SFinite μ := inferInstance
  have hm := ((pair_measurable μ K K).stronglyMeasurable.integral_prod_right'
    (ν := μ)).measurable
  have he : (fun x => ‖row μ K x‖^2) =
      fun x => (∫ y, conj (K.kernel (x,y)) * K.kernel (x,y) ∂μ).re := by
    funext x
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), row_pair μ K K]
  rw [he]
  exact Complex.continuous_re.measurable.comp hm

/-- Parseval plus integrable domination justifies the full complex
Hilbert-Schmidt pairing, not merely the equality of finite subsums.
The basis is explicitly countable for this form of dominated convergence. -/
theorem pairing_hasSum (K L : TransferRealizedComplexKernel X μ)
    {I : Type*} [Countable I] (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ⟪K.op (b i), L.op (b i)⟫_ℂ)
      (∫ q : X × X, conj (K.kernel q) * L.kernel q ∂(μ.prod μ)) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SFinite μ := inferInstance
  let c (A : TransferRealizedComplexKernel X μ) (i : I) (x : X) : ℂ :=
    ∫ y, A.kernel (x,y) * b i y ∂μ
  have hc (A : TransferRealizedComplexKernel X μ) (i : I) (x : X) :
      ⟪row μ A x, b i⟫_ℂ = c A i x := row_inner μ A x (b i)
  have hm (A : TransferRealizedComplexKernel X μ) (i : I) :
      Measurable (c A i) := coefficient_measurable μ A (b i)
  let W (i : I) (x : X) := ‖c K i x‖^2 + ‖c L i x‖^2
  have hW (x : X) : HasSum (fun i => W i x)
      (‖row μ K x‖^2 + ‖row μ L x‖^2) := by
    have h := (transferHilbertBasis_hasSum_inner_norm_sq b (row μ K x)).add
      (transferHilbertBasis_hasSum_inner_norm_sq b (row μ L x))
    simpa only [W, hc] using h
  have hWint : Integrable (fun x => ∑' i, W i x) μ := by
    have he : (fun x => ∑' i, W i x) =
        fun x => ‖row μ K x‖^2 + ‖row μ L x‖^2 :=
      funext (fun x => (hW x).tsum_eq)
    rw [he]
    refine (integrable_const (μ := μ) (K.bound^2 + L.bound^2)).mono'
      ((row_norm_sq_measurable μ K).add (row_norm_sq_measurable μ L)).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (row_norm_le μ K x) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (row_norm_le μ L x) 2)
  let F (i : I) (x : X) := conj (c K i x) * c L i x
  have hF (x : X) : HasSum (fun i => F i x)
      (∫ y, conj (K.kernel (x,y)) * L.kernel (x,y) ∂μ) := by
    rw [← row_pair μ K L x]
    have h := b.hasSum_inner_mul_inner (row μ L x) (row μ K x)
    have he (i : I) : ⟪row μ L x, b i⟫_ℂ * ⟪b i, row μ K x⟫_ℂ = F i x := by
      have hj : conj (⟪row μ K x, b i⟫_ℂ) = ⟪b i, row μ K x⟫_ℂ :=
        inner_conj_symm (b i) (row μ K x)
      rw [← hj, hc L i x, hc K i x]
      exact mul_comm _ _
    simpa only [he] using h
  have hdom : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ W i x := by
    intro i
    filter_upwards with x
    change ‖conj (c K i x) * c L i x‖ ≤ ‖c K i x‖^2 + ‖c L i x‖^2
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖c K i x‖ - ‖c L i x‖),
      sq_nonneg ‖c K i x‖, sq_nonneg ‖c L i x‖]
  have hs := hasSum_integral_of_dominated_convergence W
    (F := F) (f := fun x => ∫ y, conj (K.kernel (x,y)) * L.kernel (x,y) ∂μ)
    (fun i => ((Complex.continuous_conj.measurable.comp (hm K i)).mul
      (hm L i)).aestronglyMeasurable)
    hdom (Filter.Eventually.of_forall (fun x => (hW x).summable))
    hWint (Filter.Eventually.of_forall hF)
  have he (i : I) : (∫ x, F i x ∂μ) = ⟪K.op (b i), L.op (b i)⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [K.action (b i), L.action (b i)] with x hx hy
    rw [RCLike.inner_apply, hx, hy]
    change conj (c K i x) * c L i x = c L i x * conj (c K i x)
    exact mul_comm _ _
  have hi : Integrable (fun q => conj (K.kernel q) * L.kernel q) (μ.prod μ) := by
    refine (integrable_const (μ := μ.prod μ) (K.bound * L.bound)).mono'
      (pair_measurable μ K L).aestronglyMeasurable ?_
    filter_upwards with q
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (K.norm_bound q) (L.norm_bound q) (norm_nonneg _) K.bound_nonneg
  rw [integral_prod _ hi]
  simpa only [he] using hs

/-- The basis trace of the adjoint product is the kernel pairing. -/
theorem adjointProduct_hasSum (K L : TransferRealizedComplexKernel X μ)
    {I : Type*} [Countable I] (b : HilbertBasis I ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ⟪b i, K.op.adjoint (L.op (b i))⟫_ℂ)
      (∫ q : X × X, conj (K.kernel q) * L.kernel q ∂(μ.prod μ)) := by
  simpa only [K.op.adjoint_inner_right] using pairing_hasSum μ K L b

end TransferRealizedComplexKernel

/-! ## Actual Wilson block and gap kernels -/

/-- Package the already verified actual marked Wilson operator and kernel. -/
def wilsonRealizedMarkedKernel {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, ‖F z‖ ≤ M) :
    TransferRealizedComplexKernel (TransferSpatialLinks g s) (transferSpatialPrior C s) where
  kernel := wilsonOpenMarkedBlockKernel C N p s n F
  measurable_kernel := wilsonOpenMarkedBlockKernel_measurable C N p s n F hF
  bound := M * (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(n+1)
  bound_nonneg := mul_nonneg hM0 (pow_nonneg (Real.exp_pos _).le _)
  norm_bound q := by
    apply (wilsonOpenMarkedBlockKernel_norm_le C N p s n F M hM q).trans
    apply mul_le_mul_of_nonneg_left _ hM0
    have h := wilsonTransferKernelChain_norm_le C N p s n q
    rwa [Real.norm_of_nonneg (wilsonTransferKernelChain_nonneg C N p s n q)] at h
  op := wilsonOpenMarkedBlockOperator C N p s n F hF M hM0 hM
  action := wilsonOpenMarkedBlockOperator_apply_ae C N p s n F hF M hM0 hM

/-- Positive transfer powers with their original real chain kernels,
viewed as complex kernels. -/
def wilsonRealizedGapKernel {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ) :
    TransferRealizedComplexKernel (TransferSpatialLinks g s) (transferSpatialPrior C s) where
  kernel q := (wilsonTransferKernelChain C N p s n q : ℂ)
  measurable_kernel := Complex.continuous_ofReal.measurable.comp
    (wilsonTransferKernelChain_measurable C N p s n)
  bound := (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(n+1)
  bound_nonneg := pow_nonneg (Real.exp_pos _).le _
  norm_bound q := by
    rw [Complex.norm_real]
    exact wilsonTransferKernelChain_norm_le C N p s n q
  op := (wilsonTransferOperator C N p s)^(n+1)
  action := wilsonTransferOperator_power_apply_ae C N p s n

/-- The exact paired marked-block basis trace. The two unmarked gaps
have a+1 and n+1 steps; the marked blocks have k+1 steps EACH.
The total periodic length for this product is a+n+2*k+4.
The identification with a periodic public lattice mark is a separate
geometric statement, not presumed here. -/
theorem wilsonMarkedBlock_pairedTrace_hasSum {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (k a n : ℕ)
    (F : WilsonOpenBlockData g s k → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, ‖F z‖ ≤ M)
    {I : Type*} [Countable I] (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) :
    let μ := transferSpatialPrior C s
    let B := wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM
    let T := wilsonTransferOperator C N p s
    let K := wilsonOpenMarkedBlockKernel C N p s k F
    let Ka : TransferSpatialLinks g s × TransferSpatialLinks g s → ℂ :=
      fun q => (wilsonTransferKernelChain C N p s a q : ℂ)
    let Kn : TransferSpatialLinks g s × TransferSpatialLinks g s → ℂ :=
      fun q => (wilsonTransferKernelChain C N p s n q : ℂ)
    HasSum (fun i => ⟪b i, B.adjoint ((T^(n+1)) (B ((T^(a+1)) (b i))))⟫_ℂ)
      (∫ q, conj (K q) *
        transferComplexKernelConvolution μ Kn
          (transferComplexKernelConvolution μ K Ka) q ∂(μ.prod μ)) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  let μ := transferSpatialPrior C s
  let B := wilsonRealizedMarkedKernel C N p s k F hF M hM0 hM
  let A := wilsonRealizedGapKernel C N p s a
  let D := wilsonRealizedGapKernel C N p s n
  exact TransferRealizedComplexKernel.adjointProduct_hasSum μ B
    (TransferRealizedComplexKernel.comp μ D (TransferRealizedComplexKernel.comp μ B A)) b

end YangMills

#print axioms YangMills.transferComplexKernelConvolution
#print axioms YangMills.transferComplexKernelConvolution_measurable
#print axioms YangMills.transferComplexKernelConvolution_norm_le
#print axioms YangMills.transferComplexKernelConvolution_apply
#print axioms YangMills.TransferRealizedComplexKernel.comp
#print axioms YangMills.TransferRealizedComplexKernel.pairing_hasSum
#print axioms YangMills.TransferRealizedComplexKernel.adjointProduct_hasSum
#print axioms YangMills.wilsonRealizedMarkedKernel
#print axioms YangMills.wilsonRealizedGapKernel
#print axioms YangMills.wilsonMarkedBlock_pairedTrace_hasSum
