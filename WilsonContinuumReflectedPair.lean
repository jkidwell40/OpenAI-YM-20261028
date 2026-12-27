import WilsonContinuumPeriodicMarks

/-!
# Stage 9K — Actual reflected-pair expectation and normalized inserted trace

Verified baseline: 240153dac6b029e2d4960d2bb5056c41af6d5c7e (586 reports).

The blocks contain k+1, n+1, k+1, a+1 edges, in that cyclic order.
The denominator is the trace at the FULL period. Normalizing each
marked operator costs a factor of the leading eigenvalue to the
power k+1, not just one power. No shorter-period estimate is inferred
from the full-period estimate.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal

/-- Package dependent lengths and marks together, avoiding transports
of functions between blocks of different lengths. -/
def wilsonReflectedPairBlocks {g : GaugeGroup} {s : RectangularSides}
    (k a n : ℕ) (F : WilsonOpenBlockData g s k → ℂ) :
    Fin 4 → (Σ j : ℕ, WilsonOpenBlockData g s j → ℂ) :=
  Fin.cases ⟨k, wilsonReflectedBlockMark k F⟩
    (Fin.cases ⟨n, fun _ => 1⟩
      (Fin.cases ⟨k, F⟩ (fun _ => ⟨a, fun _ => 1⟩)))

theorem wilsonReflectedPairBlocks_measurable {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) (k a n : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hF : Measurable F) (i : Fin 4) :
    Measurable (wilsonReflectedPairBlocks k a n F i).2 := by
  fin_cases i
  · exact wilsonReflectedBlockMark_measurable C s k F hF
  · exact measurable_const
  · exact hF
  · exact measurable_const

theorem wilsonReflectedPairBlocks_norm_le {g : GaugeGroup} {s : RectangularSides}
    (k a n : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (M : ℝ) (hM : ∀ q, ‖F q‖ ≤ M) (i : Fin 4)
    (q : WilsonOpenBlockData g s (wilsonReflectedPairBlocks k a n F i).1) :
    ‖(wilsonReflectedPairBlocks k a n F i).2 q‖ ≤ max M 1 := by
  revert q
  fin_cases i <;> intro q
  · exact (wilsonReflectedBlockMark_norm_le k F M hM q).trans (le_max_left _ _)
  · change ‖(1 : ℂ)‖ ≤ max M 1
    rw [norm_one]
    exact le_max_right _ _
  · exact (hM q).trans (le_max_left _ _)
  · change ‖(1 : ℂ)‖ ≤ max M 1
    rw [norm_one]
    exact le_max_right _ _

theorem wilsonReflectedPairBlocks_length {g : GaugeGroup} {s : RectangularSides}
    (k a n : ℕ) (F : WilsonOpenBlockData g s k → ℂ) :
    (∑ i : Fin 4, ((wilsonReflectedPairBlocks k a n F i).1 + 1)) =
      (k+1)+(n+1)+(k+1)+(a+1) := by
  simp [Fin.sum_univ_succ, wilsonReflectedPairBlocks] <;> omega

def wilsonReflectedPairCut {g : GaugeGroup} {s : RectangularSides}
    (k a n : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) = (s timeAxis).val) :
    TransferCyclicCut (TransferTimeIndex s)
      (fun i => (wilsonReflectedPairBlocks k a n F i).1) := by
  letI : NeZero (s timeAxis).val := ⟨Nat.ne_of_gt (s timeAxis).pos⟩
  exact transferCanonicalCyclicCut _ (s timeAxis).val
    ((wilsonReflectedPairBlocks_length k a n F).trans hL)

/-- Actual periodic observable on the original link configuration. -/
def wilsonReflectedPairObservable {g : GaugeGroup} {s : RectangularSides}
    (k a n : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) = (s timeAxis).val) :
    RectangularConfiguration g s → ℂ :=
  wilsonPeriodicFourMark _ (wilsonReflectedPairCut k a n F hL)
    (fun i => (wilsonReflectedPairBlocks k a n F i).2)

/-- Assemble Stage 9J with the exact real unmarked chain identities. -/
theorem wilsonPublicReflectedPair_integral_eq_convolution {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val) :
    let s := cubeSides (C.period p * C.denominator N)
    let μ := transferSpatialPrior C s
    let Kr := wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F)
    let K := wilsonOpenMarkedBlockKernel C N p s k F
    let Kn := fun q => (wilsonTransferKernelChain C N p s n q : ℂ)
    let Ka := fun q => (wilsonTransferKernelChain C N p s a q : ℂ)
    (∫ U, wilsonReflectedPairObservable k a n F hL U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, Kr (q.2,q.1) * transferComplexKernelConvolution μ Kn
          (transferComplexKernelConvolution μ K Ka) q ∂(μ.prod μ) := by
  let s := cubeSides (C.period p * C.denominator N)
  let G := wilsonReflectedPairBlocks k a n F
  have h := wilsonPublicFourMark_integral_eq_convolution C N p hβ
    (fun i => (G i).1) (wilsonReflectedPairCut k a n F hL)
    (fun i => (G i).2) (wilsonReflectedPairBlocks_measurable C s k a n F hF)
    (max M 1) (zero_le_one.trans (le_max_right M 1))
    (wilsonReflectedPairBlocks_norm_le k a n F M hM)
  have hn : wilsonOpenMarkedBlockKernel C N p s n (fun _ => 1) =
      (fun q => (wilsonTransferKernelChain C N p s n q : ℂ)) := by
    funext q
    exact wilsonOpenMarkedBlockKernel_one C N p s n q
  have ha : wilsonOpenMarkedBlockKernel C N p s a (fun _ => 1) =
      (fun q => (wilsonTransferKernelChain C N p s a q : ℂ)) := by
    funext q
    exact wilsonOpenMarkedBlockKernel_one C N p s a q
  dsimp only at h ⊢
  change (∫ U, wilsonReflectedPairObservable k a n F hL U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F) (q.2,q.1) *
          transferComplexKernelConvolution (transferSpatialPrior C s)
            (wilsonOpenMarkedBlockKernel C N p s n (fun _ => 1))
            (transferComplexKernelConvolution (transferSpatialPrior C s)
              (wilsonOpenMarkedBlockKernel C N p s k F)
              (wilsonOpenMarkedBlockKernel C N p s a (fun _ => 1))) q
          ∂((transferSpatialPrior C s).prod (transferSpatialPrior C s)) at h
  rw [hn, ha] at h
  exact h

/-- The unnormalized basis trace is exactly the full partition trace
times the original reflected-pair observable expectation. -/
theorem wilsonPublicReflectedPair_trace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)))) :
    let s := cubeSides (C.period p * C.denominator N)
    let B := wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM
    let T := wilsonTransferOperator C N p s
    HasSum (fun i => ⟪b i, B.adjoint ((T^(n+1)) (B ((T^(a+1)) (b i))))⟫_ℂ)
      ((wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ) *
        ∫ U, wilsonReflectedPairObservable k a n F hL U
        ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
  let s := cubeSides (C.period p * C.denominator N)
  have h := wilsonPublicReflectedPair_integral_eq_convolution C N p hβ k a n F hF M hM hL
  have hs := wilsonMarkedBlock_reflectedTrace_hasSum C N p s k a n F hF M hM0 hM b
  dsimp only at h hs ⊢
  rw [wilsonOpenMarkedBlockOperator_reflect C N p s k F hF M hM0 hM] at hs
  have hz : 0 < wilsonTransferTraceMoment C N p s (s timeAxis).val := by
    rw [← rectangularWilsonPartition_eq_traceMoment]
    exact rectangularWilsonPartition_pos_of_beta_nonneg C N p s hβ
  have hz' : (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hz)
  rw [h, ← mul_assoc, mul_inv_cancel₀ hz', one_mul]
  exact hs

/-! ## Normalize with the length of BOTH marked blocks -/

def wilsonNormalizedMarkedPairOperator {g : GaugeGroup} (C : WilsonFamily g)
    (N p k : ℕ) (leading : ℝ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M) :
    WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)) →L[ℂ]
      WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)) :=
  ((leading⁻¹ ^ (k+1) : ℝ) : ℂ) •
    wilsonOpenMarkedBlockOperator C N p (cubeSides (C.period p * C.denominator N))
      k F hF M hM0 hM

theorem transferPairedTrace_real_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B S T : H →L[ℂ] H) (c d e : ℝ) (v : H) :
    ⟪v, (((c : ℂ) • B).adjoint)
      (((d : ℂ) • S) (((c : ℂ) • B) (((e : ℂ) • T) v)))⟫_ℂ =
      ((c*c*d*e : ℝ) : ℂ) * ⟪v, B.adjoint (S (B (T v)))⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right, B.adjoint_inner_right]
  simp only [ContinuousLinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Normalize the actual paired trace with the full period L. -/
theorem wilsonPublicReflectedPair_normalizedTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k a n : ℕ) (leading : ℝ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)))) :
    let s := cubeSides (C.period p * C.denominator N)
    let P := wilsonNormalizedTransfer C N p leading
    let B := wilsonNormalizedMarkedPairOperator C N p k leading F hF M hM0 hM
    let Z := wilsonTransferTraceMoment C N p s (s timeAxis).val / leading ^ (s timeAxis).val
    HasSum (fun i => ⟪b i, B.adjoint ((P^(n+1)) (B ((P^(a+1)) (b i))))⟫_ℂ)
      ((Z : ℂ) * ∫ U, wilsonReflectedPairObservable k a n F hL U
        ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) := by
  let s := cubeSides (C.period p * C.denominator N)
  let T := wilsonTransferOperator C N p s
  let B₀ := wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM
  let B := wilsonNormalizedMarkedPairOperator C N p k leading F hF M hM0 hM
  let P := wilsonNormalizedTransfer C N p leading
  let c := leading⁻¹
  have hp (r : ℕ) : P^r = ((c^r : ℝ) : ℂ) • T^r := by
    change (((c : ℂ) • T)^r) = _
    rw [smul_pow, Complex.ofReal_pow]
  have hB : B = ((c^(k+1) : ℝ) : ℂ) • B₀ := rfl
  have hL' : (k+1)+(k+1)+(n+1)+(a+1) = (s timeAxis).val := by
    change (k+1)+(n+1)+(k+1)+(a+1) = (s timeAxis).val at hL
    omega
  have hterm (i : I) :
      ⟪b i, B.adjoint ((P^(n+1)) (B ((P^(a+1)) (b i))))⟫_ℂ =
        ((c^(s timeAxis).val : ℝ) : ℂ) *
          ⟪b i, B₀.adjoint ((T^(n+1)) (B₀ ((T^(a+1)) (b i))))⟫_ℂ := by
    rw [hp (n+1), hp (a+1), hB, transferPairedTrace_real_smul,
      ← pow_add, ← pow_add, ← pow_add, hL']
  let Z₀ := wilsonTransferTraceMoment C N p s (s timeAxis).val
  let E : ℂ := ∫ U, wilsonReflectedPairObservable k a n F hL U
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  have hs := (wilsonPublicReflectedPair_trace_hasSum C N p hβ k a n F hF M hM0 hM hL b).mul_left
    ((c^(s timeAxis).val : ℝ) : ℂ)
  change HasSum (fun i => ((c^(s timeAxis).val : ℝ) : ℂ) *
      ⟪b i, B₀.adjoint ((T^(n+1)) (B₀ ((T^(a+1)) (b i))))⟫_ℂ)
    (((c^(s timeAxis).val : ℝ) : ℂ) * ((Z₀ : ℂ) * E)) at hs
  change HasSum (fun i => ⟪b i, B.adjoint ((P^(n+1)) (B ((P^(a+1)) (b i))))⟫_ℂ)
    (((Z₀ / leading^(s timeAxis).val : ℝ) : ℂ) * E)
  have hvalue : ((c^(s timeAxis).val : ℝ) : ℂ) * ((Z₀ : ℂ) * E) =
      ((Z₀ / leading^(s timeAxis).val : ℝ) : ℂ) * E := by
    simp only [c, inv_pow, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  rw [hvalue] at hs
  simpa only [hterm] using hs

/-- Control the actual normalized marked operator by the sup norm of
the mark, conditional only on the leading-eigenvalue operator norm bound.
The spectral proof of the norm bound is separate from this rescaling. -/
theorem wilsonNormalizedMarkedPairOperator_norm_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p k : ℕ) (leading : ℝ) (hl : 0 < leading)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hT : ‖wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))‖ ≤ leading) :
    ‖wilsonNormalizedMarkedPairOperator C N p k leading F hF M hM0 hM‖ ≤ M := by
  let s := cubeSides (C.period p * C.denominator N)
  let T := wilsonTransferOperator C N p s
  let c := leading⁻¹ ^ (k+1)
  have hc : 0 ≤ c := pow_nonneg (inv_nonneg.mpr hl.le) _
  -- No NormOneClass instance is needed when all powers are positive.
  have hpow (r : ℕ) : ‖T^(r+1)‖ ≤ leading^(r+1) := by
    induction r with
    | zero => simpa only [Nat.zero_add, pow_one] using hT
    | succ r ih =>
      change ‖T ^ ((r+1)+1)‖ ≤ leading ^ ((r+1)+1)
      rw [pow_succ T (r+1), pow_succ leading (r+1)]
      exact (norm_mul_le (T^(r+1)) T).trans
        (mul_le_mul ih hT (norm_nonneg _) (pow_nonneg hl.le _))
  have hp : ‖T^(k+1)‖ ≤ leading^(k+1) := hpow k
  change ‖((c : ℝ) : ℂ) • wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM‖ ≤ M
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc
    _ ≤ c * (M * ‖T^(k+1)‖) :=
      mul_le_mul_of_nonneg_left
        (wilsonOpenMarkedBlockOperator_relative_norm_le C N p s k F hF M hM0 hM) hc
    _ ≤ c * (M * leading^(k+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hM0) hc
    _ = M := by
      dsimp [c]
      rw [inv_pow, mul_comm M, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (ne_of_gt hl)), one_mul]

/-- A complete eigenbasis of a self-adjoint operator with eigenvalues
in [0, leading] supplies the needed norm bound without assuming it. -/
theorem transferSelfAdjointEigenbasis_norm_le {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hsa : T.adjoint = T)
    (b : HilbertBasis I ℂ H) (ev : I → ℝ) (leading : ℝ) (hl : 0 ≤ leading)
    (he : ∀ i, T (b i) = (ev i : ℂ) • b i)
    (hn : ∀ i, 0 ≤ ev i) (hmax : ∀ i, ev i ≤ leading) : ‖T‖ ≤ leading := by
  apply T.opNorm_le_bound hl
  intro v
  have hs := transferHilbertBasis_hasSum_inner_norm_sq b (T v)
  have ht := (transferHilbertBasis_hasSum_inner_norm_sq b v).mul_left (leading^2)
  have hsq : ‖T v‖^2 ≤ leading^2 * ‖v‖^2 := by
    apply hasSum_le _ hs ht
    intro i
    rw [← T.adjoint_inner_right, hsa, he i, inner_smul_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (hn i), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hn i) (hmax i) 2) (sq_nonneg _)
  have hsq' : ‖T v‖^2 ≤ (leading * ‖v‖)^2 := by simpa only [mul_pow] using hsq
  by_contra! h
  exact (not_lt_of_ge hsq') (pow_lt_pow_left₀ h
    (mul_nonneg hl (norm_nonneg v)) (by decide : (2 : ℕ) ≠ 0))

/-! ## The gap-only trace is NOT the full partition trace -/

/-- A numerator estimate depending on a shorter-period trace can be
divided by the actual full-period trace, with no false equality of periods. -/
theorem transferThermalNormalizedError_fullDenominator_le (S F Z Zfull D M : ℝ)
    (hZfull : 1 ≤ Zfull) (hZle : Zfull ≤ Z) (hF : 0 ≤ F) (hFM : F ≤ M)
    (hD : 0 ≤ D) (hS : 0 ≤ S-F) (hSb : S-F ≤ M*(D+2*(Z-1))) :
    |S/Zfull-F| ≤ M*(D+2*(Z-1)) := by
  have hM : 0 ≤ M := hF.trans hFM
  have hZp : 0 < Zfull := zero_lt_one.trans_le hZfull
  have hZn : 0 ≤ Zfull-1 := sub_nonneg.mpr hZfull
  have hS0 : 0 ≤ S := by linarith only [hF,hS]
  have hupper : S/Zfull-F ≤ M*(D+2*(Z-1)) := by
    have h := div_le_self hS0 hZfull
    linarith only [h,hSb]
  have hlower : F-S/Zfull ≤ M*(Zfull-1) := by
    calc
      _ = (F*Zfull-S)/Zfull := by field_simp [ne_of_gt hZp] <;> ring
      _ ≤ (F*(Zfull-1))/Zfull := by
        apply div_le_div_of_nonneg_right _ hZp.le
        nlinarith only [hS]
      _ ≤ F*(Zfull-1) := div_le_self (mul_nonneg hF hZn) hZfull
      _ ≤ _ := mul_le_mul_of_nonneg_right hFM hZn
  have hb : M*(Zfull-1) ≤ M*(D+2*(Z-1)) := by
    apply mul_le_mul_of_nonneg_left _ hM
    linarith only [hD,hZn,hZle]
  exact abs_le.mpr ⟨by linarith only [hlower,hb], hupper⟩

theorem transferThermalBasisNumerator_compare_fullDenominator {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ) (g : I)
    (a n : ℕ) (Z Zfull D : ℝ)
    (he : ∀ i, P (b i) = (r i : ℂ) • b i)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hg : r g = 1)
    (hZ : HasSum (fun i => r i^(a+n)) Z)
    (hZfull : 1 ≤ Zfull) (hZle : Zfull ≤ Z)
    (hD : 0 ≤ D) (hdec : ∀ i, i ≠ g → r i^a ≤ D) :
    HasSum (fun i => (inner ℂ (b i) (B.adjoint ((P^n) (B ((P^a) (b i)))))).re)
      (transferThermalBasisNumerator P B b r a n) ∧
    |transferThermalBasisNumerator P B b r a n/Zfull -
      transferUncenteredDiagonal P (B (b g)) n| ≤ ‖B‖^2 * (D+2*(Z-1)) := by
  let W : I → I → ℝ := fun i j => ‖inner ℂ (b j) (B (b i))‖^2
  let R : I → ℝ := fun i => ‖B (b i)‖^2
  let Q : I → ℝ := fun j => ‖B.adjoint (b j)‖^2
  let F : I → ℝ := fun i => transferUncenteredDiagonal P (B (b i)) n
  have hR (i : I) : HasSum (W i) (R i) := by
    have h := transferUncenteredDiagonal_hasSum P b r he (B (b i)) 0
    have hself : (inner ℂ (B (b i)) (B (b i))).re = ‖B (b i)‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (B (b i))).symm
    simpa only [W, R, pow_zero, mul_one, transferUncenteredDiagonal,
      one_apply_eq_self, hself] using h
  have hQ (j : I) : HasSum (fun i => W i j) (Q j) := by
    simpa only [W, Q, ← B.adjoint_inner_left] using
      transferHilbertBasis_hasSum_inner_norm_sq b (B.adjoint (b j))
  have hRb (i : I) : R i ≤ ‖B‖^2 := by
    have h := B.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hQb (j : I) : Q j ≤ ‖B‖^2 := by
    have h := B.adjoint.le_opNorm (b j)
    rw [b.orthonormal.norm_eq_one j, mul_one, LinearIsometryEquiv.norm_map] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hF (i : I) : HasSum (fun j => W i j * r j^n) (F i) :=
    transferUncenteredDiagonal_hasSum P b r he (B (b i)) n
  obtain ⟨S,hS,hZ1,hF0,hFM,hS0,hSb⟩ :=
    transferThermalRows_hasSum r g a n Z D (‖B‖^2) W R Q F hr hr1 hg hZ hD hdec
      (sq_nonneg _) (fun i j => sq_nonneg _) hR hRb hQ hQb hF
  have hS_eq : transferThermalBasisNumerator P B b r a n = S := hS.tsum_eq
  constructor
  · rw [hS_eq]
    have hterm (i : I) : (inner ℂ (b i) (B.adjoint ((P^n) (B ((P^a) (b i)))))).re =
        r i^a * F i := by
      rw [transferEigenvector_pow P (b i) (r i : ℂ) (he i) a,
        map_smul, map_smul, map_smul, inner_smul_right, ← Complex.ofReal_pow,
        B.adjoint_inner_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] <;> rfl
    simpa only [hterm] using hS
  · rw [hS_eq]
    exact transferThermalNormalizedError_fullDenominator_le S (F g) Z Zfull D (‖B‖^2)
      hZfull hZle hF0 hFM hD hS0 hSb


/-- Quantitative comparison for the actual reflected-block observable.
The extra trace excess is at the sum of the two unmarked gaps for the
SAME transfer operator. This theorem does not assert that the full-period
defect bound controls that shorter-period excess. -/
theorem wilsonPublicReflectedPair_thermalComparison {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I)
    (hn : ∀ j, 0 ≤ ev j)
    (he : ∀ j, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b j) = (ev j : ℂ) • b j)
    (hi : 0 < ev i) (hmax : ∀ j, ev j ≤ ev i)
    (D : ℝ) (hD : 0 ≤ D)
    (hdec : ∀ j, j ≠ i → (ev j / ev i)^(a+1) ≤ D) :
    let s := cubeSides (C.period p * C.denominator N)
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    let Zshort := wilsonTransferTraceMoment C N p s ((a+1)+(n+1)) /
      (ev i)^((a+1)+(n+1))
    |(∫ U, wilsonReflectedPairObservable k a n F hL U
        ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).re -
      transferUncenteredDiagonal P (B (b i)) (n+1)| ≤
        M^2 * (D+2*(Zshort-1)) := by
  let s := cubeSides (C.period p * C.denominator N)
  let T := wilsonTransferOperator C N p s
  let P := wilsonNormalizedTransfer C N p (ev i)
  let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
  let r : I → ℝ := fun j => ev j / ev i
  let L := (s timeAxis).val
  let short := (a+1)+(n+1)
  let Zfull := wilsonTransferTraceMoment C N p s L / (ev i)^L
  let Zshort := wilsonTransferTraceMoment C N p s short / (ev i)^short
  let E := ∫ U, wilsonReflectedPairObservable k a n F hL U
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar
  have hr : ∀ j, 0 ≤ r j := fun j => div_nonneg (hn j) hi.le
  have hr1 : ∀ j, r j ≤ 1 := fun j => (div_le_one hi).mpr (hmax j)
  have hri : r i = 1 := div_self (ne_of_gt hi)
  have hPe (j : I) : P (b j) = (r j : ℂ) • b j :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev j) (b j) (he j)
  have hsum (t : ℕ) (ht : 0 < t) :
      HasSum (fun j => r j^t) (wilsonTransferTraceMoment C N p s t / (ev i)^t) := by
    have hs := (wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b ev he t ht).div_const ((ev i)^t)
    simpa only [r, div_pow] using hs
  have hfull : HasSum (fun j => r j^L) Zfull := hsum L (s timeAxis).pos
  have hshort : HasSum (fun j => r j^short) Zshort := hsum short (by dsimp [short]; omega)
  have hfull1 : 1 ≤ Zfull := by
    simpa only [hri, one_pow] using (le_hasSum hfull i (fun j _ => pow_nonneg (hr j) _))
  have hperiod : L = short + ((k+1)+(k+1)) := by
    change (k+1)+(n+1)+(k+1)+(a+1) = L at hL
    dsimp [short]
    omega
  have hZle : Zfull ≤ Zshort := by
    apply hasSum_le _ hfull hshort
    intro j
    rw [hperiod, pow_add]
    have hp : r j^((k+1)+(k+1)) ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hr j) (hr1 j) ((k+1)+(k+1))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (pow_nonneg (hr j) short)
  have hsad : T.adjoint = T := by
    change IsSelfAdjoint T
    exact wilsonTransferOperator_selfAdjoint C N p s
  have hT : ‖T‖ ≤ ev i :=
    transferSelfAdjointEigenbasis_norm_le T hsad b ev (ev i) hi.le he hn hmax
  have hB : ‖B‖ ≤ M :=
    wilsonNormalizedMarkedPairOperator_norm_le C N p k (ev i) hi F hF M hM0 hM hT
  have hBS : HasSum (fun j => (inner ℂ (b j) (B.adjoint
        ((P^(n+1)) (B ((P^(a+1)) (b j)))))).re) (Zfull * E.re) := by
    have hs := Complex.hasSum_re
      (wilsonPublicReflectedPair_normalizedTrace_hasSum C N p hβ k a n (ev i) F hF M hM0 hM hL b)
    change HasSum (fun j => (inner ℂ (b j) (B.adjoint
        ((P^(n+1)) (B ((P^(a+1)) (b j)))))).re) (((Zfull : ℂ) * E).re) at hs
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hs
  obtain ⟨hs,herr⟩ := transferThermalBasisNumerator_compare_fullDenominator P B b r i
    (a+1) (n+1) Zshort Zfull D hPe hr hr1 hri hshort hfull1 hZle hD hdec
  have hEq : E.re = transferThermalBasisNumerator P B b r (a+1) (n+1)/Zfull := by
    apply (eq_div_iff (ne_of_gt (zero_lt_one.trans_le hfull1))).2
    rw [mul_comm]
    exact hBS.unique hs
  have hZshort1 : 1 ≤ Zshort := hfull1.trans hZle
  have hDnonneg : 0 ≤ D+2*(Zshort-1) := by linarith only [hD,hZshort1]
  change |E.re - transferUncenteredDiagonal P (B (b i)) (n+1)| ≤ M^2*(D+2*(Zshort-1))
  rw [hEq]
  exact herr.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hB 2) hDnonneg)

end YangMills

#print axioms YangMills.wilsonReflectedPairBlocks
#print axioms YangMills.wilsonReflectedPairBlocks_measurable
#print axioms YangMills.wilsonReflectedPairBlocks_norm_le
#print axioms YangMills.wilsonReflectedPairBlocks_length
#print axioms YangMills.wilsonReflectedPairCut
#print axioms YangMills.wilsonReflectedPairObservable
#print axioms YangMills.wilsonPublicReflectedPair_integral_eq_convolution
#print axioms YangMills.wilsonPublicReflectedPair_trace_hasSum
#print axioms YangMills.wilsonNormalizedMarkedPairOperator
#print axioms YangMills.transferPairedTrace_real_smul
#print axioms YangMills.wilsonPublicReflectedPair_normalizedTrace_hasSum
#print axioms YangMills.wilsonNormalizedMarkedPairOperator_norm_le
#print axioms YangMills.transferSelfAdjointEigenbasis_norm_le

#print axioms YangMills.transferThermalNormalizedError_fullDenominator_le
#print axioms YangMills.transferThermalBasisNumerator_compare_fullDenominator

#print axioms YangMills.wilsonPublicReflectedPair_thermalComparison
