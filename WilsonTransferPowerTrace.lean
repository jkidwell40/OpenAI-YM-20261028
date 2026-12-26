import WilsonTransferCycle

/-!
# Stage 8.6E — Trace of operator powers as convergent Wilson feature moments

COMPILATION CANDIDATE. Stage 8.6D passed at commit
ff772e4d913237d6d75dc34951721a3e8da59b60 (223 cumulative axiom reports).

Work on the original complex spatial L². For a bounded self-adjoint S,
first sum <S e_i, T S e_i>. Its Taylor/Gram terms are nonnegative;
Parseval gives their row sums as the squared norms of the actual
Wilson tensor feature vectors after S. A uniform op-norm bound against
the already verified one-step diagonal series proves summability.
Polarize with 1+S and 1-S to obtain the mixed trace of T S, with
convergence on both sides, then specialize to S = T^m. No countability
assumption on the Hilbert basis and no assumed spectral representation.

This gives the operator-side feature moment formula; identifying that
feature moment sum with the chain diagonal integral is the next step.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Parseval after a bounded symmetric map -/

theorem transferL2Gram_conjugated_basisTrace_hasSum {X κ ι : Type*}
    [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (v : X → κ → ℝ) (hm : ∀ k, Measurable (fun x => v x k))
    (hb : ∀ x k, ‖v x k‖ ≤ 1)
    (S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)
    (hS : (S : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => (transferL2KernelQuadratic μ (S (b i))
      (fun q => transferRealGram v q.1 q.2)).re)
      (∑ k, ‖S (transferRealFeatureL2 μ (fun x => v x k) (hm k) (fun x => hb x k))‖^2) := by
  classical
  let w : κ → Lp ℂ 2 μ := fun k =>
    transferRealFeatureL2 μ (fun x => v x k) (hm k) (fun x => hb x k)
  have hw (k : κ) (i : ι) :
      ⟪S (w k), b i⟫_ℂ = ∫ x, (v x k : ℂ) * S (b i) x ∂μ := by
    calc
      _ = ⟪w k, S (b i)⟫_ℂ := hS (w k) (b i)
      _ = _ := transferRealFeatureL2_inner_eq_moment μ (fun x => v x k)
        (hm k) (fun x => hb x k) (S (b i))
  have hq (i : ι) : (transferL2KernelQuadratic μ (S (b i))
      (fun q => transferRealGram v q.1 q.2)).re = ∑ k, ‖⟪S (w k), b i⟫_ℂ‖^2 := by
    rw [transferL2Gram_quadratic_eq_moments μ (S (b i)) v hm hb]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hw k i]
    exact transferComplex_conj_mul_re_norm_sq _
  have hs : HasSum (fun i : ι => ∑ k : κ, ‖⟪S (w k), b i⟫_ℂ‖^2)
      (∑ k : κ, ‖S (w k)‖^2) :=
    hasSum_sum (fun k _ => transferHilbertBasis_hasSum_inner_norm_sq b (S (w k)))
  simpa only [hq, w] using hs

/-! ## The actual Haar-averaged Wilson features as L² vectors -/

def transferWilsonFeatureL2 {g : GaugeGroup} (C : WilsonFamily g)
    (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ)
    (k : TransferWilsonTensorIndex g s n) : WilsonTransferL2 C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferRealFeatureL2 (transferSpatialPrior C s)
    (fun A => transferWilsonAveragedTensor C β n A k)
    (transferWilsonAveragedTensor_measurable C β hβ s n k)
    (fun A => transferWilsonAveragedTensor_norm_le_one C β hβ s n A k)

theorem transferWilsonFeatureL2_sum_norm_sq {g : GaugeGroup} (C : WilsonFamily g)
    (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ) :
    (∑ k : TransferWilsonTensorIndex g s n, ‖transferWilsonFeatureL2 C β hβ s n k‖^2) =
      ∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C β n A A
        ∂transferSpatialPrior C s := by
  classical
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n]
  unfold transferRealGram
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    unfold transferWilsonFeatureL2
    rw [transferRealFeatureL2_norm_sq]
    simp only [pow_two]
  · intro k _
    simpa only [pow_two] using
      transferRealFeature_square_integrable (transferSpatialPrior C s)
        (fun A => transferWilsonAveragedTensor C β n A k)
        (transferWilsonAveragedTensor_measurable C β hβ s n k)
        (fun A => transferWilsonAveragedTensor_norm_le_one C β hβ s n A k)

theorem transferWilsonAveragedPower_conjugatedTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s)
    (hS : (S : WilsonTransferL2 C s →ₗ[ℂ] WilsonTransferL2 C s).IsSymmetric)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (transferL2KernelQuadratic (transferSpatialPrior C s) (S (b i))
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re)
      (∑ k : TransferWilsonTensorIndex g s n, ‖S (transferWilsonFeatureL2 C β hβ s n k)‖^2) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n]
  exact transferL2Gram_conjugated_basisTrace_hasSum (transferSpatialPrior C s)
    (fun (A : TransferSpatialLinks g s) (k : TransferWilsonTensorIndex g s n) =>
      transferWilsonAveragedTensor C β n A k)
    (transferWilsonAveragedTensor_measurable C β hβ s n)
    (transferWilsonAveragedTensor_norm_le_one C β hβ s n) S hS b

/-! ## Nonnegative conjugated trace with an explicit summable bound -/

def transferWilsonConjugatedTraceTerm {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) (n : ℕ) : ℝ :=
  transferWilsonTaylorCoeff g s (C.beta N p) n *
    ∑ k : TransferWilsonTensorIndex g s n,
      ‖S (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)‖^2

theorem transferWilsonConjugatedTraceTerm_summable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) :
    Summable (transferWilsonConjugatedTraceTerm C N p s hβ S) := by
  classical
  let a := transferWilsonTaylorCoeff g s (C.beta N p)
  let w := fun n (k : TransferWilsonTensorIndex g s n) =>
    transferWilsonFeatureL2 C (C.beta N p) hβ s n k
  let D : ℕ → ℝ := fun n =>
    ∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C (C.beta N p) n A A
      ∂transferSpatialPrior C s
  have hmajor : Summable (fun n => ‖S‖^2 * (a n * D n)) :=
    ((wilsonOneStepKernel_diagonal_hasSum C N p s hβ).mul_left (‖S‖^2)).summable
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hmajor
  · unfold transferWilsonConjugatedTraceTerm
    exact mul_nonneg (transferWilsonTaylorCoeff_nonneg g s (C.beta N p) hβ n)
      (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  · have hsum : (∑ k : TransferWilsonTensorIndex g s n, ‖S (w n k)‖^2) ≤
        ‖S‖^2 * (∑ k : TransferWilsonTensorIndex g s n, ‖w n k‖^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      calc
        _ ≤ (‖S‖ * ‖w n k‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm (w n k)) 2
        _ = _ := mul_pow _ _ _
    have hd : (∑ k : TransferWilsonTensorIndex g s n, ‖w n k‖^2) = D n :=
      transferWilsonFeatureL2_sum_norm_sq C (C.beta N p) hβ s n
    change a n * (∑ k : TransferWilsonTensorIndex g s n, ‖S (w n k)‖^2) ≤
      ‖S‖^2 * (a n * D n)
    rw [hd] at hsum
    calc
      _ ≤ a n * (‖S‖^2 * D n) :=
        mul_le_mul_of_nonneg_left hsum (transferWilsonTaylorCoeff_nonneg g s (C.beta N p) hβ n)
      _ = _ := by ring

theorem wilsonTransferOperator_conjugatedTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s)
    (hS : IsSelfAdjoint S)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (⟪S (b i), wilsonTransferOperator C N p s (S (b i))⟫_ℂ).re)
      (∑' n, transferWilsonConjugatedTraceTerm C N p s hβ S n) := by
  let β := C.beta N p
  let a := transferWilsonTaylorCoeff g s β
  let Q : ℕ → ι → ℝ := fun n i =>
    (transferL2KernelQuadratic (transferSpatialPrior C s) (S (b i))
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re
  have hnonneg (n : ℕ) (i : ι) : 0 ≤ a n * Q n i :=
    mul_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)
      (transferWilsonAveragedPower_L2_nonneg C β hβ s n (S (b i)))
  have hrow (n : ℕ) : HasSum (fun i => a n * Q n i)
      (transferWilsonConjugatedTraceTerm C N p s hβ S n) :=
    (transferWilsonAveragedPower_conjugatedTrace_hasSum C β hβ s n S
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) b).mul_left (a n)
  have hcol (i : ι) : HasSum (fun n => a n * Q n i)
      (⟪S (b i), wilsonTransferOperator C N p s (S (b i))⟫_ℂ).re :=
    wilsonTransferOperator_quadratic_hasSum C N p s hβ (S (b i))
  exact transferHasSum_swap_nonneg (fun n i => a n * Q n i)
    (transferWilsonConjugatedTraceTerm C N p s hβ S)
    (fun i => (⟪S (b i), wilsonTransferOperator C N p s (S (b i))⟫_ℂ).re)
    _ hnonneg hrow (transferWilsonConjugatedTraceTerm_summable C N p s hβ S).hasSum hcol

/-! ## Polarization: obtain the mixed trace without a signed Fubini assumption -/

theorem transferSymmetric_quadratic_polarization {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (hT : (T : H →ₗ[ℂ] H).IsSymmetric) (x y : H) :
    (1/4 : ℝ) * ((⟪x+y, T (x+y)⟫_ℂ).re - (⟪x-y, T (x-y)⟫_ℂ).re) =
      (⟪x, T y⟫_ℂ).re := by
  have hc : (⟪y, T x⟫_ℂ).re = (⟪x, T y⟫_ℂ).re := by
    calc
      _ = (⟪T x, y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) y (T x)
      _ = _ := congrArg Complex.re (hT x y)
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, Complex.add_re, Complex.sub_re, hc]
  ring

theorem transferNorm_sq_polarization {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x y : H) :
    (1/4 : ℝ) * (‖x+y‖^2 - ‖x-y‖^2) = (⟪x, y⟫_ℂ).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x+y),
    InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (x-y)]
  change (1/4 : ℝ) * ((⟪x+y, x+y⟫_ℂ).re - (⟪x-y, x-y⟫_ℂ).re) =
    (⟪x, y⟫_ℂ).re
  have hc : (⟪y, x⟫_ℂ).re = (⟪x, y⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) y x
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    Complex.add_re, Complex.sub_re, hc]
  ring

def transferWilsonMixedTraceTerm {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) (n : ℕ) : ℝ :=
  transferWilsonTaylorCoeff g s (C.beta N p) n *
    ∑ k : TransferWilsonTensorIndex g s n,
      (⟪transferWilsonFeatureL2 C (C.beta N p) hβ s n k,
        S (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)⟫_ℂ).re

theorem transferWilsonMixedTraceTerm_eq_polarized {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) (n : ℕ) :
    (1/4 : ℝ) * (transferWilsonConjugatedTraceTerm C N p s hβ (1+S) n -
      transferWilsonConjugatedTraceTerm C N p s hβ (1-S) n) =
      transferWilsonMixedTraceTerm C N p s hβ S n := by
  classical
  let a := transferWilsonTaylorCoeff g s (C.beta N p) n
  let w : TransferWilsonTensorIndex g s n → WilsonTransferL2 C s := fun k =>
    transferWilsonFeatureL2 C (C.beta N p) hβ s n k
  change (1/4 : ℝ) * (a * (∑ k, ‖(1+S) (w k)‖^2) -
      a * (∑ k, ‖(1-S) (w k)‖^2)) = a * ∑ k, (⟪w k, S (w k)⟫_ℂ).re
  simp only [add_apply, sub_apply, one_apply_eq_self]
  calc
    _ = a * ((1/4 : ℝ) * ((∑ k, ‖w k + S (w k)‖^2) -
          (∑ k, ‖w k - S (w k)‖^2))) := by ring
    _ = a * ∑ k, (1/4 : ℝ) * (‖w k + S (w k)‖^2 - ‖w k - S (w k)‖^2) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    _ = _ := by
      apply congrArg (fun r : ℝ => a * r)
      apply Finset.sum_congr rfl
      intro k _
      exact transferNorm_sq_polarization (w k) (S (w k))

theorem transferWilsonMixedTraceTerm_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) :
    HasSum (transferWilsonMixedTraceTerm C N p s hβ S)
      ((1/4 : ℝ) * ((∑' n, transferWilsonConjugatedTraceTerm C N p s hβ (1+S) n) -
        (∑' n, transferWilsonConjugatedTraceTerm C N p s hβ (1-S) n))) := by
  have hp := (transferWilsonConjugatedTraceTerm_summable C N p s hβ (1+S)).hasSum
  have hm := (transferWilsonConjugatedTraceTerm_summable C N p s hβ (1-S)).hasSum
  have h := (hp.sub hm).mul_left (1/4 : ℝ)
  have h' : HasSum (fun n => (1/4 : ℝ) *
      (transferWilsonConjugatedTraceTerm C N p s hβ (1+S) n -
        transferWilsonConjugatedTraceTerm C N p s hβ (1-S) n)) _ := h
  simpa only [transferWilsonMixedTraceTerm_eq_polarized] using h'

/-- Mixed trace of T S in every complete orthonormal basis. It is
the convergent series of the actual Wilson feature moments of S. -/
theorem wilsonTransferOperator_productTrace_hasSum_features {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (S : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) (hS : IsSelfAdjoint S)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (⟪b i, wilsonTransferOperator C N p s (S (b i))⟫_ℂ).re)
      (∑' n, transferWilsonMixedTraceTerm C N p s hβ S n) := by
  have hOne : IsSelfAdjoint (1 : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) :=
    IsSelfAdjoint.one (WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s)
  have hR : IsSelfAdjoint (1 + S) := IsSelfAdjoint.add hOne hS
  have hL : IsSelfAdjoint (1 - S) := IsSelfAdjoint.sub hOne hS
  have hp := wilsonTransferOperator_conjugatedTrace_hasSum C N p s hβ (1+S) hR b
  have hm := wilsonTransferOperator_conjugatedTrace_hasSum C N p s hβ (1-S) hL b
  have hpoint (i : ι) :
      (1/4 : ℝ) * ((⟪(1+S) (b i), wilsonTransferOperator C N p s ((1+S) (b i))⟫_ℂ).re -
        (⟪(1-S) (b i), wilsonTransferOperator C N p s ((1-S) (b i))⟫_ℂ).re) =
        (⟪b i, wilsonTransferOperator C N p s (S (b i))⟫_ℂ).re := by
    simpa only [add_apply, sub_apply, one_apply_eq_self]
      using transferSymmetric_quadratic_polarization (wilsonTransferOperator C N p s)
        (wilsonTransferOperator_symmetric C N p s) (b i) (S (b i))
  have hs := (hp.sub hm).mul_left (1/4 : ℝ)
  rw [(transferWilsonMixedTraceTerm_hasSum C N p s hβ S).tsum_eq]
  have hs' : HasSum (fun i => (1/4 : ℝ) *
      ((⟪(1+S) (b i), wilsonTransferOperator C N p s ((1+S) (b i))⟫_ℂ).re -
        (⟪(1-S) (b i), wilsonTransferOperator C N p s ((1-S) (b i))⟫_ℂ).re)) _ := hs
  simpa only [hpoint] using hs'

/-! ## The actual operator powers -/

theorem wilsonTransferOperator_powerTrace_hasSum_features {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m : ℕ) {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (⟪b i, ((wilsonTransferOperator C N p s)^(m+1)) (b i)⟫_ℂ).re)
      (∑' n, transferWilsonMixedTraceTerm C N p s hβ ((wilsonTransferOperator C N p s)^m) n) := by
  have h := wilsonTransferOperator_productTrace_hasSum_features C N p s hβ
    ((wilsonTransferOperator C N p s)^m) ((wilsonTransferOperator_selfAdjoint C N p s).pow m) b
  simpa only [pow_succ', mul_apply_eq_comp] using h

theorem wilsonTransferOperator_powerTrace_basis_independent {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m : ℕ) {ι ι' : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s))
    (b' : HilbertBasis ι' ℂ (WilsonTransferL2 C s)) :
    (∑' i, (⟪b i, ((wilsonTransferOperator C N p s)^(m+1)) (b i)⟫_ℂ).re) =
      (∑' i, (⟪b' i, ((wilsonTransferOperator C N p s)^(m+1)) (b' i)⟫_ℂ).re) :=
  (wilsonTransferOperator_powerTrace_hasSum_features C N p s hβ m b).tsum_eq.trans
    (wilsonTransferOperator_powerTrace_hasSum_features C N p s hβ m b').tsum_eq.symm

end YangMills

#print axioms YangMills.transferL2Gram_conjugated_basisTrace_hasSum
#print axioms YangMills.transferWilsonFeatureL2
#print axioms YangMills.transferWilsonFeatureL2_sum_norm_sq
#print axioms YangMills.transferWilsonAveragedPower_conjugatedTrace_hasSum
#print axioms YangMills.transferWilsonConjugatedTraceTerm
#print axioms YangMills.transferWilsonConjugatedTraceTerm_summable
#print axioms YangMills.wilsonTransferOperator_conjugatedTrace_hasSum
#print axioms YangMills.transferSymmetric_quadratic_polarization
#print axioms YangMills.transferNorm_sq_polarization
#print axioms YangMills.transferWilsonMixedTraceTerm
#print axioms YangMills.transferWilsonMixedTraceTerm_eq_polarized
#print axioms YangMills.transferWilsonMixedTraceTerm_hasSum
#print axioms YangMills.wilsonTransferOperator_productTrace_hasSum_features
#print axioms YangMills.wilsonTransferOperator_powerTrace_hasSum_features
#print axioms YangMills.wilsonTransferOperator_powerTrace_basis_independent
