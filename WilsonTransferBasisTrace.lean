import WilsonTransferFiniteTrace
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Stage 8.6B — Exact one-step Wilson trace in every Hilbert basis

COMPILATION CANDIDATE. Stage 8.6A was verified at commit
b37349291102f54b09110cafaa2848df338e4165 (184 cumulative axiom reports).

Replace finite Bessel bounds by the exact Hilbert-basis Parseval identity
for the existing Haar-averaged tensor features. Use nonnegative double
series interchange to sum the actual Wilson operator's diagonal over any
Hilbert basis, with no countability or finite-dimensionality assumption
on the index type. The result identifies its positive trace with the
one-step kernel diagonal integral. No trace-of-powers or periodic
partition-function trace equality is asserted in this file.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Exact Parseval for the complex Hilbert space -/

theorem transferComplex_conj_mul_re_norm_sq (z : ℂ) :
    (conj z * z).re = ‖z‖^2 := by
  have hn := RCLike.norm_sq_eq_def (z := z)
  change ‖z‖^2 = z.re * z.re + z.im * z.im at hn
  rw [hn, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem transferHilbertBasis_hasSum_inner_norm_sq {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis ι ℂ H) (x : H) :
    HasSum (fun i => ‖⟪x, b i⟫_ℂ‖^2) (‖x‖^2) := by
  have h := Complex.hasSum_re (b.hasSum_inner_mul_inner x x)
  have hterm (i : ι) :
      (⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ).re = ‖⟪x, b i⟫_ℂ‖^2 := by
    have hc : conj (⟪x, b i⟫_ℂ) = ⟪b i, x⟫_ℂ := inner_conj_symm (b i) x
    calc
      _ = (conj (⟪x, b i⟫_ℂ) * ⟪x, b i⟫_ℂ).re := by rw [hc, mul_comm]
      _ = _ := transferComplex_conj_mul_re_norm_sq _
  have hself : (⟪x, x⟫_ℂ).re = ‖x‖^2 :=
    (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  simpa only [hterm, hself] using h

/-! ## The finite Gram trace is exact in a complete Hilbert basis -/

theorem transferL2Gram_basisTrace_hasSum {X κ ι : Type*}
    [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (v : X → κ → ℝ) (hm : ∀ k, Measurable (fun x => v x k))
    (hb : ∀ x k, ‖v x k‖ ≤ 1)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => (transferL2KernelQuadratic μ (b i)
      (fun q => transferRealGram v q.1 q.2)).re)
      (∫ x, transferRealGram v x x ∂μ) := by
  classical
  let w : κ → Lp ℂ 2 μ := fun k =>
    transferRealFeatureL2 μ (fun x => v x k) (hm k) (fun x => hb x k)
  have hw (k : κ) (i : ι) :
      ⟪w k, b i⟫_ℂ = ∫ x, (v x k : ℂ) * b i x ∂μ :=
    transferRealFeatureL2_inner_eq_moment μ (fun x => v x k) (hm k) (fun x => hb x k) (b i)
  have hq (i : ι) : (transferL2KernelQuadratic μ (b i)
      (fun q => transferRealGram v q.1 q.2)).re = ∑ k, ‖⟪w k, b i⟫_ℂ‖^2 := by
    rw [transferL2Gram_quadratic_eq_moments μ (b i) v hm hb]
    simp only [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← hw k i]
    let z : ℂ := ⟪w k, b i⟫_ℂ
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
  have hs : HasSum (fun i : ι => ∑ k : κ, ‖⟪w k, b i⟫_ℂ‖^2)
      (∑ k : κ, ‖w k‖^2) :=
    hasSum_sum (fun k _ => transferHilbertBasis_hasSum_inner_norm_sq b (w k))
  simpa only [hq, hdiag] using hs

theorem transferWilsonAveragedPower_basisTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (transferL2KernelQuadratic (transferSpatialPrior C s) (b i)
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re)
      (∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C β n A A
        ∂transferSpatialPrior C s) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n]
  exact transferL2Gram_basisTrace_hasSum (transferSpatialPrior C s)
    (fun (A : TransferSpatialLinks g s) (k : TransferWilsonTensorIndex g s n) =>
      transferWilsonAveragedTensor C β n A k)
    (transferWilsonAveragedTensor_measurable C β hβ s n)
    (transferWilsonAveragedTensor_norm_le_one C β hβ s n) b

/-! ## Nonnegative double-series interchange with actual convergence -/

/-- If all entries are nonnegative and the sum of the row sums is finite,
the column sums (when specified by HasSum) sum to that same value. -/
theorem transferHasSum_swap_nonneg {I J : Type*}
    (F : I → J → ℝ) (r : I → ℝ) (c : J → ℝ) (S : ℝ)
    (hn : ∀ i j, 0 ≤ F i j)
    (hrow : ∀ i, HasSum (F i) (r i))
    (hrows : HasSum r S)
    (hcol : ∀ j, HasSum (fun i => F i j) (c j)) :
    HasSum c S := by
  have hr_eq : (fun i => ∑' j, F i j) = r :=
    funext (fun i => (hrow i).tsum_eq)
  have hc_eq : (fun j => ∑' i, F i j) = c :=
    funext (fun j => (hcol j).tsum_eq)
  have hprod : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg (f := Function.uncurry F) (fun p => hn p.1 p.2)).2
    refine ⟨fun i => (hrow i).summable, ?_⟩
    change Summable (fun i => ∑' j, F i j)
    rw [hr_eq]
    exact hrows.summable
  have hprod' : Summable (fun p : J × I => F p.2 p.1) := hprod.prod_symm
  have hcS : Summable (fun j => ∑' i, F i j) :=
    ((summable_prod_of_nonneg (f := fun p : J × I => F p.2 p.1)
      (fun p => hn p.2 p.1)).mp hprod').2
  rw [hc_eq] at hcS
  have hcomm : (∑' j, ∑' i, F i j) = ∑' i, ∑' j, F i j := hprod.tsum_comm
  have heq : (∑' j, c j) = S := by
    calc
      _ = ∑' j, ∑' i, F i j := by rw [hc_eq]
      _ = ∑' i, ∑' j, F i j := hcomm
      _ = S := by rw [hr_eq, hrows.tsum_eq]
  rw [← heq]
  exact hcS.hasSum

/-! ## The actual Wilson L² operator: one-step trace -/

/-- The real diagonal entries in every complete orthonormal basis form
an unconditionally convergent sum, equal to the integral of the actual
Wilson one-step kernel diagonal. -/
theorem wilsonTransferOperator_basisTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    HasSum (fun i => (⟪b i, wilsonTransferOperator C N p s (b i)⟫_ℂ).re)
      (∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
        ∂transferSpatialPrior C s) := by
  let β := C.beta N p
  let a := transferWilsonTaylorCoeff g s β
  let Q : ℕ → ι → ℝ := fun n i =>
    (transferL2KernelQuadratic (transferSpatialPrior C s) (b i)
      (fun q => transferWilsonAveragedPower C β n q.1 q.2)).re
  let D : ℕ → ℝ := fun n =>
    ∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C β n A A
      ∂transferSpatialPrior C s
  have hnonneg (n : ℕ) (i : ι) : 0 ≤ a n * Q n i :=
    mul_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)
      (transferWilsonAveragedPower_L2_nonneg C β hβ s n (b i))
  have hrow (n : ℕ) : HasSum (fun i => a n * Q n i) (a n * D n) :=
    (transferWilsonAveragedPower_basisTrace_hasSum C β hβ s n b).mul_left (a n)
  have hrows : HasSum (fun n => a n * D n)
      (∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
        ∂transferSpatialPrior C s) :=
    wilsonOneStepKernel_diagonal_hasSum C N p s hβ
  have hcol (i : ι) : HasSum (fun n => a n * Q n i)
      (⟪b i, wilsonTransferOperator C N p s (b i)⟫_ℂ).re :=
    wilsonTransferOperator_quadratic_hasSum C N p s hβ (b i)
  exact transferHasSum_swap_nonneg (fun n i => a n * Q n i)
    (fun n => a n * D n)
    (fun i => (⟪b i, wilsonTransferOperator C N p s (b i)⟫_ℂ).re)
    _ hnonneg hrow hrows hcol

theorem wilsonTransferOperator_basisTrace_eq {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) :
    (∑' i, (⟪b i, wilsonTransferOperator C N p s (b i)⟫_ℂ).re) =
      ∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
        ∂transferSpatialPrior C s :=
  (wilsonTransferOperator_basisTrace_hasSum C N p s hβ b).tsum_eq

theorem wilsonTransferOperator_basisTrace_independent {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p)
    {ι ι' : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s))
    (b' : HilbertBasis ι' ℂ (WilsonTransferL2 C s)) :
    (∑' i, (⟪b i, wilsonTransferOperator C N p s (b i)⟫_ℂ).re) =
      (∑' i, (⟪b' i, wilsonTransferOperator C N p s (b' i)⟫_ℂ).re) :=
  (wilsonTransferOperator_basisTrace_eq C N p s hβ b).trans
    (wilsonTransferOperator_basisTrace_eq C N p s hβ b').symm

/-- Explicitly exhibit a basis in which the convergent trace is attained. -/
theorem wilsonTransferOperator_basisTrace_exists {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) :
    ∃ (w : Set (WilsonTransferL2 C s)) (b : HilbertBasis w ℂ (WilsonTransferL2 C s)),
      HasSum (fun i => (⟪b i, wilsonTransferOperator C N p s (b i)⟫_ℂ).re)
        (∫ A : TransferSpatialLinks g s, wilsonOneStepKernel C N p s A A
          ∂transferSpatialPrior C s) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ (WilsonTransferL2 C s)
  exact ⟨w, b, wilsonTransferOperator_basisTrace_hasSum C N p s hβ b⟩

end YangMills

#print axioms YangMills.transferComplex_conj_mul_re_norm_sq
#print axioms YangMills.transferHilbertBasis_hasSum_inner_norm_sq
#print axioms YangMills.transferL2Gram_basisTrace_hasSum
#print axioms YangMills.transferWilsonAveragedPower_basisTrace_hasSum
#print axioms YangMills.transferHasSum_swap_nonneg
#print axioms YangMills.wilsonTransferOperator_basisTrace_hasSum
#print axioms YangMills.wilsonTransferOperator_basisTrace_eq
#print axioms YangMills.wilsonTransferOperator_basisTrace_independent
#print axioms YangMills.wilsonTransferOperator_basisTrace_exists
