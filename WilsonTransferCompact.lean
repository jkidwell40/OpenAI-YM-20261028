import WilsonTransferPartitionTrace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Stage 8.7A — Compactness of the actual Wilson transfer operator

COMPILATION CANDIDATE. Stage 8.6F verified at commit
c8789d8009d1698c6fc4a6dd2aceae014169efd5 (247 cumulative axiom reports).

Construct finite sums of rank-one operators from the original Haar-averaged
Wilson tensor feature vectors. Bound their operator norms by the same
summable diagonal Taylor series already verified. Identify their norm
sum with the actual Wilson transfer operator by equality of complex
quadratic forms (complex polarization, not an assumption of self-adjoint
spectral decomposition). Each summand is compact, and compact operators
are closed under operator-norm limits.

This is a compactness bridge for later spectral analysis, not a uniform
gap theorem. No new hypotheses beyond nonnegative Wilson coupling.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate Topology

/-! ## Generic compact rank-one and finite-sum operators -/

theorem transferRankOne_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (w : H) :
    IsCompactOperator (rankOne ℂ w w) := by
  rw [rankOne_def']
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ w)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ w)

theorem transferCompact_finset_sum {H ι : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (t : Finset ι) (R : ι → H →L[ℂ] H)
    (hR : ∀ i ∈ t, IsCompactOperator (R i)) :
    IsCompactOperator (∑ i ∈ t, R i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, ContinuousLinearMap.coe_zero] using
      (isCompactOperator_zero (M₁ := H) (M₂ := H))
  | @insert i t hit ih =>
    rw [Finset.sum_insert hit]
    exact (hR i (Finset.mem_insert_self i t)).add
      (ih (fun j hj => hR j (Finset.mem_insert_of_mem hj)))

/-! ## Finite feature operators and their summable norm bound -/

/-- The actual degree-n term of the Haar-integrated Wilson feature expansion. -/
def transferWilsonRankOneTerm {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (n : ℕ) : WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s :=
  (transferWilsonTaylorCoeff g s (C.beta N p) n : ℂ) •
    ∑ k : TransferWilsonTensorIndex g s n,
      rankOne ℂ (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)
        (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)

theorem transferWilsonRankOneTerm_compact {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (n : ℕ) : IsCompactOperator (transferWilsonRankOneTerm C N p s hβ n) := by
  classical
  unfold transferWilsonRankOneTerm
  have h : IsCompactOperator (∑ k : TransferWilsonTensorIndex g s n,
      rankOne ℂ (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)
        (transferWilsonFeatureL2 C (C.beta N p) hβ s n k)) :=
    transferCompact_finset_sum Finset.univ _ (fun k _ => transferRankOne_compact _)
  simpa only [FunLike.coe_smul, FunLike.coe_sum] using
    (h.smul (transferWilsonTaylorCoeff g s (C.beta N p) n : ℂ))

theorem transferWilsonRankOneTerm_norm_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (n : ℕ) :
    ‖transferWilsonRankOneTerm C N p s hβ n‖ ≤
      transferWilsonTaylorCoeff g s (C.beta N p) n *
        (∫ A : TransferSpatialLinks g s, transferWilsonAveragedPower C (C.beta N p) n A A
          ∂transferSpatialPrior C s) := by
  classical
  let a := transferWilsonTaylorCoeff g s (C.beta N p) n
  let w : TransferWilsonTensorIndex g s n → WilsonTransferL2 C s :=
    fun k => transferWilsonFeatureL2 C (C.beta N p) hβ s n k
  have ha : 0 ≤ a := transferWilsonTaylorCoeff_nonneg g s (C.beta N p) hβ n
  change ‖(a : ℂ) • (∑ k, rankOne ℂ (w k) (w k))‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
  calc
    _ ≤ a * ∑ k, ‖rankOne ℂ (w k) (w k)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha
    _ = a * ∑ k, ‖w k‖^2 := by simp only [norm_rankOne, pow_two]
    _ = _ := congrArg (fun r : ℝ => a * r)
      (transferWilsonFeatureL2_sum_norm_sq C (C.beta N p) hβ s n)

theorem transferWilsonRankOneTerm_norm_summable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    Summable (fun n => ‖transferWilsonRankOneTerm C N p s hβ n‖) :=
  (wilsonOneStepKernel_diagonal_hasSum C N p s hβ).summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (transferWilsonRankOneTerm_norm_le C N p s hβ)

/-! ## Exact complex quadratic form of each feature term -/

theorem transferWilsonRankOneTerm_inner {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (n : ℕ) (f : WilsonTransferL2 C s) :
    ⟪f, transferWilsonRankOneTerm C N p s hβ n f⟫_ℂ =
      (transferWilsonTaylorCoeff g s (C.beta N p) n : ℂ) *
        transferL2KernelQuadratic (transferSpatialPrior C s) f
          (fun q => transferWilsonAveragedPower C (C.beta N p) n q.1 q.2) := by
  classical
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  let a := transferWilsonTaylorCoeff g s (C.beta N p) n
  let w : TransferWilsonTensorIndex g s n → WilsonTransferL2 C s :=
    fun k => transferWilsonFeatureL2 C (C.beta N p) hβ s n k
  let v : TransferSpatialLinks g s → TransferWilsonTensorIndex g s n → ℝ :=
    fun A k => transferWilsonAveragedTensor C (C.beta N p) n A k
  have hm (k : TransferWilsonTensorIndex g s n) : Measurable (fun A => v A k) :=
    transferWilsonAveragedTensor_measurable C (C.beta N p) hβ s n k
  have hb (A : TransferSpatialLinks g s) (k : TransferWilsonTensorIndex g s n) :
      ‖v A k‖ ≤ 1 := transferWilsonAveragedTensor_norm_le_one C (C.beta N p) hβ s n A k
  have hw (k : TransferWilsonTensorIndex g s n) :
      ⟪w k, f⟫_ℂ = ∫ A, (v A k : ℂ) * f A ∂transferSpatialPrior C s :=
    transferRealFeatureL2_inner_eq_moment (transferSpatialPrior C s) (fun A => v A k)
      (hm k) (fun A => hb A k) f
  change ⟪f, ((a : ℂ) • (∑ k, rankOne ℂ (w k) (w k))) f⟫_ℂ = _
  simp only [ContinuousLinearMap.smul_apply, inner_smul_right,
    ContinuousLinearMap.sum_apply, inner_sum, rankOne_apply]
  simp only [transferWilsonAveragedPower_eq_gram C (C.beta N p) hβ s n]
  rw [transferL2Gram_quadratic_eq_moments (transferSpatialPrior C s) f v hm hb]
  apply congrArg (fun z : ℂ => (a : ℂ) * z)
  apply Finset.sum_congr rfl
  intro k _
  rw [← hw k, ← inner_conj_symm f (w k)]
  ring

theorem wilsonTransferOperator_complexQuadratic_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (f : WilsonTransferL2 C s) :
    HasSum (fun n : ℕ => (transferWilsonTaylorCoeff g s (C.beta N p) n : ℂ) *
      transferL2KernelQuadratic (transferSpatialPrior C s) f
        (fun q => transferWilsonAveragedPower C (C.beta N p) n q.1 q.2))
      ⟪f, wilsonTransferOperator C N p s f⟫_ℂ := by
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
  rw [wilsonTransferOperator_inner_eq_kernelQuadratic]
  simpa only [transferL2KernelQuadratic_realScale, β, μ, a, P] using hsum

/-! ## Norm convergence to the actual transfer operator -/

theorem wilsonTransferOperator_rankOne_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    HasSum (transferWilsonRankOneTerm C N p s hβ) (wilsonTransferOperator C N p s) := by
  let H := WilsonTransferL2 C s
  let R := transferWilsonRankOneTerm C N p s hβ
  let T := wilsonTransferOperator C N p s
  have hs : Summable R := Summable.of_norm (transferWilsonRankOneTerm_norm_summable C N p s hβ)
  let S : H →L[ℂ] H := ∑' n, R n
  have hquad (f : H) : ⟪f, S f⟫_ℂ = ⟪f, T f⟫_ℂ := by
    let F : (H →L[ℂ] H) →L[ℂ] ℂ :=
      (innerSL ℂ f).comp (ContinuousLinearMap.apply ℂ H f)
    have h : HasSum (fun n => ⟪f, R n f⟫_ℂ) ⟪f, S f⟫_ℂ :=
      hs.hasSum.mapL F
    have ht : HasSum (fun n => ⟪f, R n f⟫_ℂ) ⟪f, T f⟫_ℂ := by
      have he : (fun n : ℕ => ⟪f, R n f⟫_ℂ) =
          (fun n => (transferWilsonTaylorCoeff g s (C.beta N p) n : ℂ) *
            transferL2KernelQuadratic (transferSpatialPrior C s) f
              (fun q => transferWilsonAveragedPower C (C.beta N p) n q.1 q.2)) :=
        funext (fun n => transferWilsonRankOneTerm_inner C N p s hβ n f)
      rw [he]
      exact wilsonTransferOperator_complexQuadratic_hasSum C N p s hβ f
    exact h.unique ht
  have hl : (S : H →ₗ[ℂ] H) = (T : H →ₗ[ℂ] H) := by
    apply (ext_inner_map (S : H →ₗ[ℂ] H) (T : H →ₗ[ℂ] H)).mp
    intro f
    change ⟪S f, f⟫_ℂ = ⟪T f, f⟫_ℂ
    rw [← inner_conj_symm (S f) f, ← inner_conj_symm (T f) f, hquad f]
  have heq : S = T := by
    apply ContinuousLinearMap.ext
    intro f
    exact DFunLike.congr_fun hl f
  have hR : HasSum R S := hs.hasSum
  rw [heq] at hR
  exact hR

/-- Compactness in the actual norm topology, not just a formal trace criterion. -/
theorem wilsonTransferOperator_isCompactOperator {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    IsCompactOperator (wilsonTransferOperator C N p s) := by
  let R := transferWilsonRankOneTerm C N p s hβ
  have hlim : Tendsto (fun t : Finset ℕ => ∑ n ∈ t, R n) atTop
      (𝓝 (wilsonTransferOperator C N p s)) :=
    wilsonTransferOperator_rankOne_hasSum C N p s hβ
  have hfinite (t : Finset ℕ) :
      IsCompactOperator ((∑ n ∈ t, R n) :
        WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s) :=
    by
      simpa only [FunLike.coe_sum] using
        (transferCompact_finset_sum t R
          (fun n _ => transferWilsonRankOneTerm_compact C N p s hβ n))
  exact isCompactOperator_of_tendsto
    (F := fun t : Finset ℕ => ∑ n ∈ t, R n) hlim
    (Filter.Eventually.of_forall hfinite)

end YangMills

#print axioms YangMills.transferRankOne_compact
#print axioms YangMills.transferCompact_finset_sum
#print axioms YangMills.transferWilsonRankOneTerm
#print axioms YangMills.transferWilsonRankOneTerm_compact
#print axioms YangMills.transferWilsonRankOneTerm_norm_le
#print axioms YangMills.transferWilsonRankOneTerm_norm_summable
#print axioms YangMills.transferWilsonRankOneTerm_inner
#print axioms YangMills.wilsonTransferOperator_complexQuadratic_hasSum
#print axioms YangMills.wilsonTransferOperator_rankOne_hasSum
#print axioms YangMills.wilsonTransferOperator_isCompactOperator
