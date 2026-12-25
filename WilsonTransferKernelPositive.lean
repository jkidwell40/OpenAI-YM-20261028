import WilsonTransferTensor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stage 8.5F — Exact Haar-integrated Wilson kernel Gram positivity

COMPILATION CANDIDATE. Stage 8.5E was verified at source commit
caee0a568edcd58d168f31ae3f4125f21ae48aa7 (143 axiom reports).

The entire exponential Taylor series is integrated twice using the
summable uniform scalar majorant from Stage 8.5E. The resulting sum is
the original Wilson one-step kernel, with both Haar integrations retained.
For nonnegative beta, finite real and complex Gram quadratic forms are
nonnegative. No L2 operator positivity or periodic operator trace identity
is asserted here.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate

/-! ## Series integration on a finite measure space

The summable uniform majorant supplies precisely the integrable bound
needed by Mathlib's dominated convergence theorem for series. -/

theorem transferHasSum_integral_uniformMajorant {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (F : ℕ → X → ℝ) (f : X → ℝ) (b : ℕ → ℝ)
    (hmeas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hbound : ∀ n x, ‖F n x‖ ≤ b n)
    (hb : Summable b)
    (hsum : ∀ x, HasSum (fun n => F n x) (f x)) :
    HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, f x ∂μ) := by
  have hi : Integrable (fun _ : X => ∑' n, b n) μ := integrable_const _
  exact MeasureTheory.hasSum_integral_of_dominated_convergence
    (fun n (_ : X) => b n) hmeas
    (fun n => Filter.Eventually.of_forall (hbound n))
    (Filter.Eventually.of_forall (fun _ => hb)) hi
    (Filter.Eventually.of_forall hsum)

/-! ## A single Haar integral of an exact Taylor power -/

def transferWilsonRightAveragedPower {g : GaugeGroup} (C : WilsonFamily g)
    (β : ℝ) {s : RectangularSides} (n : ℕ) (A B : TransferSpatialLinks g s) : ℝ :=
  ∫ V : TransferTemporalLinks g s,
    transferWilsonPowerWeight β n A (transferGaugeSpatial V B) ∂transferTemporalPrior C s

theorem transferWilsonRightAveragedPower_eq_sum {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A B : TransferSpatialLinks g s) :
    transferWilsonRightAveragedPower C β n A B =
      ∑ q : TransferWilsonTensorIndex g s n,
        transferWilsonTensorFeature β n A q * transferWilsonAveragedTensor C β n B q := by
  classical
  unfold transferWilsonRightAveragedPower
  simp only [transferWilsonPowerWeight_eq_tensor_sum]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, transferWilsonAveragedTensor]
  · intro q _
    exact (transferWilsonTensorFeature_gauge_integrable C β hβ s n B q).const_mul _

theorem transferWilsonRightAveragedPower_norm_le {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A B : TransferSpatialLinks g s) :
    ‖transferWilsonRightAveragedPower C β n A B‖ ≤
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  unfold transferWilsonRightAveragedPower
  have h := norm_integral_le_of_norm_le_const (μ := transferTemporalPrior C s)
    (f := fun V => transferWilsonPowerWeight β n A (transferGaugeSpatial V B))
    (C := (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n)
    (Filter.Eventually.of_forall (fun V =>
      transferWilsonPowerWeight_norm_le β hβ n A (transferGaugeSpatial V B)))
  simpa [measureReal_def] using h

theorem transferWilsonPowerWeight_right_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A B : TransferSpatialLinks g s) :
    Integrable (fun V : TransferTemporalLinks g s =>
      transferWilsonPowerWeight β n A (transferGaugeSpatial V B))
      (transferTemporalPrior C s) := by
  classical
  simp only [transferWilsonPowerWeight_eq_tensor_sum]
  apply integrable_finsetSum
  intro q _
  exact (transferWilsonTensorFeature_gauge_integrable C β hβ s n B q).const_mul _

theorem transferWilsonRightAveragedPower_left_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A B : TransferSpatialLinks g s) :
    Integrable (fun U : TransferTemporalLinks g s =>
      transferWilsonRightAveragedPower C β n (transferGaugeSpatial U A) B)
      (transferTemporalPrior C s) := by
  classical
  simp only [transferWilsonRightAveragedPower_eq_sum C β hβ s]
  apply integrable_finsetSum
  intro q _
  exact (transferWilsonTensorFeature_gauge_integrable C β hβ s n A q).mul_const _

/-! ## Integrate the entire series, not a truncated expansion -/

theorem wilsonOneStepKernel_hasSum_rightPowers {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (A B : TransferSpatialLinks g s) :
    HasSum (fun n : ℕ => transferWilsonTaylorCoeff g s (C.beta N p) n *
      transferWilsonRightAveragedPower C (C.beta N p) n A B)
      (wilsonOneStepKernel C N p s A B) := by
  let β := C.beta N p
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  have h := transferHasSum_integral_uniformMajorant (transferTemporalPrior C s)
    (fun n V => transferWilsonTaylorCoeff g s β n *
      transferWilsonPowerWeight β n A (transferGaugeSpatial V B))
    (fun V => wilsonOneStepRawWeight β A (transferGaugeSpatial V B) 1)
    (fun n => transferWilsonTaylorCoeff g s β n *
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n)
    (fun n => ((transferWilsonPowerWeight_right_integrable C β hβ s n A B).const_mul
      (transferWilsonTaylorCoeff g s β n)).aestronglyMeasurable)
    (by
      intro n V
      rw [norm_mul, Real.norm_of_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)]
      exact mul_le_mul_of_nonneg_left
        (transferWilsonPowerWeight_norm_le β hβ n A (transferGaugeSpatial V B))
        (transferWilsonTaylorCoeff_nonneg g s β hβ n))
    (transferWilsonTaylorMajorant_summable g s β)
    (fun V => wilsonOneStepRawWeight_identity_hasSum_powers β A (transferGaugeSpatial V B))
  rw [wilsonOneStepKernel_eq_gaugeAverage]
  simpa only [transferWilsonRightAveragedPower, integral_const_mul, β] using h

/-- The exact original Wilson kernel is the convergent sum of the Haar-
averaged finite Gram kernels with their nonnegative Taylor coefficients. -/
theorem wilsonOneStepKernel_hasSum_averagedPowers {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (A B : TransferSpatialLinks g s) :
    HasSum (fun n : ℕ => transferWilsonTaylorCoeff g s (C.beta N p) n *
      transferWilsonAveragedPower C (C.beta N p) n A B)
      (wilsonOneStepKernel C N p s A B) := by
  let β := C.beta N p
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  have hlim (U : TransferTemporalLinks g s) :
      HasSum (fun n : ℕ => transferWilsonTaylorCoeff g s β n *
        transferWilsonRightAveragedPower C β n (transferGaugeSpatial U A) B)
        (∫ V : TransferTemporalLinks g s,
          wilsonOneStepRawWeight β (transferGaugeSpatial U A) (transferGaugeSpatial V B) 1
            ∂transferTemporalPrior C s) := by
    change HasSum _ (∫ V : TransferTemporalLinks g s,
      wilsonOneStepRawWeight (C.beta N p) (transferGaugeSpatial U A)
        (transferGaugeSpatial V B) 1 ∂transferTemporalPrior C s)
    rw [← wilsonOneStepKernel_eq_gaugeAverage]
    exact wilsonOneStepKernel_hasSum_rightPowers C N p s hβ (transferGaugeSpatial U A) B
  have h := transferHasSum_integral_uniformMajorant (transferTemporalPrior C s)
    (fun n U => transferWilsonTaylorCoeff g s β n *
      transferWilsonRightAveragedPower C β n (transferGaugeSpatial U A) B)
    (fun U => ∫ V : TransferTemporalLinks g s,
      wilsonOneStepRawWeight β (transferGaugeSpatial U A) (transferGaugeSpatial V B) 1
        ∂transferTemporalPrior C s)
    (fun n => transferWilsonTaylorCoeff g s β n *
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n)
    (fun n => ((transferWilsonRightAveragedPower_left_integrable C β hβ s n A B).const_mul
      (transferWilsonTaylorCoeff g s β n)).aestronglyMeasurable)
    (by
      intro n U
      rw [norm_mul, Real.norm_of_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)]
      exact mul_le_mul_of_nonneg_left
        (transferWilsonRightAveragedPower_norm_le C β hβ s n (transferGaugeSpatial U A) B)
        (transferWilsonTaylorCoeff_nonneg g s β hβ n))
    (transferWilsonTaylorMajorant_summable g s β) hlim
  rw [wilsonOneStepKernel_eq_doubleGaugeAverage]
  simpa only [transferWilsonAveragedPower, transferWilsonRightAveragedPower,
    integral_const_mul, β] using h

theorem wilsonOneStepKernel_eq_tsum_averagedPowers {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s A B =
      ∑' n : ℕ, transferWilsonTaylorCoeff g s (C.beta N p) n *
        transferWilsonAveragedPower C (C.beta N p) n A B :=
  (wilsonOneStepKernel_hasSum_averagedPowers C N p s hβ A B).tsum_eq.symm

/-! ## Positive semidefiniteness on every finite sample of the actual K -/

theorem wilsonOneStepKernel_real_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) {ι : Type*} [Fintype ι]
    (A : ι → TransferSpatialLinks g s) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * wilsonOneStepKernel C N p s (A i) (A j) := by
  classical
  let β := C.beta N p
  have h (i j : ι) :
      HasSum (fun n : ℕ => (c i * c j) *
        (transferWilsonTaylorCoeff g s β n * transferWilsonAveragedPower C β n (A i) (A j)))
        (c i * c j * wilsonOneStepKernel C N p s (A i) (A j)) :=
    (wilsonOneStepKernel_hasSum_averagedPowers C N p s hβ (A i) (A j)).mul_left (c i * c j)
  have hsum :
      HasSum (fun n : ℕ => ∑ i, ∑ j, (c i * c j) *
        (transferWilsonTaylorCoeff g s β n * transferWilsonAveragedPower C β n (A i) (A j)))
        (∑ i, ∑ j, c i * c j * wilsonOneStepKernel C N p s (A i) (A j)) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => h i j))
  have hn (n : ℕ) : 0 ≤ ∑ i, ∑ j, (c i * c j) *
      (transferWilsonTaylorCoeff g s β n * transferWilsonAveragedPower C β n (A i) (A j)) := by
    have heq :
        (∑ i, ∑ j, (c i * c j) *
          (transferWilsonTaylorCoeff g s β n * transferWilsonAveragedPower C β n (A i) (A j))) =
        transferWilsonTaylorCoeff g s β n *
          (∑ i, ∑ j, c i * c j * transferWilsonAveragedPower C β n (A i) (A j)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact mul_nonneg (transferWilsonTaylorCoeff_nonneg g s β hβ n)
      (transferWilsonAveragedPower_real_nonneg C β hβ s n A c)
  rw [← hsum.tsum_eq]
  exact tsum_nonneg hn

/-- Complex finite Gram positivity. Together with the verified kernel
symmetry this is positive semidefiniteness of the Hermitian Gram matrix. -/
theorem wilsonOneStepKernel_complex_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : 0 ≤ C.beta N p) {ι : Type*} [Fintype ι]
    (A : ι → TransferSpatialLinks g s) (c : ι → ℂ) :
    0 ≤ ∑ i, ∑ j,
      (conj (c i) * c j * (wilsonOneStepKernel C N p s (A i) (A j) : ℂ)).re := by
  classical
  have hterm (i j : ι) :
      (conj (c i) * c j * (wilsonOneStepKernel C N p s (A i) (A j) : ℂ)).re =
        (c i).re * (c j).re * wilsonOneStepKernel C N p s (A i) (A j) +
        (c i).im * (c j).im * wilsonOneStepKernel C N p s (A i) (A j) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  exact add_nonneg
    (wilsonOneStepKernel_real_nonneg C N p s hβ A (fun i => (c i).re))
    (wilsonOneStepKernel_real_nonneg C N p s hβ A (fun i => (c i).im))

end YangMills

#print axioms YangMills.transferHasSum_integral_uniformMajorant
#print axioms YangMills.transferWilsonRightAveragedPower
#print axioms YangMills.transferWilsonRightAveragedPower_eq_sum
#print axioms YangMills.transferWilsonRightAveragedPower_norm_le
#print axioms YangMills.transferWilsonPowerWeight_right_integrable
#print axioms YangMills.transferWilsonRightAveragedPower_left_integrable
#print axioms YangMills.wilsonOneStepKernel_hasSum_rightPowers
#print axioms YangMills.wilsonOneStepKernel_hasSum_averagedPowers
#print axioms YangMills.wilsonOneStepKernel_eq_tsum_averagedPowers
#print axioms YangMills.wilsonOneStepKernel_real_nonneg
#print axioms YangMills.wilsonOneStepKernel_complex_nonneg
