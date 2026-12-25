import WilsonTransferGauge
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Field

/-!
# Stage 8.5D — Finite Gram positivity of the identity-temporal raw weight

COMPILATION CANDIDATE. Stage 8.5C was verified and independently recompiled
under Node24 actions at source commit 23e036db72888f9fa9e6120024711cf20885e26b.

Prove the real-entry Gram representation of the actual Wilson electric trace,
factor the actual raw one-step weight with temporal links equal to one, and
prove finite quadratic-form nonnegativity for nonnegative beta. This does
not remove temporal links from the original K; Stage 8.5C proved its exact
double Haar average. The passage through this Haar average and integration
against arbitrary L2 functions is a subsequent obligation.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Matrix.Norms.Frobenius

/-! ## General finite real Gram kernels -/

/-- Dot product of finite real feature vectors, for arbitrary input type. -/
def transferRealGram {α κ : Type*} [Fintype κ]
    (v : α → κ → ℝ) (a b : α) : ℝ :=
  ∑ k, v a k * v b k

theorem transferRealGram_symm {α κ : Type*} [Fintype κ]
    (v : α → κ → ℝ) (a b : α) :
    transferRealGram v a b = transferRealGram v b a := by
  unfold transferRealGram
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

/-- Every nonnegative integer power of a finite feature Gram kernel
    has a nonnegative real quadratic form on every finite sample.
    The proof uses reweighted coefficients at the induction step. -/
theorem transferRealGram_power_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (n : ℕ) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (transferRealGram v i j)^n := by
  classical
  induction n generalizing c with
  | zero =>
    calc
      0 ≤ (∑ i, c i)^2 := sq_nonneg _
      _ = ∑ i, ∑ j, c i * c j * (transferRealGram v i j)^0 := by
        simp only [pow_two, pow_zero, mul_one, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
  | succ n ih =>
    have hterm (i j : ι) :
        c i * c j * (transferRealGram v i j)^(n+1) =
          ∑ k, (c i * v i k) * (c j * v j k) * (transferRealGram v i j)^n := by
      calc
        _ = (c i * c j * (transferRealGram v i j)^n) * (∑ k, v i k * v j k) := by
          rw [pow_succ, ← mul_assoc] <;> rfl
        _ = _ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring
    calc
      0 ≤ ∑ k, ∑ i, ∑ j,
          (c i * v i k) * (c j * v j k) * (transferRealGram v i j)^n :=
        Finset.sum_nonneg (fun k _ => ih (fun i => c i * v i k))
      _ = ∑ i, ∑ k, ∑ j,
          (c i * v i k) * (c j * v j k) * (transferRealGram v i j)^n :=
        Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k,
          (c i * v i k) * (c j * v j k) * (transferRealGram v i j)^n := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by simp only [hterm]

private theorem transferRealExp_hasSum (x : ℝ) :
    HasSum (fun n : ℕ => x^n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- The exponential of a real Gram kernel is positive semidefinite on
    finite samples when its multiplier is nonnegative. We use the actual
    convergent Taylor series, not a finite-series approximation. -/
theorem transferRealGram_exp_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (gamma : ℝ) (hgamma : 0 ≤ gamma) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * Real.exp (gamma * transferRealGram v i j) := by
  classical
  have h (i j : ι) :
      HasSum (fun n : ℕ =>
        (c i * c j) * ((gamma * transferRealGram v i j)^n / (n.factorial : ℝ)))
        (c i * c j * Real.exp (gamma * transferRealGram v i j)) :=
    (transferRealExp_hasSum (gamma * transferRealGram v i j)).mul_left (c i * c j)
  have hsum :
      HasSum (fun n : ℕ => ∑ i, ∑ j,
        (c i * c j) * ((gamma * transferRealGram v i j)^n / (n.factorial : ℝ)))
        (∑ i, ∑ j, c i * c j * Real.exp (gamma * transferRealGram v i j)) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => h i j))
  have hn (n : ℕ) :
      0 ≤ ∑ i, ∑ j,
        (c i * c j) * ((gamma * transferRealGram v i j)^n / (n.factorial : ℝ)) := by
    have heq :
        (∑ i, ∑ j, (c i * c j) *
          ((gamma * transferRealGram v i j)^n / (n.factorial : ℝ))) =
        (gamma^n / (n.factorial : ℝ)) *
          (∑ i, ∑ j, c i * c j * (transferRealGram v i j)^n) := by
      simp only [Finset.mul_sum, mul_pow, div_eq_mul_inv]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [heq]
    exact mul_nonneg (div_nonneg (pow_nonneg hgamma n) (by positivity))
      (transferRealGram_power_nonneg v n c)
  rw [← hsum.tsum_eq]
  exact tsum_nonneg hn

/-! ## The exact Wilson trace as real matrix-entry features -/

theorem transferUnitaryTrace_re_gram {g : GaugeGroup} (u v : g.image) :
    (u * v⁻¹).val.val.trace.re =
      ∑ i : Fin (g.n + 1), ∑ j : Fin (g.n + 1),
        ((u.val.val i j).re * (v.val.val i j).re +
         (u.val.val i j).im * (v.val.val i j).im) := by
  classical
  change (Matrix.trace (u.val.val * Matrix.conjTranspose v.val.val)).re = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- One real coordinate for each spatial link, matrix entry, and real or
    imaginary component. No feature approximation or representation change. -/
abbrev TransferWilsonFeatureIndex (g : GaugeGroup) (s : RectangularSides) :=
  (TransferSpatialSite s × SpaceAxis) ×
    (Fin (g.n + 1) × (Fin (g.n + 1) × Fin 2))

def transferWilsonFeature {g : GaugeGroup} {s : RectangularSides}
    (A : TransferSpatialLinks g s) (q : TransferWilsonFeatureIndex g s) : ℝ :=
  let z := (A q.1).val.val q.2.1 q.2.2.1
  if q.2.2.2 = 0 then z.re else z.im

theorem transferWilsonFeatureGram_eq_sum_trace {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) :
    transferRealGram (transferWilsonFeature (g := g) (s := s)) A B =
      ∑ q : TransferSpatialSite s × SpaceAxis, (A q * (B q)⁻¹).val.val.trace.re := by
  classical
  unfold transferRealGram
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [transferUnitaryTrace_re_gram]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, transferWilsonFeature] <;> norm_num

/-- Identity-temporal electric energy in the exact normalization of the
    original Wilson cost: number of links minus real Gram divided by d. -/
theorem transferElectricEnergy_identity_gram {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) :
    transferElectricEnergy A B 1 =
      (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ) -
        transferRealGram (transferWilsonFeature (g := g) (s := s)) A B /
          ((g.n + 1 : ℕ) : ℝ) := by
  classical
  unfold transferElectricEnergy
  simp only [transferTemporalPlaquette, Pi.one_apply, inv_one, mul_one, one_mul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← transferWilsonFeatureGram_eq_sum_trace A B] <;> simp

/-- Half of the original spatial magnetic Boltzmann weight. -/
def transferWilsonMagneticFactor {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A : TransferSpatialLinks g s) : ℝ :=
  Real.exp (-(β / 2) * transferMagneticEnergy A)

/-- Exact factorization of the RAW Wilson weight at identity temporal links.
    This theorem does not impose a sign on beta. -/
theorem wilsonOneStepRawWeight_identity_factor {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A B : TransferSpatialLinks g s) :
    wilsonOneStepRawWeight β A B 1 =
      Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)) *
        (transferWilsonMagneticFactor β A * transferWilsonMagneticFactor β B *
          Real.exp ((β / ((g.n + 1 : ℕ) : ℝ)) *
            transferRealGram (transferWilsonFeature (g := g) (s := s)) A B)) := by
  unfold wilsonOneStepRawWeight transferWilsonMagneticFactor
  rw [transferElectricEnergy_identity_gram]
  simp only [← Real.exp_add]
  congr 1
  ring

theorem wilsonOneStepRawWeight_identity_symm {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A B : TransferSpatialLinks g s) :
    wilsonOneStepRawWeight β A B 1 = wilsonOneStepRawWeight β B A 1 := by
  rw [wilsonOneStepRawWeight_identity_factor β A B,
    wilsonOneStepRawWeight_identity_factor β B A,
    transferRealGram_symm (transferWilsonFeature (g := g) (s := s)) B A]
  ring

/-! ## Finite quadratic forms of the actual unaveraged weight -/

/-- Positive semidefiniteness on every finite sample of spatial links.
    The multiplier beta/d is nonnegative precisely under the explicit
    nonnegative-coupling hypothesis used in this theorem. -/
theorem wilsonOneStepRawWeight_identity_real_nonneg {g : GaugeGroup}
    {s : RectangularSides} {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 ≤ β)
    (A : ι → TransferSpatialLinks g s) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * wilsonOneStepRawWeight β (A i) (A j) 1 := by
  classical
  let v : ι → TransferWilsonFeatureIndex g s → ℝ :=
    fun i => transferWilsonFeature (g := g) (s := s) (A i)
  let gamma : ℝ := β / ((g.n + 1 : ℕ) : ℝ)
  have hgamma : 0 ≤ gamma := div_nonneg hβ (by positivity)
  have hpos := transferRealGram_exp_nonneg v gamma hgamma
    (fun i => c i * transferWilsonMagneticFactor β (A i))
  calc
    0 ≤ Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)) *
      (∑ i, ∑ j,
        (c i * transferWilsonMagneticFactor β (A i)) *
        (c j * transferWilsonMagneticFactor β (A j)) *
        Real.exp (gamma * transferRealGram v i j)) :=
      mul_nonneg (Real.exp_nonneg _) hpos
    _ = _ := by
      simp only [Finset.mul_sum, wilsonOneStepRawWeight_identity_factor]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [v, gamma, transferRealGram]
      ring

/-- Complex coefficients: real part of every finite Hermitian quadratic
    form is nonnegative. In conjunction with symmetry this is the
    finite Gram positivity of the identity-temporal raw weight. -/
theorem wilsonOneStepRawWeight_identity_complex_nonneg {g : GaugeGroup}
    {s : RectangularSides} {ι : Type*} [Fintype ι] (β : ℝ) (hβ : 0 ≤ β)
    (A : ι → TransferSpatialLinks g s) (c : ι → ℂ) :
    0 ≤ ∑ i, ∑ j,
      (conj (c i) * c j * (wilsonOneStepRawWeight β (A i) (A j) 1 : ℂ)).re := by
  classical
  have hterm (i j : ι) :
      (conj (c i) * c j * (wilsonOneStepRawWeight β (A i) (A j) 1 : ℂ)).re =
        (c i).re * (c j).re * wilsonOneStepRawWeight β (A i) (A j) 1 +
        (c i).im * (c j).im * wilsonOneStepRawWeight β (A i) (A j) 1 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  exact add_nonneg
    (wilsonOneStepRawWeight_identity_real_nonneg β hβ A (fun i => (c i).re))
    (wilsonOneStepRawWeight_identity_real_nonneg β hβ A (fun i => (c i).im))

end YangMills

#print axioms YangMills.transferRealGram
#print axioms YangMills.transferRealGram_symm
#print axioms YangMills.transferRealGram_power_nonneg
#print axioms YangMills.transferRealGram_exp_nonneg
#print axioms YangMills.transferUnitaryTrace_re_gram
#print axioms YangMills.transferWilsonFeature
#print axioms YangMills.transferWilsonFeatureGram_eq_sum_trace
#print axioms YangMills.transferElectricEnergy_identity_gram
#print axioms YangMills.transferWilsonMagneticFactor
#print axioms YangMills.wilsonOneStepRawWeight_identity_factor
#print axioms YangMills.wilsonOneStepRawWeight_identity_symm
#print axioms YangMills.wilsonOneStepRawWeight_identity_real_nonneg
#print axioms YangMills.wilsonOneStepRawWeight_identity_complex_nonneg
