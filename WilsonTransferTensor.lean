import WilsonTransferGram
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Stage 8.5E — Exact tensor features and Haar-averaged Taylor powers

COMPILATION CANDIDATE. Stage 8.5D was fully verified at
c06fd54b893abe3914cc61e11c396923cc555963.

The verified raw weight has a convergent exponential series. For each
Taylor power, give an exact finite tensor-feature expansion and prove
that its double Haar average is the Gram kernel of the averaged features.
Bound and establish continuity of the feature functions, so the next
analytic step can justify exchanging the Taylor limit with the original
Haar and L2 integrations. No approximation of the Wilson action, new
axioms, or change of coupling is introduced.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory TopologicalSpace Filter
open scoped BigOperators Matrix.Norms.Frobenius Topology

/-! ## Actual gauge and feature coordinates -/

theorem transferGaugeSpatial_apply {g : GaugeGroup} {s : RectangularSides}
    (U : TransferTemporalLinks g s) (A : TransferSpatialLinks g s)
    (q : TransferSpatialSite s × SpaceAxis) :
    transferGaugeSpatial U A q = (U q.1 * A q) * (U (q.1 + Pi.single q.2 1))⁻¹ := rfl

theorem transferGaugeSpatial_continuous {g : GaugeGroup} {s : RectangularSides} :
    Continuous (fun q : TransferTemporalLinks g s × TransferSpatialLinks g s =>
      transferGaugeSpatial q.1 q.2) := by
  apply continuous_pi
  intro q
  simp only [transferGaugeSpatial_apply]
  fun_prop

theorem transferWilsonFeature_continuous {g : GaugeGroup} {s : RectangularSides}
    (q : TransferWilsonFeatureIndex g s) :
    Continuous (fun A : TransferSpatialLinks g s => transferWilsonFeature A q) := by
  have hv : Continuous (fun u : g.image => u.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hz : Continuous (fun A : TransferSpatialLinks g s =>
      (A q.1).val.val q.2.1 q.2.2.1) :=
    (continuous_apply q.2.2.1).comp
      ((continuous_apply q.2.1).comp (hv.comp (continuous_apply q.1)))
  by_cases h : q.2.2.2 = 0
  · simpa only [transferWilsonFeature, h, if_true, Function.comp_def] using
      Complex.continuous_re.comp hz
  · simpa only [transferWilsonFeature, h, if_false, Function.comp_def] using
      Complex.continuous_im.comp hz

theorem transferWilsonFeature_norm_le_one {g : GaugeGroup} {s : RectangularSides}
    (A : TransferSpatialLinks g s) (q : TransferWilsonFeatureIndex g s) :
    ‖transferWilsonFeature A q‖ ≤ 1 := by
  have hb : ‖(A q.1).val.val q.2.1 q.2.2.1‖ ≤ 1 :=
    entry_norm_bound_of_unitary (A q.1).val.property q.2.1 q.2.2.1
  by_cases h : q.2.2.2 = 0
  · simpa only [transferWilsonFeature, h, if_true, Real.norm_eq_abs] using
      (Complex.abs_re_le_norm _).trans hb
  · simpa only [transferWilsonFeature, h, if_false, Real.norm_eq_abs] using
      (Complex.abs_im_le_norm _).trans hb

theorem transferWilsonMagneticFactor_continuous {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) :
    Continuous (fun A : TransferSpatialLinks g s => transferWilsonMagneticFactor β A) := by
  unfold transferWilsonMagneticFactor
  exact Real.continuous_exp.comp (continuous_const.mul transferMagneticEnergy_continuous)

theorem transferWilsonMagneticFactor_norm_le_one {g : GaugeGroup}
    {s : RectangularSides} (β : ℝ) (hβ : 0 ≤ β) (A : TransferSpatialLinks g s) :
    ‖transferWilsonMagneticFactor β A‖ ≤ 1 := by
  unfold transferWilsonMagneticFactor
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (transferMagneticEnergy_bounds A).1)
    _ = 1 := Real.exp_zero

/-! ## Exact finite tensor expansion, including n = 0 -/

abbrev TransferWilsonTensorIndex (g : GaugeGroup) (s : RectangularSides) (n : ℕ) :=
  Fin n → TransferWilsonFeatureIndex g s

def transferWilsonTensorFeature {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (n : ℕ) (A : TransferSpatialLinks g s)
    (q : TransferWilsonTensorIndex g s n) : ℝ :=
  transferWilsonMagneticFactor β A * ∏ k : Fin n, transferWilsonFeature A (q k)

def transferWilsonPowerWeight {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (n : ℕ) (A B : TransferSpatialLinks g s) : ℝ :=
  transferWilsonMagneticFactor β A * transferWilsonMagneticFactor β B *
    (transferRealGram (transferWilsonFeature (g := g) (s := s)) A B)^n

theorem transferWilsonPowerWeight_eq_tensor_sum {g : GaugeGroup}
    {s : RectangularSides} (β : ℝ) (n : ℕ) (A B : TransferSpatialLinks g s) :
    transferWilsonPowerWeight β n A B =
      ∑ q : TransferWilsonTensorIndex g s n,
        transferWilsonTensorFeature β n A q * transferWilsonTensorFeature β n B q := by
  classical
  unfold transferWilsonPowerWeight transferRealGram
  rw [Fintype.sum_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  simp only [transferWilsonTensorFeature, Finset.prod_mul_distrib]
  ring

theorem transferWilsonTensorFeature_continuous {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (n : ℕ) (q : TransferWilsonTensorIndex g s n) :
    Continuous (fun A : TransferSpatialLinks g s => transferWilsonTensorFeature β n A q) := by
  classical
  unfold transferWilsonTensorFeature
  exact (transferWilsonMagneticFactor_continuous β).mul
    (continuous_finsetProd _ (fun k _ => transferWilsonFeature_continuous (q k)))

theorem transferWilsonTensorFeature_norm_le_one {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (A : TransferSpatialLinks g s)
    (q : TransferWilsonTensorIndex g s n) :
    ‖transferWilsonTensorFeature β n A q‖ ≤ 1 := by
  classical
  simp only [transferWilsonTensorFeature, norm_mul, norm_prod]
  have hp : (∏ k : Fin n, ‖transferWilsonFeature A (q k)‖) ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun k _ => transferWilsonFeature_norm_le_one A (q k))
  calc
    _ ≤ (1 : ℝ) * 1 := mul_le_mul (transferWilsonMagneticFactor_norm_le_one β hβ A)
      hp (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) zero_le_one
    _ = 1 := one_mul _

theorem transferWilsonFeatureGram_norm_le_card {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) :
    ‖transferRealGram (transferWilsonFeature (g := g) (s := s)) A B‖ ≤
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ) := by
  classical
  unfold transferRealGram
  calc
    _ ≤ ∑ q : TransferWilsonFeatureIndex g s,
      ‖transferWilsonFeature A q * transferWilsonFeature B q‖ := norm_sum_le _ _
    _ ≤ ∑ _q : TransferWilsonFeatureIndex g s, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro q _
      rw [norm_mul]
      simpa only [one_mul] using
        mul_le_mul (transferWilsonFeature_norm_le_one A q)
          (transferWilsonFeature_norm_le_one B q) (norm_nonneg _) zero_le_one
    _ = _ := by simp

theorem transferWilsonPowerWeight_norm_le {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (A B : TransferSpatialLinks g s) :
    ‖transferWilsonPowerWeight β n A B‖ ≤
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n := by
  simp only [transferWilsonPowerWeight, norm_mul, norm_pow]
  have hm : ‖transferWilsonMagneticFactor β A‖ * ‖transferWilsonMagneticFactor β B‖ ≤ 1 := by
    simpa only [one_mul] using mul_le_mul
      (transferWilsonMagneticFactor_norm_le_one β hβ A)
      (transferWilsonMagneticFactor_norm_le_one β hβ B) (norm_nonneg _) zero_le_one
  calc
    _ ≤ 1 * (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n :=
      mul_le_mul hm
        (pow_le_pow_left₀ (norm_nonneg _) (transferWilsonFeatureGram_norm_le_card A B) n)
        (pow_nonneg (norm_nonneg _) n) zero_le_one
    _ = _ := one_mul _

/-! ## Taylor coefficients of the exact raw kernel -/

def transferWilsonTaylorCoeff (g : GaugeGroup) (s : RectangularSides)
    (β : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)) *
    ((β / ((g.n + 1 : ℕ) : ℝ))^n / (n.factorial : ℝ))

theorem transferWilsonTaylorCoeff_nonneg (g : GaugeGroup) (s : RectangularSides)
    (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ transferWilsonTaylorCoeff g s β n := by
  unfold transferWilsonTaylorCoeff
  exact mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (pow_nonneg (div_nonneg hβ (by positivity)) n) (by positivity))

theorem wilsonOneStepRawWeight_identity_hasSum_powers {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A B : TransferSpatialLinks g s) :
    HasSum (fun n : ℕ => transferWilsonTaylorCoeff g s β n *
        transferWilsonPowerWeight β n A B)
      (wilsonOneStepRawWeight β A B 1) := by
  let t := (β / ((g.n + 1 : ℕ) : ℝ)) *
    transferRealGram (transferWilsonFeature (g := g) (s := s)) A B
  have h : HasSum (fun n : ℕ => t^n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hh := h.mul_left
    (Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)) *
      (transferWilsonMagneticFactor β A * transferWilsonMagneticFactor β B))
  have heq :
      (fun n : ℕ => transferWilsonTaylorCoeff g s β n * transferWilsonPowerWeight β n A B) =
      (fun n : ℕ => (Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)) *
        (transferWilsonMagneticFactor β A * transferWilsonMagneticFactor β B)) *
        (t^n / (n.factorial : ℝ))) := by
    funext n
    dsimp only [t, transferWilsonTaylorCoeff, transferWilsonPowerWeight]
    rw [mul_pow]
    ring
  rw [heq, wilsonOneStepRawWeight_identity_factor]
  simpa only [t, mul_assoc] using hh

/-! ## Haar averaging of each tensor feature -/

private theorem transferTensorGauge_secondCountable (g : GaugeGroup) :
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

private theorem transferTensorPi_opensMeasurable {ι : Type*} [Fintype ι]
    (g : GaugeGroup) : OpensMeasurableSpace (ι → g.image) := by
  letI : Countable ι := inferInstance
  letI : SecondCountableTopology g.image := transferTensorGauge_secondCountable g
  exact Pi.opensMeasurableSpace

theorem transferWilsonTensorFeature_gauge_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A : TransferSpatialLinks g s) (q : TransferWilsonTensorIndex g s n) :
    Integrable (fun U : TransferTemporalLinks g s =>
        transferWilsonTensorFeature β n (transferGaugeSpatial U A) q)
      (transferTemporalPrior C s) := by
  letI : OpensMeasurableSpace (TransferTemporalLinks g s) :=
    transferTensorPi_opensMeasurable g
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  have hg : Continuous (fun U : TransferTemporalLinks g s =>
      transferGaugeSpatial U A) := by
    apply continuous_pi
    intro p
    simp only [transferGaugeSpatial_apply]
    fun_prop
  have hc : Continuous (fun U : TransferTemporalLinks g s =>
      transferWilsonTensorFeature β n (transferGaugeSpatial U A) q) :=
    (transferWilsonTensorFeature_continuous (g := g) (s := s) β n q).comp hg
  refine (integrable_const (μ := transferTemporalPrior C s) (1 : ℝ)).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards with U
  exact transferWilsonTensorFeature_norm_le_one β hβ n (transferGaugeSpatial U A) q

def transferWilsonAveragedTensor {g : GaugeGroup} (C : WilsonFamily g)
    (β : ℝ) {s : RectangularSides} (n : ℕ) (A : TransferSpatialLinks g s)
    (q : TransferWilsonTensorIndex g s n) : ℝ :=
  ∫ U : TransferTemporalLinks g s,
    transferWilsonTensorFeature β n (transferGaugeSpatial U A) q ∂transferTemporalPrior C s

theorem transferWilsonAveragedTensor_continuous {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (q : TransferWilsonTensorIndex g s n) :
    Continuous (fun A : TransferSpatialLinks g s => transferWilsonAveragedTensor C β n A q) := by
  letI : SecondCountableTopology g.image := transferTensorGauge_secondCountable g
  letI : SecondCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : FirstCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  unfold transferWilsonAveragedTensor
  rw [continuous_iff_continuousAt]
  intro A
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall (fun B =>
      (transferWilsonTensorFeature_gauge_integrable C β hβ s n B q).aestronglyMeasurable)
  · exact ⟨1, Filter.Eventually.of_forall (fun B => Filter.Eventually.of_forall
      (fun U => transferWilsonTensorFeature_norm_le_one β hβ n (transferGaugeSpatial U B) q))⟩
  · exact Filter.Eventually.of_forall (fun U =>
      ((transferWilsonTensorFeature_continuous β n q).comp
        ((transferGaugeSpatial_continuous (g := g) (s := s)).comp (continuous_const.prodMk continuous_id))).continuousAt)

theorem transferWilsonAveragedTensor_norm_le_one {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A : TransferSpatialLinks g s) (q : TransferWilsonTensorIndex g s n) :
    ‖transferWilsonAveragedTensor C β n A q‖ ≤ 1 := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  unfold transferWilsonAveragedTensor
  have h := norm_integral_le_of_norm_le_const (μ := transferTemporalPrior C s)
    (f := fun U => transferWilsonTensorFeature β n (transferGaugeSpatial U A) q)
    (C := 1) (Filter.Eventually.of_forall
      (fun U => transferWilsonTensorFeature_norm_le_one β hβ n (transferGaugeSpatial U A) q))
  simpa [measureReal_def] using h

/-- Exact double Haar average of one Taylor power (without its scalar coefficient). -/
def transferWilsonAveragedPower {g : GaugeGroup} (C : WilsonFamily g)
    (β : ℝ) {s : RectangularSides} (n : ℕ) (A B : TransferSpatialLinks g s) : ℝ :=
  ∫ U : TransferTemporalLinks g s,
    (∫ V : TransferTemporalLinks g s,
      transferWilsonPowerWeight β n (transferGaugeSpatial U A) (transferGaugeSpatial V B)
        ∂transferTemporalPrior C s) ∂transferTemporalPrior C s

theorem transferWilsonAveragedPower_eq_gram {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A B : TransferSpatialLinks g s) :
    transferWilsonAveragedPower C β n A B =
      transferRealGram (fun (D : TransferSpatialLinks g s) (q : TransferWilsonTensorIndex g s n) =>
        transferWilsonAveragedTensor C β n D q) A B := by
  classical
  have hinner (U : TransferTemporalLinks g s) :
      (∫ V : TransferTemporalLinks g s,
        transferWilsonPowerWeight β n (transferGaugeSpatial U A) (transferGaugeSpatial V B)
          ∂transferTemporalPrior C s) =
        ∑ q : TransferWilsonTensorIndex g s n,
          transferWilsonTensorFeature β n (transferGaugeSpatial U A) q *
            transferWilsonAveragedTensor C β n B q := by
    simp only [transferWilsonPowerWeight_eq_tensor_sum]
    rw [integral_finsetSum]
    · simp only [integral_const_mul, transferWilsonAveragedTensor]
    · intro q _
      exact (transferWilsonTensorFeature_gauge_integrable C β hβ s n B q).const_mul _
  unfold transferWilsonAveragedPower transferRealGram
  simp only [hinner]
  rw [integral_finsetSum]
  · simp only [integral_mul_const, transferWilsonAveragedTensor]
  · intro q _
    exact (transferWilsonTensorFeature_gauge_integrable C β hβ s n A q).mul_const _

theorem transferWilsonAveragedPower_real_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ)
    {ι : Type*} [Fintype ι] (A : ι → TransferSpatialLinks g s) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * transferWilsonAveragedPower C β n (A i) (A j) := by
  classical
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n]
  simpa only [pow_one, transferRealGram] using
    transferRealGram_power_nonneg
      (fun (i : ι) (q : TransferWilsonTensorIndex g s n) => transferWilsonAveragedTensor C β n (A i) q) 1 c

/-- Summable scalar majorant for the absolute Taylor terms, uniform in the
    two spatial configurations and in their gauge parameters. -/
theorem transferWilsonTaylorMajorant_summable (g : GaugeGroup) (s : RectangularSides)
    (β : ℝ) :
    Summable (fun n : ℕ => transferWilsonTaylorCoeff g s β n *
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n) := by
  let t := (β / ((g.n + 1 : ℕ) : ℝ)) *
    (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)
  have h := (NormedSpace.expSeries_div_hasSum_exp t).mul_left
    (Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)))
  have heq : (fun n : ℕ => transferWilsonTaylorCoeff g s β n *
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n) =
      (fun n : ℕ => Real.exp (-β * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)) *
        (t^n / (n.factorial : ℝ))) := by
    funext n
    dsimp only [transferWilsonTaylorCoeff, t]
    rw [mul_pow]
    ring
  rw [heq]
  exact h.summable

theorem transferWilsonAveragedPower_norm_le {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides)
    (n : ℕ) (A B : TransferSpatialLinks g s) :
    ‖transferWilsonAveragedPower C β n A B‖ ≤
      (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  let M : ℝ := (Fintype.card (TransferWilsonFeatureIndex g s) : ℝ)^n
  have hinner (U : TransferTemporalLinks g s) :
      ‖∫ V : TransferTemporalLinks g s,
        transferWilsonPowerWeight β n (transferGaugeSpatial U A) (transferGaugeSpatial V B)
          ∂transferTemporalPrior C s‖ ≤ M := by
    have h := norm_integral_le_of_norm_le_const (μ := transferTemporalPrior C s)
      (f := fun V => transferWilsonPowerWeight β n (transferGaugeSpatial U A) (transferGaugeSpatial V B))
      (C := M) (Filter.Eventually.of_forall (fun V =>
        transferWilsonPowerWeight_norm_le β hβ n (transferGaugeSpatial U A) (transferGaugeSpatial V B)))
    simpa [measureReal_def] using h
  unfold transferWilsonAveragedPower
  have h := norm_integral_le_of_norm_le_const (μ := transferTemporalPrior C s)
    (f := fun U => ∫ V : TransferTemporalLinks g s,
      transferWilsonPowerWeight β n (transferGaugeSpatial U A) (transferGaugeSpatial V B)
        ∂transferTemporalPrior C s)
    (C := M) (Filter.Eventually.of_forall hinner)
  simpa [measureReal_def, M] using h

theorem transferWilsonAveragedPower_continuous {g : GaugeGroup}
    (C : WilsonFamily g) (β : ℝ) (hβ : 0 ≤ β) (s : RectangularSides) (n : ℕ) :
    Continuous (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      transferWilsonAveragedPower C β n q.1 q.2) := by
  classical
  simp only [transferWilsonAveragedPower_eq_gram C β hβ s n, transferRealGram]
  refine continuous_finsetSum _ (fun t _ => ?_)
  exact ((transferWilsonAveragedTensor_continuous C β hβ s n t).comp continuous_fst).mul
    ((transferWilsonAveragedTensor_continuous C β hβ s n t).comp continuous_snd)

end YangMills

#print axioms YangMills.transferGaugeSpatial_apply
#print axioms YangMills.transferGaugeSpatial_continuous
#print axioms YangMills.transferWilsonFeature_continuous
#print axioms YangMills.transferWilsonFeature_norm_le_one
#print axioms YangMills.transferWilsonMagneticFactor_continuous
#print axioms YangMills.transferWilsonMagneticFactor_norm_le_one
#print axioms YangMills.transferWilsonTensorFeature
#print axioms YangMills.transferWilsonPowerWeight
#print axioms YangMills.transferWilsonPowerWeight_eq_tensor_sum
#print axioms YangMills.transferWilsonTensorFeature_continuous
#print axioms YangMills.transferWilsonTensorFeature_norm_le_one
#print axioms YangMills.transferWilsonFeatureGram_norm_le_card
#print axioms YangMills.transferWilsonPowerWeight_norm_le
#print axioms YangMills.transferWilsonTaylorCoeff
#print axioms YangMills.transferWilsonTaylorCoeff_nonneg
#print axioms YangMills.wilsonOneStepRawWeight_identity_hasSum_powers
#print axioms YangMills.transferWilsonTensorFeature_gauge_integrable
#print axioms YangMills.transferWilsonAveragedTensor
#print axioms YangMills.transferWilsonAveragedTensor_continuous
#print axioms YangMills.transferWilsonAveragedTensor_norm_le_one
#print axioms YangMills.transferWilsonAveragedPower
#print axioms YangMills.transferWilsonAveragedPower_eq_gram
#print axioms YangMills.transferWilsonAveragedPower_real_nonneg
#print axioms YangMills.transferWilsonTaylorMajorant_summable
#print axioms YangMills.transferWilsonAveragedPower_norm_le
#print axioms YangMills.transferWilsonAveragedPower_continuous
