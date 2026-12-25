import WilsonTransferHaar

/-!
# Stage 8.4B: the periodic cyclic Wilson kernel integral

COMPILATION CANDIDATE, Fix 1. The exact Stage 8.3 Boltzmann product and Stage 8.4A
Haar measure preservation are already verified. This stage proves actual
integrability, changes variables, applies Fubini, and integrates temporal
links independently at fixed spatial layers.

The target is an ordinary finite-dimensional cyclic kernel integral.
It is NOT an operator trace formula, and implies no operator positivity,
spectral gap, or continuum mass gap. No restriction on beta is needed here.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace YangMills
open MeasureTheory TopologicalSpace
open scoped BigOperators Matrix.Norms.Frobenius

/-! ## Finite normalized priors -/

private theorem transferIntegralFinite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : IsProbabilityMeasure μ) : IsFiniteMeasure μ := by
  letI : IsProbabilityMeasure μ := h
  infer_instance

private theorem transferIntegralSigmaFinite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : IsProbabilityMeasure μ) : SigmaFinite μ := by
  letI : IsFiniteMeasure μ := transferIntegralFinite μ h
  exact IsFiniteMeasure.toSigmaFinite μ

private theorem transferIntegralSFinite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (h : IsProbabilityMeasure μ) : SFinite μ := by
  letI : SigmaFinite μ := transferIntegralSigmaFinite μ h
  infer_instance

theorem transferRectangularPrior_probability {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    IsProbabilityMeasure (transferRectangularPrior C s) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  unfold transferRectangularPrior
  infer_instance

theorem transferTemporalPrior_probability {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    IsProbabilityMeasure (transferTemporalPrior C s) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  unfold transferTemporalPrior
  infer_instance

theorem transferAllTemporalPrior_probability {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    IsProbabilityMeasure (transferAllTemporalPrior C s) := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  unfold transferAllTemporalPrior
  infer_instance

private theorem transferSpatialPrior_probability_aux {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    IsProbabilityMeasure (transferSpatialPrior C s) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  unfold transferSpatialPrior
  infer_instance

private theorem transferAllSpatialPrior_probability_aux {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    IsProbabilityMeasure (transferAllSpatialPrior C s) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) :=
    transferSpatialPrior_probability_aux C s
  unfold transferAllSpatialPrior
  infer_instance

/-! ## Product Borel measurability

Mathlib's matrix type is a wrapper over a function space. Supply its
second-countability proof via that function space, and then pass the
subtype and finite-product instances explicitly. The measurable spaces
are the existing product spaces; none are replaced or redefined. -/
private theorem transferGauge_secondCountable (g : GaugeGroup) :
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

private theorem transferFinitePi_opensMeasurable {ι : Type*} [Fintype ι]
    (g : GaugeGroup) : OpensMeasurableSpace (ι → g.image) := by
  letI : Countable ι := inferInstance
  letI : SecondCountableTopology g.image := transferGauge_secondCountable g
  exact Pi.opensMeasurableSpace

/-! ## Explicit finiteness of Wilson integrands -/

/-- The existing normalized Wilson plaquette cost, as a function of a
    unitary gauge-group element. No new choice of action normalization. -/
private def transferCostValue {g : GaugeGroup} (u : g.image) : ℝ :=
  1 - u.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ)

theorem transferTrace_abs_re_le {g : GaugeGroup} (u : g.image) :
    |u.val.val.trace.re| ≤ ((g.n + 1 : ℕ) : ℝ) := by
  classical
  calc
    |u.val.val.trace.re| ≤ ‖u.val.val.trace‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i : Fin (g.n + 1), ‖u.val.val i i‖ := by
      unfold Matrix.trace
      exact norm_sum_le Finset.univ _
    _ ≤ ∑ _i : Fin (g.n + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      exact entry_norm_bound_of_unitary u.val.property i i
    _ = ((g.n + 1 : ℕ) : ℝ) := by simp

private theorem transferCostValue_bounds {g : GaugeGroup} (u : g.image) :
    0 ≤ transferCostValue u ∧ transferCostValue u ≤ 2 := by
  have hn : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  have h : |u.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).2
    simpa only [one_mul] using transferTrace_abs_re_le u
  rw [abs_le] at h
  unfold transferCostValue
  constructor <;> linarith [h.1, h.2]

private theorem transferCostValue_continuous (g : GaugeGroup) :
    Continuous (fun u : g.image => transferCostValue u) := by
  unfold transferCostValue
  have hv : Continuous (fun u : g.image => u.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact continuous_const.sub ((Complex.continuous_re.comp hv.matrix_trace).div_const _)

private theorem transferCostSum_bounds {g : GaugeGroup} {ι : Type*}
    [Fintype ι] (P : ι → g.image) :
    0 ≤ (∑ i, transferCostValue (P i)) ∧
      (∑ i, transferCostValue (P i)) ≤ 2 * (Fintype.card ι : ℝ) := by
  classical
  constructor
  · exact Finset.sum_nonneg (fun i _ => (transferCostValue_bounds (P i)).1)
  · calc
      (∑ i, transferCostValue (P i)) ≤ ∑ _i : ι, (2 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (transferCostValue_bounds (P i)).2)
      _ = 2 * (Fintype.card ι : ℝ) := by simp [nsmul_eq_mul, mul_comm]

theorem rectangularWilsonEnergy_bounds {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) :
    0 ≤ rectangularWilsonEnergy U ∧
      rectangularWilsonEnergy U ≤
        2 * (Fintype.card (RectangularSite s × Directions) : ℝ) := by
  exact transferCostSum_bounds (fun q : RectangularSite s × Directions =>
    rectangularPlaquette U q.1 q.2.val.1 q.2.val.2)

theorem transferElectricEnergy_bounds {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    0 ≤ transferElectricEnergy A B H ∧
      transferElectricEnergy A B H ≤
        2 * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ) := by
  exact transferCostSum_bounds (fun q : TransferSpatialSite s × SpaceAxis =>
    transferTemporalPlaquette A B H q.1 q.2)

theorem rectangularWilsonEnergy_continuous {g : GaugeGroup} {s : RectangularSides} :
    Continuous (fun U : RectangularConfiguration g s => rectangularWilsonEnergy U) := by
  classical
  unfold rectangularWilsonEnergy
  refine continuous_finsetSum _ (fun q _ => ?_)
  have hp : Continuous (fun U : RectangularConfiguration g s =>
      rectangularPlaquette U q.1 q.2.val.1 q.2.val.2) := by
    unfold rectangularPlaquette
    fun_prop
  exact (transferCostValue_continuous g).comp hp

theorem transferElectricEnergy_continuous_H {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) :
    Continuous (fun H : TransferTemporalLinks g s => transferElectricEnergy A B H) := by
  classical
  unfold transferElectricEnergy
  refine continuous_finsetSum _ (fun q _ => ?_)
  have hp : Continuous (fun H : TransferTemporalLinks g s =>
      transferTemporalPlaquette A B H q.1 q.2) := by
    unfold transferTemporalPlaquette
    fun_prop
  exact (transferCostValue_continuous g).comp hp

/-- Integrability of a bounded real Boltzmann factor on a finite measure
    space, for either sign of the coupling. -/
private theorem transferExp_integrable_of_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (β M : ℝ) (E : α → ℝ)
    (hE : Measurable E) (hlo : ∀ x, 0 ≤ E x) (hhi : ∀ x, E x ≤ M) :
    Integrable (fun x => Real.exp (-β * E x)) μ := by
  have hf : Measurable (fun x => Real.exp (-β * E x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hE)
  refine (integrable_const (μ := μ) (Real.exp (|β| * M))).mono'
    hf.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  calc
    -β * E x ≤ |-β * E x| := le_abs_self _
    _ = |β| * E x := by rw [abs_mul, abs_neg, abs_of_nonneg (hlo x)]
    _ ≤ |β| * M := mul_le_mul_of_nonneg_left (hhi x) (abs_nonneg β)

theorem rectangularBoltzmann_integrable {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) :
    Integrable (fun U : RectangularConfiguration g s =>
      Real.exp (-(C.beta N p) * rectangularWilsonEnergy U))
      (transferRectangularPrior C s) := by
  letI : OpensMeasurableSpace (RectangularConfiguration g s) :=
    transferFinitePi_opensMeasurable (ι := RectangularSite s × Axis) g
  letI : IsFiniteMeasure (transferRectangularPrior C s) :=
    transferIntegralFinite _ (transferRectangularPrior_probability C s)
  exact transferExp_integrable_of_bound (transferRectangularPrior C s) (C.beta N p)
    (2 * (Fintype.card (RectangularSite s × Directions) : ℝ))
    (fun U => rectangularWilsonEnergy U) rectangularWilsonEnergy_continuous.measurable
    (fun U => (rectangularWilsonEnergy_bounds U).1)
    (fun U => (rectangularWilsonEnergy_bounds U).2)

theorem transferElectricBoltzmann_integrable {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    Integrable (fun H : TransferTemporalLinks g s =>
      Real.exp (-(C.beta N p) * transferElectricEnergy A B H))
      (transferTemporalPrior C s) := by
  letI : OpensMeasurableSpace (TransferTemporalLinks g s) :=
    transferFinitePi_opensMeasurable (ι := TransferSpatialSite s) g
  letI : IsFiniteMeasure (transferTemporalPrior C s) :=
    transferIntegralFinite _ (transferTemporalPrior_probability C s)
  exact transferExp_integrable_of_bound (transferTemporalPrior C s) (C.beta N p)
    (2 * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ))
    (fun H => transferElectricEnergy A B H)
    (transferElectricEnergy_continuous_H A B).measurable
    (fun H => (transferElectricEnergy_bounds A B H).1)
    (fun H => (transferElectricEnergy_bounds A B H).2)

theorem wilsonOneStepRawWeight_integrable {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    Integrable (fun H : TransferTemporalLinks g s =>
      wilsonOneStepRawWeight (C.beta N p) A B H) (transferTemporalPrior C s) := by
  have h := (transferElectricBoltzmann_integrable C N p s A B).const_mul
    (Real.exp (-(C.beta N p / 2) * (transferMagneticEnergy A + transferMagneticEnergy B)))
  refine h.congr ?_
  filter_upwards with H
  unfold wilsonOneStepRawWeight
  rw [← Real.exp_add]
  apply congrArg Real.exp
  ring

/-! ## Exact change of variables in the rectangular partition integral -/

theorem rectangularWilsonPartition_eq_layerRawIntegral {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p s =
      ∫ q : TransferLayerPair g s, ∏ t : TransferTimeIndex s,
        wilsonOneStepRawWeight (C.beta N p) (q.1 t) (q.1 (t + 1)) (q.2 t)
        ∂transferLayerPrior C s := by
  have hm : MeasurableEmbedding
      (fun q : TransferLayerPair g s => transferAssemble q.1 q.2) :=
    (transferLayerMeasurableEquiv g s).symm.measurableEmbedding
  change (∫ U : RectangularConfiguration g s,
    Real.exp (-(C.beta N p) * rectangularWilsonEnergy U)
      ∂transferRectangularPrior C s) = _
  calc
    _ = ∫ q : TransferLayerPair g s,
        Real.exp (-(C.beta N p) * rectangularWilsonEnergy (transferAssemble q.1 q.2))
          ∂transferLayerPrior C s :=
      ((transferAssemble_measurePreserving C s).integral_comp hm
        (fun U : RectangularConfiguration g s =>
          Real.exp (-(C.beta N p) * rectangularWilsonEnergy U))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with q
      exact rectangularBoltzmann_transferAssembleProduct (C.beta N p) q.1 q.2

theorem transferLayerRawProduct_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    Integrable (fun q : TransferLayerPair g s => ∏ t : TransferTimeIndex s,
      wilsonOneStepRawWeight (C.beta N p) (q.1 t) (q.1 (t + 1)) (q.2 t))
      (transferLayerPrior C s) := by
  have hm : MeasurableEmbedding
      (fun q : TransferLayerPair g s => transferAssemble q.1 q.2) :=
    (transferLayerMeasurableEquiv g s).symm.measurableEmbedding
  have hi : Integrable (fun q : TransferLayerPair g s =>
      Real.exp (-(C.beta N p) * rectangularWilsonEnergy (transferAssemble q.1 q.2)))
      (transferLayerPrior C s) :=
    ((transferAssemble_measurePreserving C s).integrable_comp_emb hm).2
      (rectangularBoltzmann_integrable C N p s)
  refine hi.congr ?_
  filter_upwards with q
  exact rectangularBoltzmann_transferAssembleProduct (C.beta N p) q.1 q.2

theorem rectangularWilsonPartition_eq_iteratedRawIntegral {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p s =
      ∫ A : TransferAllSpatial g s,
        (∫ H : TransferAllTemporal g s, ∏ t : TransferTimeIndex s,
          wilsonOneStepRawWeight (C.beta N p) (A t) (A (t + 1)) (H t)
          ∂transferAllTemporalPrior C s)
        ∂transferAllSpatialPrior C s := by
  letI : SFinite (transferAllSpatialPrior C s) :=
    transferIntegralSFinite _ (transferAllSpatialPrior_probability_aux C s)
  letI : SFinite (transferAllTemporalPrior C s) :=
    transferIntegralSFinite _ (transferAllTemporalPrior_probability C s)
  rw [rectangularWilsonPartition_eq_layerRawIntegral]
  have hi := transferLayerRawProduct_integrable C N p s
  unfold transferLayerPrior at hi ⊢
  exact integral_prod (fun q : TransferLayerPair g s => ∏ t : TransferTimeIndex s,
    wilsonOneStepRawWeight (C.beta N p) (q.1 t) (q.1 (t + 1)) (q.2 t)) hi

/-! ## Integrate temporal links, at fixed spatial layers -/

/-- This is exactly the definition of the existing one-step kernel:
    the symmetric magnetic factor can be pulled outside the Haar integral. -/
theorem wilsonOneStepKernel_eq_rawIntegral {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s A B =
      ∫ H : TransferTemporalLinks g s,
        wilsonOneStepRawWeight (C.beta N p) A B H ∂transferTemporalPrior C s := by
  unfold wilsonOneStepKernel wilsonOneStepRawWeight
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with H
  rw [← Real.exp_add]
  apply congrArg Real.exp
  ring

/-- The raw weights depend on just one temporal layer each. Holding A fixed,
    integration over the temporal product measure is the product of the
    existing Haar-integrated one-step kernels. -/
theorem transferRawTemporalIntegral_eq_kernelProduct {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (A : TransferAllSpatial g s) :
    (∫ H : TransferAllTemporal g s, ∏ t : TransferTimeIndex s,
        wilsonOneStepRawWeight (C.beta N p) (A t) (A (t + 1)) (H t)
        ∂transferAllTemporalPrior C s) =
      ∏ t : TransferTimeIndex s, wilsonOneStepKernel C N p s (A t) (A (t + 1)) := by
  classical
  letI : SigmaFinite (transferTemporalPrior C s) :=
    transferIntegralSigmaFinite _ (transferTemporalPrior_probability C s)
  calc
    _ = ∏ t : TransferTimeIndex s, ∫ H : TransferTemporalLinks g s,
        wilsonOneStepRawWeight (C.beta N p) (A t) (A (t + 1)) H
        ∂transferTemporalPrior C s := by
      unfold transferAllTemporalPrior
      exact integral_fintype_prod_eq_prod
        (μ := fun _ : TransferTimeIndex s => transferTemporalPrior C s)
        (fun t H => wilsonOneStepRawWeight (C.beta N p) (A t) (A (t + 1)) H)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro t _
      exact (wilsonOneStepKernel_eq_rawIntegral C N p s (A t) (A (t + 1))).symm

theorem transferCyclicKernel_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    Integrable (fun A : TransferAllSpatial g s =>
      ∏ t : TransferTimeIndex s, wilsonOneStepKernel C N p s (A t) (A (t + 1)))
      (transferAllSpatialPrior C s) := by
  letI : SFinite (transferAllTemporalPrior C s) :=
    transferIntegralSFinite _ (transferAllTemporalPrior_probability C s)
  have hi := transferLayerRawProduct_integrable C N p s
  unfold transferLayerPrior at hi
  refine hi.integral_prod_left.congr ?_
  filter_upwards with A
  exact transferRawTemporalIntegral_eq_kernelProduct C N p s A

/-- MAIN TARGET: the actual Wilson partition function equals the cyclic
    integral of the actual Haar-averaged Wilson transfer kernel. The time
    successor here is periodic, including the final-to-first link.
    This is not a trace identity for an L² operator. -/
theorem rectangularWilsonPartition_eq_cyclicKernelIntegral {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p s =
      ∫ A : TransferAllSpatial g s, ∏ t : TransferTimeIndex s,
        wilsonOneStepKernel C N p s (A t) (A (t + 1))
        ∂transferAllSpatialPrior C s := by
  rw [rectangularWilsonPartition_eq_iteratedRawIntegral]
  apply integral_congr_ae
  filter_upwards with A
  exact transferRawTemporalIntegral_eq_kernelProduct C N p s A

end YangMills

#print axioms YangMills.transferRectangularPrior_probability
#print axioms YangMills.transferTemporalPrior_probability
#print axioms YangMills.transferAllTemporalPrior_probability
#print axioms YangMills.transferTrace_abs_re_le
#print axioms YangMills.rectangularWilsonEnergy_bounds
#print axioms YangMills.transferElectricEnergy_bounds
#print axioms YangMills.rectangularWilsonEnergy_continuous
#print axioms YangMills.transferElectricEnergy_continuous_H
#print axioms YangMills.rectangularBoltzmann_integrable
#print axioms YangMills.transferElectricBoltzmann_integrable
#print axioms YangMills.wilsonOneStepRawWeight_integrable
#print axioms YangMills.rectangularWilsonPartition_eq_layerRawIntegral
#print axioms YangMills.transferLayerRawProduct_integrable
#print axioms YangMills.rectangularWilsonPartition_eq_iteratedRawIntegral
#print axioms YangMills.wilsonOneStepKernel_eq_rawIntegral
#print axioms YangMills.transferRawTemporalIntegral_eq_kernelProduct
#print axioms YangMills.transferCyclicKernel_integrable
#check @YangMills.rectangularWilsonPartition_eq_cyclicKernelIntegral
#print axioms YangMills.rectangularWilsonPartition_eq_cyclicKernelIntegral
