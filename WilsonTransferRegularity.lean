import WilsonTransferIntegral

/-!
# Stage 8.5A — Concrete Wilson transfer-kernel regularity (Fix 2)

COMPILATION CANDIDATE. The previous exact cyclic integral is verified.
This file supplies uniform pointwise bounds, joint continuity/measurability,
symmetry under time reversal, and square integrability of the SAME kernel.

These statements are valid for either sign of the real bare coupling.
Pointwise positivity is NOT positivity of the Hilbert-space operator.
The operator construction, positive semidefiniteness, trace class, the
operator trace identity, and all gap/continuum estimates remain separate.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

noncomputable section

namespace YangMills
open MeasureTheory TopologicalSpace Filter
open scoped BigOperators Matrix.Norms.Frobenius Topology ENNReal

private theorem transferRegularityGauge_secondCountable (g : GaugeGroup) :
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

private theorem transferRegularityFinitePi_opensMeasurable {ι : Type*} [Fintype ι]
    (g : GaugeGroup) : OpensMeasurableSpace (ι → g.image) := by
  letI : Countable ι := inferInstance
  letI : SecondCountableTopology g.image := transferRegularityGauge_secondCountable g
  exact Pi.opensMeasurableSpace


private def transferRegularityCost {g : GaugeGroup} (u : g.image) : ℝ :=
  1 - u.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ)

private theorem transferRegularityCost_bounds {g : GaugeGroup} (u : g.image) :
    0 ≤ transferRegularityCost u ∧ transferRegularityCost u ≤ 2 := by
  have hn : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  have h : |u.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).2
    simpa only [one_mul] using transferTrace_abs_re_le u
  rw [abs_le] at h
  unfold transferRegularityCost
  constructor <;> linarith [h.1, h.2]

private theorem transferRegularityCost_continuous (g : GaugeGroup) :
    Continuous (fun u : g.image => transferRegularityCost u) := by
  unfold transferRegularityCost
  have hv : Continuous (fun u : g.image => u.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact continuous_const.sub ((Complex.continuous_re.comp hv.matrix_trace).div_const _)

private theorem transferRegularityCostSum_bounds {g : GaugeGroup} {ι : Type*}
    [Fintype ι] (P : ι → g.image) :
    0 ≤ (∑ i, transferRegularityCost (P i)) ∧
      (∑ i, transferRegularityCost (P i)) ≤ 2 * (Fintype.card ι : ℝ) := by
  classical
  constructor
  · exact Finset.sum_nonneg (fun i _ => (transferRegularityCost_bounds (P i)).1)
  · calc
      (∑ i, transferRegularityCost (P i)) ≤ ∑ _i : ι, (2 : ℝ) :=
        Finset.sum_le_sum (fun i _ => (transferRegularityCost_bounds (P i)).2)
      _ = 2 * (Fintype.card ι : ℝ) := by simp [nsmul_eq_mul, mul_comm]


theorem transferSpatialPrior_probability {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    IsProbabilityMeasure (transferSpatialPrior C s) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  unfold transferSpatialPrior
  infer_instance

/-! ## Pointwise uniform bounds on the exact kernel -/

theorem transferMagneticEnergy_bounds {g : GaugeGroup} {s : RectangularSides}
    (A : TransferSpatialLinks g s) :
    0 ≤ transferMagneticEnergy A ∧
      transferMagneticEnergy A ≤
        2 * (Fintype.card (TransferSpatialSite s × TransferSpatialDirections) : ℝ) := by
  exact transferRegularityCostSum_bounds
    (fun q : TransferSpatialSite s × TransferSpatialDirections =>
      transferSpatialPlaquette A q.1 q.2.val.1 q.2.val.2)

/-- Uniform upper bound for the symmetric one-step energy at fixed spatial size. -/
def transferKernelEnergyBound (s : RectangularSides) : ℝ :=
  2 * (Fintype.card (TransferSpatialSite s × TransferSpatialDirections) : ℝ) +
  2 * (Fintype.card (TransferSpatialSite s × SpaceAxis) : ℝ)

theorem transferOneStepEnergy_bounds {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    0 ≤ transferOneStepEnergy A B H ∧
      transferOneStepEnergy A B H ≤ transferKernelEnergyBound s := by
  have hA := transferMagneticEnergy_bounds A
  have hB := transferMagneticEnergy_bounds B
  have hE := transferElectricEnergy_bounds A B H
  unfold transferOneStepEnergy transferKernelEnergyBound
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hE.1, hE.2]

theorem wilsonOneStepRawWeight_bounds {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    Real.exp (-(|β| * transferKernelEnergyBound s)) ≤
      wilsonOneStepRawWeight β A B H ∧
    wilsonOneStepRawWeight β A B H ≤
      Real.exp (|β| * transferKernelEnergyBound s) := by
  rw [wilsonOneStepRawWeight_eq_energy]
  have h := transferOneStepEnergy_bounds A B H
  have ha : |-β * transferOneStepEnergy A B H| ≤ |β| * transferKernelEnergyBound s := by
    rw [abs_mul, abs_neg, abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg β)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp ha).1,
    Real.exp_le_exp.mpr (abs_le.mp ha).2⟩

theorem wilsonOneStepKernel_bounds {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    Real.exp (-(|C.beta N p| * transferKernelEnergyBound s)) ≤
      wilsonOneStepKernel C N p s A B ∧
    wilsonOneStepKernel C N p s A B ≤
      Real.exp (|C.beta N p| * transferKernelEnergyBound s) := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  rw [wilsonOneStepKernel_eq_rawIntegral]
  have hi := wilsonOneStepRawWeight_integrable C N p s A B
  constructor
  · calc
      _ = ∫ _H : TransferTemporalLinks g s,
          Real.exp (-(|C.beta N p| * transferKernelEnergyBound s))
            ∂transferTemporalPrior C s := by simp [integral_const, measureReal_def]
      _ ≤ _ := integral_mono (integrable_const _) hi
        (fun H => (wilsonOneStepRawWeight_bounds (C.beta N p) A B H).1)
  · calc
      _ ≤ ∫ _H : TransferTemporalLinks g s,
          Real.exp (|C.beta N p| * transferKernelEnergyBound s)
            ∂transferTemporalPrior C s :=
        integral_mono hi (integrable_const _)
          (fun H => (wilsonOneStepRawWeight_bounds (C.beta N p) A B H).2)
      _ = _ := by simp [integral_const, measureReal_def]

/-- Strict pointwise positivity, not a positive-semidefinite operator theorem. -/
theorem wilsonOneStepKernel_pos {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    0 < wilsonOneStepKernel C N p s A B :=
  (Real.exp_pos _).trans_le (wilsonOneStepKernel_bounds C N p s A B).1

/-! ## Joint continuity, measurability and square integrability -/

theorem transferMagneticEnergy_continuous {g : GaugeGroup} {s : RectangularSides} :
    Continuous (fun A : TransferSpatialLinks g s => transferMagneticEnergy A) := by
  classical
  unfold transferMagneticEnergy
  refine continuous_finsetSum _ (fun q _ => ?_)
  have hp : Continuous (fun A : TransferSpatialLinks g s =>
      transferSpatialPlaquette A q.1 q.2.val.1 q.2.val.2) := by
    unfold transferSpatialPlaquette
    fun_prop
  exact (transferRegularityCost_continuous g).comp hp

theorem transferElectricEnergy_continuous_AB {g : GaugeGroup} {s : RectangularSides}
    (H : TransferTemporalLinks g s) :
    Continuous (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      transferElectricEnergy q.1 q.2 H) := by
  classical
  unfold transferElectricEnergy
  refine continuous_finsetSum _ (fun q _ => ?_)
  have hp : Continuous (fun a : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      transferTemporalPlaquette a.1 a.2 H q.1 q.2) := by
    unfold transferTemporalPlaquette
    fun_prop
  exact (transferRegularityCost_continuous g).comp hp

theorem wilsonOneStepRawWeight_continuous_AB {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (H : TransferTemporalLinks g s) :
    Continuous (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      wilsonOneStepRawWeight β q.1 q.2 H) := by
  have hA : Continuous (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      transferMagneticEnergy q.1) := transferMagneticEnergy_continuous.comp continuous_fst
  have hB : Continuous (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      transferMagneticEnergy q.2) := transferMagneticEnergy_continuous.comp continuous_snd
  unfold wilsonOneStepRawWeight
  exact Real.continuous_exp.comp
    ((continuous_const.mul (hA.add hB)).sub
      (continuous_const.mul (transferElectricEnergy_continuous_AB H)))

private theorem transferRegularity_continuous_integral {X H : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [MeasurableSpace H]
    (μ : Measure H) [IsFiniteMeasure μ] (F : X → H → ℝ)
    (hsec : ∀ x, AEStronglyMeasurable (F x) μ)
    (hbound : ∃ B : ℝ, ∀ x h, ‖F x h‖ ≤ B)
    (hcont : ∀ h, Continuous (fun x => F x h)) :
    Continuous (fun x => ∫ h, F x h ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall hsec
  · obtain ⟨B, hB⟩ := hbound
    exact ⟨B, Filter.Eventually.of_forall
      (fun y => Filter.Eventually.of_forall (hB y))⟩
  · exact Filter.Eventually.of_forall (fun h => (hcont h).continuousAt)

set_option maxHeartbeats 8000000 in
theorem wilsonOneStepKernel_continuous {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    Continuous (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      wilsonOneStepKernel C N p s q.1 q.2) := by
  letI : SecondCountableTopology g.image := transferRegularityGauge_secondCountable g
  letI : SecondCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : FirstCountableTopology (TransferSpatialLinks g s × TransferSpatialLinks g s) :=
    inferInstance
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  -- Fix 1: fully determine both source types before applying the generic theorem.
  let F : (TransferSpatialLinks g s × TransferSpatialLinks g s) →
      TransferTemporalLinks g s → ℝ :=
    fun q H => wilsonOneStepRawWeight (C.beta N p) q.1 q.2 H
  have hsec : ∀ q, AEStronglyMeasurable (F q) (transferTemporalPrior C s) := by
    intro q
    exact (wilsonOneStepRawWeight_integrable C N p s q.1 q.2).aestronglyMeasurable
  have hbound : ∃ B : ℝ, ∀ q H, ‖F q H‖ ≤ B := by
    refine ⟨Real.exp (|C.beta N p| * transferKernelEnergyBound s), ?_⟩
    intro q H
    change ‖wilsonOneStepRawWeight (C.beta N p) q.1 q.2 H‖ ≤ _
    have hb := wilsonOneStepRawWeight_bounds (C.beta N p) q.1 q.2 H
    have hp : 0 ≤ wilsonOneStepRawWeight (C.beta N p) q.1 q.2 H :=
      (Real.exp_pos _).le.trans hb.1
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact hb.2
  have hcont : ∀ H, Continuous (fun q => F q H) := by
    intro H
    exact wilsonOneStepRawWeight_continuous_AB (C.beta N p) H
  have hIntegral : Continuous (fun q => ∫ H, F q H ∂transferTemporalPrior C s) :=
    transferRegularity_continuous_integral
      (X := TransferSpatialLinks g s × TransferSpatialLinks g s)
      (H := TransferTemporalLinks g s)
      (transferTemporalPrior C s) F hsec hbound hcont
  have hEq : (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      wilsonOneStepKernel C N p s q.1 q.2) =
      (fun q => ∫ H, F q H ∂transferTemporalPrior C s) := by
    funext q
    exact wilsonOneStepKernel_eq_rawIntegral C N p s q.1 q.2
  rw [hEq]
  exact hIntegral

theorem wilsonOneStepKernel_measurable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    Measurable (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      wilsonOneStepKernel C N p s q.1 q.2) := by
  letI : SecondCountableTopology g.image := transferRegularityGauge_secondCountable g
  letI : SecondCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : OpensMeasurableSpace (TransferSpatialLinks g s) :=
    transferRegularityFinitePi_opensMeasurable (ι := TransferSpatialSite s × SpaceAxis) g
  exact (wilsonOneStepKernel_continuous C N p s).measurable

/-- Square-integrable real kernel on the normalized spatial product prior.
    This is the analytic input to the subsequent Hilbert-Schmidt construction,
    not itself the construction or an operator-norm statement. -/
theorem wilsonOneStepKernel_square_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    Integrable (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      (wilsonOneStepKernel C N p s q.1 q.2)^2)
      ((transferSpatialPrior C s).prod (transferSpatialPrior C s)) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) :=
    transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure ((transferSpatialPrior C s).prod (transferSpatialPrior C s)) :=
    inferInstance
  letI : IsFiniteMeasure ((transferSpatialPrior C s).prod (transferSpatialPrior C s)) :=
    inferInstance
  let M := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
  have hm := wilsonOneStepKernel_measurable C N p s
  have hsq : Measurable (fun q : TransferSpatialLinks g s × TransferSpatialLinks g s =>
      (wilsonOneStepKernel C N p s q.1 q.2)^2) := by
    exact hm.pow_const (2 : ℕ)
  refine (integrable_const (μ := (transferSpatialPrior C s).prod
    (transferSpatialPrior C s)) (M^2)).mono' hsq.aestronglyMeasurable ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hp := (wilsonOneStepKernel_pos C N p s q.1 q.2).le
  have hb : wilsonOneStepKernel C N p s q.1 q.2 ≤ M :=
    (wilsonOneStepKernel_bounds C N p s q.1 q.2).2
  simp only [pow_two]
  exact mul_le_mul hb hb hp (hp.trans hb)

/-! ## Reversal of the actual plaquette / Haar-integrated kernel -/

private theorem transferRegularityTrace_inv {g : GaugeGroup} (u : g.image) :
    (u⁻¹).val.val.trace.re = u.val.val.trace.re := by
  change (Matrix.trace (Matrix.conjTranspose u.val.val)).re = u.val.val.trace.re
  rw [Matrix.trace_conjTranspose] <;> rfl

private theorem transferRegularityTrace_mul_comm {g : GaugeGroup} (u v : g.image) :
    (u * v).val.val.trace.re = (v * u).val.val.trace.re := by
  change (u.val.val * v.val.val).trace.re = (v.val.val * u.val.val).trace.re
  rw [Matrix.trace_mul_comm]

private theorem transferRegularityTrace_conj {g : GaugeGroup} (u h : g.image) :
    ((h⁻¹ * u) * h).val.val.trace.re = u.val.val.trace.re := by
  rw [transferRegularityTrace_mul_comm (h⁻¹ * u) h]
  rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem transferTemporalPlaquette_reverse {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s)
    (x : TransferSpatialSite s) (i : SpaceAxis) :
    transferTemporalPlaquette B A H⁻¹ x i =
      ((H x)⁻¹ * (transferTemporalPlaquette A B H x i)⁻¹) * H x := by
  unfold transferTemporalPlaquette
  simp only [Pi.inv_apply, inv_inv, mul_inv_rev] <;> group

theorem transferElectricEnergy_reverse {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    transferElectricEnergy B A H⁻¹ = transferElectricEnergy A B H := by
  classical
  unfold transferElectricEnergy
  apply Finset.sum_congr rfl
  intro q _
  rw [transferTemporalPlaquette_reverse, transferRegularityTrace_conj,
    transferRegularityTrace_inv]

theorem wilsonOneStepRawWeight_reverse {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    wilsonOneStepRawWeight β B A H⁻¹ = wilsonOneStepRawWeight β A B H := by
  unfold wilsonOneStepRawWeight
  rw [transferElectricEnergy_reverse, add_comm (transferMagneticEnergy B) (transferMagneticEnergy A)]

/-! The available Mathlib Haar inversion instance in Unique.lean has a
commutative-group hypothesis. Instead prove inversion for a normalized
left-invariant measure on any measurable group directly by Tonelli.
This avoids imposing commutativity, right invariance, or any new hypothesis
on the Wilson gauge group. -/

private theorem transferRegularity_probability_inv {G : Type*}
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    Measure.IsInvInvariant μ := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  constructor
  change Measure.map (fun x : G => x⁻¹) μ = μ
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf measurable_inv]
  have hmeas : Measurable (fun q : G × G => f (q.1⁻¹ * q.2)) :=
    hf.comp (measurable_fst.inv.mul measurable_snd)
  have hrow (x : G) :
      (∫⁻ y, f (x⁻¹ * y) ∂μ) = ∫⁻ y, f y ∂μ :=
    lintegral_mul_left_eq_self (μ := μ) f x⁻¹
  have hcol (y : G) :
      (∫⁻ x, f (x⁻¹ * y) ∂μ) = ∫⁻ x, f x⁻¹ ∂μ := by
    calc
      _ = ∫⁻ z, f ((y * z)⁻¹ * y) ∂μ :=
        (lintegral_mul_left_eq_self (μ := μ) (fun x => f (x⁻¹ * y)) y).symm
      _ = _ := by simp [mul_inv_rev, mul_assoc]
  have hswap :
      (∫⁻ x, ∫⁻ y, f (x⁻¹ * y) ∂μ ∂μ) =
        ∫⁻ y, ∫⁻ x, f (x⁻¹ * y) ∂μ ∂μ :=
    lintegral_lintegral_swap (μ := μ) (ν := μ)
      (f := fun x y => f (x⁻¹ * y)) hmeas.aemeasurable
  calc
    (∫⁻ x, f x⁻¹ ∂μ) =
        ∫⁻ y, ∫⁻ x, f (x⁻¹ * y) ∂μ ∂μ := by
      simp only [hcol, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, ∫⁻ y, f (x⁻¹ * y) ∂μ ∂μ := hswap.symm
    _ = ∫⁻ y, f y ∂μ := by
      simp only [hrow, lintegral_const, measure_univ, mul_one]

theorem transferHaar_invInvariant {g : GaugeGroup} (C : WilsonFamily g) :
    Measure.IsInvInvariant C.haar := by
  letI : SecondCountableTopology g.image := transferRegularityGauge_secondCountable g
  letI : MeasurableMul₂ g.image := inferInstance
  letI : Measure.IsHaarMeasure C.haar := C.invariantHaar
  letI : IsProbabilityMeasure C.haar := C.probability
  exact transferRegularity_probability_inv C.haar

theorem transferTemporalPrior_inv_measurePreserving {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    MeasurePreserving (fun H : TransferTemporalLinks g s => H⁻¹)
      (transferTemporalPrior C s) (transferTemporalPrior C s) := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : IsFiniteMeasure C.haar := inferInstance
  letI : SigmaFinite C.haar := IsFiniteMeasure.toSigmaFinite C.haar
  letI : Measure.IsInvInvariant C.haar := transferHaar_invInvariant C
  unfold transferTemporalPrior
  exact measurePreserving_pi (fun _ : TransferSpatialSite s => C.haar)
    (fun _ : TransferSpatialSite s => C.haar) (fun _ => Measure.measurePreserving_inv C.haar)

/-- Reversal symmetry of the ORIGINAL Haar-integrated Wilson kernel. -/
theorem wilsonOneStepKernel_symm {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s A B = wilsonOneStepKernel C N p s B A := by
  simp only [wilsonOneStepKernel_eq_rawIntegral]
  have hMP := transferTemporalPrior_inv_measurePreserving C s
  let e : TransferTemporalLinks g s ≃ᵐ TransferTemporalLinks g s :=
    { toEquiv :=
        { toFun := fun H => H⁻¹
          invFun := fun H => H⁻¹
          left_inv := fun H => inv_inv H
          right_inv := fun H => inv_inv H }
      measurable_toFun := hMP.measurable
      measurable_invFun := hMP.measurable }
  have he : MeasurableEmbedding (fun H : TransferTemporalLinks g s => H⁻¹) :=
    e.measurableEmbedding
  calc
    _ = ∫ H : TransferTemporalLinks g s,
        wilsonOneStepRawWeight (C.beta N p) B A H⁻¹ ∂transferTemporalPrior C s := by
      apply integral_congr_ae
      filter_upwards with H
      exact (wilsonOneStepRawWeight_reverse (C.beta N p) A B H).symm
    _ = _ := hMP.integral_comp he
      (fun H : TransferTemporalLinks g s => wilsonOneStepRawWeight (C.beta N p) B A H)

end YangMills

#print axioms YangMills.transferSpatialPrior_probability
#print axioms YangMills.transferMagneticEnergy_bounds
#print axioms YangMills.transferOneStepEnergy_bounds
#print axioms YangMills.wilsonOneStepRawWeight_bounds
#print axioms YangMills.wilsonOneStepKernel_bounds
#print axioms YangMills.wilsonOneStepKernel_pos
#print axioms YangMills.transferMagneticEnergy_continuous
#print axioms YangMills.transferElectricEnergy_continuous_AB
#print axioms YangMills.wilsonOneStepRawWeight_continuous_AB
#print axioms YangMills.wilsonOneStepKernel_continuous
#print axioms YangMills.wilsonOneStepKernel_measurable
#print axioms YangMills.wilsonOneStepKernel_square_integrable
#print axioms YangMills.transferTemporalPlaquette_reverse
#print axioms YangMills.transferElectricEnergy_reverse
#print axioms YangMills.wilsonOneStepRawWeight_reverse
#print axioms YangMills.transferHaar_invInvariant
#print axioms YangMills.transferTemporalPrior_inv_measurePreserving
#print axioms YangMills.wilsonOneStepKernel_symm
