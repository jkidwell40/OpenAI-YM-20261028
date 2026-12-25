import WilsonTransferOperator

/-!
# Stage 8.5C — Gauge covariance and the exact double gauge average

COMPILATION CANDIDATE. Uses the verified Stage 8.5B operator, commit
901b65f88c3fa5bd488974d1b8bb81d837d786bd.

This checkpoint does not fix temporal gauge or replace the original measure.
It proves the independent boundary gauge symmetries and rewrites the same
Wilson kernel as a double normalized Haar average of the kernel obtained
by setting the intervening temporal links to one in the raw weight.
These structural identities hold for arbitrary real beta; the subsequent
positive-semidefinite theorem will require a nonnegative beta hypothesis.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

noncomputable section

namespace YangMills
open MeasureTheory TopologicalSpace Filter
open scoped BigOperators Matrix.Norms.Frobenius

/-- Two-sided translation at each coordinate of finite group-valued data. -/
private def transferGaugeCoordinates {g : GaugeGroup} {ι : Type*}
    (L R a : ι → g.image) : ι → g.image :=
  fun i => (L i * a i) * (R i)⁻¹

/-- A local gauge transformation on the spatial links of a slice.
    The gauge parameter is a group element at each spatial site. -/
def transferGaugeSpatial {g : GaugeGroup} {s : RectangularSides}
    (U : TransferTemporalLinks g s) (A : TransferSpatialLinks g s) :
    TransferSpatialLinks g s :=
  transferGaugeCoordinates
    (fun q : TransferSpatialSite s × SpaceAxis => U q.1)
    (fun q : TransferSpatialSite s × SpaceAxis => U (q.1 + Pi.single q.2 1)) A

/-- The intervening temporal links transform using the gauge parameters
    at the two respective boundary slices. -/
def transferGaugeTemporal {g : GaugeGroup} {s : RectangularSides}
    (U V H : TransferTemporalLinks g s) : TransferTemporalLinks g s :=
  transferGaugeCoordinates U V H

theorem transferGaugeSpatial_one {g : GaugeGroup} {s : RectangularSides}
    (A : TransferSpatialLinks g s) :
    transferGaugeSpatial (1 : TransferTemporalLinks g s) A = A := by
  funext q
  simp [transferGaugeSpatial, transferGaugeCoordinates]

theorem transferGaugeSpatial_mul {g : GaugeGroup} {s : RectangularSides}
    (U V : TransferTemporalLinks g s) (A : TransferSpatialLinks g s) :
    transferGaugeSpatial (U * V) A =
      transferGaugeSpatial U (transferGaugeSpatial V A) := by
  funext q
  simp only [transferGaugeSpatial, transferGaugeCoordinates, Pi.mul_apply, mul_inv_rev] <;> group

/-! ## Exact plaquette covariance in the original orientation -/

theorem transferSpatialPlaquette_gauge {g : GaugeGroup} {s : RectangularSides}
    (U : TransferTemporalLinks g s) (A : TransferSpatialLinks g s)
    (x : TransferSpatialSite s) (i j : SpaceAxis) :
    transferSpatialPlaquette (transferGaugeSpatial U A) x i j =
      (U x * transferSpatialPlaquette A x i j) * (U x)⁻¹ := by
  have h : x + Pi.single i 1 + Pi.single j 1 =
      x + Pi.single j 1 + Pi.single i 1 := add_right_comm _ _ _
  simp only [transferSpatialPlaquette, transferGaugeSpatial, transferGaugeCoordinates,
    mul_inv_rev, inv_inv, h] <;> group

theorem transferTemporalPlaquette_gauge {g : GaugeGroup} {s : RectangularSides}
    (U V H : TransferTemporalLinks g s) (A B : TransferSpatialLinks g s)
    (x : TransferSpatialSite s) (i : SpaceAxis) :
    transferTemporalPlaquette
      (transferGaugeSpatial U A) (transferGaugeSpatial V B)
      (transferGaugeTemporal U V H) x i =
      (U x * transferTemporalPlaquette A B H x i) * (U x)⁻¹ := by
  simp only [transferTemporalPlaquette, transferGaugeSpatial, transferGaugeTemporal,
    transferGaugeCoordinates, mul_inv_rev, inv_inv] <;> group

private theorem transferGaugeTrace_conj {g : GaugeGroup} (u h : g.image) :
    ((h * u) * h⁻¹).val.val.trace.re = u.val.val.trace.re := by
  have hcomm : ((h * u) * h⁻¹).val.val.trace.re =
      (h⁻¹ * (h * u)).val.val.trace.re := by
    change ((h * u).val.val * (h⁻¹).val.val).trace.re =
      ((h⁻¹).val.val * (h * u).val.val).trace.re
    rw [Matrix.trace_mul_comm]
  rw [hcomm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem transferMagneticEnergy_gauge {g : GaugeGroup} {s : RectangularSides}
    (U : TransferTemporalLinks g s) (A : TransferSpatialLinks g s) :
    transferMagneticEnergy (transferGaugeSpatial U A) = transferMagneticEnergy A := by
  classical
  unfold transferMagneticEnergy
  apply Finset.sum_congr rfl
  intro q _
  rw [transferSpatialPlaquette_gauge, transferGaugeTrace_conj]

theorem transferElectricEnergy_gauge {g : GaugeGroup} {s : RectangularSides}
    (U V H : TransferTemporalLinks g s) (A B : TransferSpatialLinks g s) :
    transferElectricEnergy
      (transferGaugeSpatial U A) (transferGaugeSpatial V B)
      (transferGaugeTemporal U V H) =
      transferElectricEnergy A B H := by
  classical
  unfold transferElectricEnergy
  apply Finset.sum_congr rfl
  intro q _
  rw [transferTemporalPlaquette_gauge, transferGaugeTrace_conj]

theorem wilsonOneStepRawWeight_gauge {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (U V H : TransferTemporalLinks g s) (A B : TransferSpatialLinks g s) :
    wilsonOneStepRawWeight β (transferGaugeSpatial U A) (transferGaugeSpatial V B)
      (transferGaugeTemporal U V H) = wilsonOneStepRawWeight β A B H := by
  simp only [wilsonOneStepRawWeight, transferMagneticEnergy_gauge, transferElectricEnergy_gauge]

/-! ## Re-express the temporal links rather than discarding them -/

/-- A temporal link field acts as a gauge parameter on the second slice.
    This is an algebraic identity for each original plaquette. -/
theorem transferTemporalPlaquette_ungauged {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s)
    (x : TransferSpatialSite s) (i : SpaceAxis) :
    transferTemporalPlaquette A B H x i =
      transferTemporalPlaquette A (transferGaugeSpatial H B) 1 x i := by
  simp only [transferTemporalPlaquette, transferGaugeSpatial, transferGaugeCoordinates,
    Pi.one_apply, mul_inv_rev, inv_inv, inv_one, mul_one, one_mul] <;> group

theorem transferElectricEnergy_ungauged {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    transferElectricEnergy A B H =
      transferElectricEnergy A (transferGaugeSpatial H B) 1 := by
  classical
  unfold transferElectricEnergy
  apply Finset.sum_congr rfl
  intro q _
  rw [transferTemporalPlaquette_ungauged A B H q.1 q.2]

theorem wilsonOneStepRawWeight_ungauged {g : GaugeGroup} {s : RectangularSides}
    (β : ℝ) (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) :
    wilsonOneStepRawWeight β A B H =
      wilsonOneStepRawWeight β A (transferGaugeSpatial H B) 1 := by
  unfold wilsonOneStepRawWeight
  rw [transferElectricEnergy_ungauged A B H, transferMagneticEnergy_gauge H B]

/-! ## Haar translations, without a commutativity hypothesis -/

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

theorem transferHaar_rightInvariant {g : GaugeGroup} (C : WilsonFamily g) :
    Measure.IsMulRightInvariant C.haar := by
  letI : SecondCountableTopology g.image := transferGauge_secondCountable g
  letI : MeasurableMul₂ g.image := inferInstance
  letI : Measure.IsHaarMeasure C.haar := C.invariantHaar
  letI : Measure.IsInvInvariant C.haar := transferHaar_invInvariant C
  have h : Measure.IsMulRightInvariant C.haar.inv := inferInstance
  rw [Measure.inv_eq_self] at h
  exact h

private theorem transferGaugeCoordinates_measurePreserving {g : GaugeGroup}
    {ι : Type*} [Fintype ι] (C : WilsonFamily g) (L R : ι → g.image) :
    MeasurePreserving (transferGaugeCoordinates L R)
      (Measure.pi (fun _ : ι => C.haar)) (Measure.pi (fun _ : ι => C.haar)) := by
  letI : SecondCountableTopology g.image := transferGauge_secondCountable g
  letI : MeasurableMul₂ g.image := inferInstance
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : IsFiniteMeasure C.haar := inferInstance
  letI : SigmaFinite C.haar := IsFiniteMeasure.toSigmaFinite C.haar
  letI : Measure.IsHaarMeasure C.haar := C.invariantHaar
  letI : Measure.IsMulRightInvariant C.haar := transferHaar_rightInvariant C
  unfold transferGaugeCoordinates
  exact measurePreserving_pi (fun _ : ι => C.haar) (fun _ : ι => C.haar)
    (fun i => (measurePreserving_mul_right C.haar (R i)⁻¹).comp
      (measurePreserving_mul_left C.haar (L i)))

private theorem transferGaugeCoordinates_embedding {g : GaugeGroup}
    {ι : Type*} [Fintype ι] (C : WilsonFamily g) (L R : ι → g.image) :
    MeasurableEmbedding (transferGaugeCoordinates L R) := by
  let e : (ι → g.image) ≃ᵐ (ι → g.image) :=
    { toEquiv :=
        { toFun := transferGaugeCoordinates L R
          invFun := transferGaugeCoordinates L⁻¹ R⁻¹
          left_inv := by
            intro a
            funext i
            simp only [transferGaugeCoordinates, Pi.inv_apply, inv_inv] <;> group
          right_inv := by
            intro a
            funext i
            simp only [transferGaugeCoordinates, Pi.inv_apply, inv_inv] <;> group }
      measurable_toFun := (transferGaugeCoordinates_measurePreserving C L R).measurable
      measurable_invFun := (transferGaugeCoordinates_measurePreserving C L⁻¹ R⁻¹).measurable }
  exact e.measurableEmbedding

theorem transferGaugeTemporal_measurePreserving {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) (U V : TransferTemporalLinks g s) :
    MeasurePreserving (transferGaugeTemporal U V)
      (transferTemporalPrior C s) (transferTemporalPrior C s) := by
  exact transferGaugeCoordinates_measurePreserving C U V

theorem transferGaugeTemporal_embedding {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) (U V : TransferTemporalLinks g s) :
    MeasurableEmbedding (transferGaugeTemporal U V) := by
  exact transferGaugeCoordinates_embedding C U V

theorem transferGaugeSpatial_measurePreserving {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) (U : TransferTemporalLinks g s) :
    MeasurePreserving (transferGaugeSpatial U)
      (transferSpatialPrior C s) (transferSpatialPrior C s) := by
  exact transferGaugeCoordinates_measurePreserving C
    (fun q : TransferSpatialSite s × SpaceAxis => U q.1) (fun q : TransferSpatialSite s × SpaceAxis => U (q.1 + Pi.single q.2 1))

theorem transferGaugeSpatial_embedding {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) (U : TransferTemporalLinks g s) :
    MeasurableEmbedding (transferGaugeSpatial U) := by
  exact transferGaugeCoordinates_embedding C
    (fun q : TransferSpatialSite s × SpaceAxis => U q.1) (fun q : TransferSpatialSite s × SpaceAxis => U (q.1 + Pi.single q.2 1))

/-! ## Independent boundary gauge invariance and exact averaging -/

/-- Independent gauge transformations of either boundary leave the original
    Haar-integrated Wilson kernel unchanged. -/
theorem wilsonOneStepKernel_gaugeInvariant {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (U V : TransferTemporalLinks g s) (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s (transferGaugeSpatial U A) (transferGaugeSpatial V B) =
      wilsonOneStepKernel C N p s A B := by
  simp only [wilsonOneStepKernel_eq_rawIntegral]
  have hMP := transferGaugeTemporal_measurePreserving C s U V
  have he := transferGaugeTemporal_embedding C s U V
  calc
    (∫ H : TransferTemporalLinks g s,
        wilsonOneStepRawWeight (C.beta N p) (transferGaugeSpatial U A)
          (transferGaugeSpatial V B) H ∂transferTemporalPrior C s) =
      ∫ H : TransferTemporalLinks g s,
        wilsonOneStepRawWeight (C.beta N p) (transferGaugeSpatial U A)
          (transferGaugeSpatial V B) (transferGaugeTemporal U V H)
          ∂transferTemporalPrior C s :=
      (hMP.integral_comp he
        (fun H => wilsonOneStepRawWeight (C.beta N p) (transferGaugeSpatial U A)
          (transferGaugeSpatial V B) H)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with H
      exact wilsonOneStepRawWeight_gauge (C.beta N p) U V H A B

theorem wilsonOneStepKernel_eq_gaugeAverage {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s A B =
      ∫ H : TransferTemporalLinks g s,
        wilsonOneStepRawWeight (C.beta N p) A (transferGaugeSpatial H B) 1
          ∂transferTemporalPrior C s := by
  rw [wilsonOneStepKernel_eq_rawIntegral]
  apply integral_congr_ae
  filter_upwards with H
  exact wilsonOneStepRawWeight_ungauged (C.beta N p) A B H

/-- A double Haar average over independent boundary gauge parameters.
    This is the exact original kernel, NOT a replacement kernel.
    The unaveraged raw weight at identity temporal links is now isolated
    as the remaining positive-definiteness problem. -/
theorem wilsonOneStepKernel_eq_doubleGaugeAverage {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s A B =
      ∫ U : TransferTemporalLinks g s,
        (∫ V : TransferTemporalLinks g s,
          wilsonOneStepRawWeight (C.beta N p) (transferGaugeSpatial U A)
            (transferGaugeSpatial V B) 1 ∂transferTemporalPrior C s)
        ∂transferTemporalPrior C s := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) :=
    transferTemporalPrior_probability C s
  calc
    _ = ∫ _U : TransferTemporalLinks g s,
        wilsonOneStepKernel C N p s A B ∂transferTemporalPrior C s := by simp [integral_const, measureReal_def]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with U
      rw [← wilsonOneStepKernel_eq_gaugeAverage C N p s (transferGaugeSpatial U A) B]
      have h := wilsonOneStepKernel_gaugeInvariant C N p s U 1 A B
      simpa only [transferGaugeSpatial_one] using h.symm

end YangMills

#print axioms YangMills.transferGaugeSpatial
#print axioms YangMills.transferGaugeTemporal
#print axioms YangMills.transferGaugeSpatial_one
#print axioms YangMills.transferGaugeSpatial_mul
#print axioms YangMills.transferSpatialPlaquette_gauge
#print axioms YangMills.transferTemporalPlaquette_gauge
#print axioms YangMills.transferMagneticEnergy_gauge
#print axioms YangMills.transferElectricEnergy_gauge
#print axioms YangMills.wilsonOneStepRawWeight_gauge
#print axioms YangMills.transferTemporalPlaquette_ungauged
#print axioms YangMills.transferElectricEnergy_ungauged
#print axioms YangMills.wilsonOneStepRawWeight_ungauged
#print axioms YangMills.transferHaar_rightInvariant
#print axioms YangMills.transferGaugeTemporal_measurePreserving
#print axioms YangMills.transferGaugeTemporal_embedding
#print axioms YangMills.transferGaugeSpatial_measurePreserving
#print axioms YangMills.transferGaugeSpatial_embedding
#print axioms YangMills.wilsonOneStepKernel_gaugeInvariant
#print axioms YangMills.wilsonOneStepKernel_eq_gaugeAverage
#print axioms YangMills.wilsonOneStepKernel_eq_doubleGaugeAverage
