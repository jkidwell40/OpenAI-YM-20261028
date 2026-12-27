import WilsonContinuumThermalComparison
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Stage 9F — Actual public Wilson moments in time-layer variables

Fix 2: explicit matrix membership reduction, correctly indented.
Fix 1: explicit matrix compactness and zeta reduction of time-layer binders.
Candidate after verified Stage 9E, commit
2efb9c286f758005960210f8ec21998c29058b1e (496 audited reports).

Use precisely the public finiteMoment and smear (including their
renormalized, complex-valued insertions), the original Wilson law, and
the proved Haar reindexing. The marks are not replaced by Gaussian or
single-time observables. Disintegrate against the temporal Haar product.
The public locality hypothesis gives a finite set of relevant time layers
for each token, with the SAME integer stencil at all cutoffs and volumes.

Bounds here are finite-cutoff bounds, not uniform renormalized bounds.
The public Converges takes the mesh limit first at each fixed volume.
Identification of reflected multi-slice insertions with L2 transfer
products, quantitative cutoff control, selected-phase realization and
the weak-coupling seed are not asserted here.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped BigOperators Topology ENNReal InnerProductSpace

/-- The product of the original, unintegrated one-step weights. -/
def transferPublicRawProduct {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (q : TransferLayerPair g s) : ℝ :=
  ∏ t : TransferTimeIndex s,
    wilsonOneStepRawWeight (C.beta N p) (q.1 t) (q.1 (t+1)) (q.2 t)

/-- Normalize by the actual original partition function. No hypothesis
on the observable is needed for this Bochner integral change of measure;
integrability for the continuous public finite moments is shown below. -/
theorem wilsonPublicIntegral_eq_layerRaw {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (F : Configuration g (C.period p * C.denominator N) → ℂ) :
    (∫ U, F U ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      ((rectangularWilsonPartition C N p (cubeSides (C.period p * C.denominator N)) : ℝ) : ℂ)⁻¹ *
      ∫ q : TransferLayerPair g (cubeSides (C.period p * C.denominator N)),
        F (transferAssemble q.1 q.2) * (transferPublicRawProduct C N p _ q : ℂ)
        ∂transferLayerPrior C (cubeSides (C.period p * C.denominator N)) := by
  let s := cubeSides (C.period p * C.denominator N)
  let μ := transferRectangularPrior C s
  let w : RectangularConfiguration g s → ℝ :=
    fun U => Real.exp (-(C.beta N p) * rectangularWilsonEnergy U)
  let Z := rectangularWilsonPartition C N p s
  have hZ : 0 < Z := rectangularWilsonPartition_pos_of_beta_nonneg C N p s hβ
  have hw : Integrable w μ := rectangularBoltzmann_integrable C N p s
  have hd : AEMeasurable (fun U => ENNReal.ofReal (w U / Z)) μ :=
    (hw.aestronglyMeasurable.aemeasurable.div_const Z).ennreal_ofReal
  have htop : ∀ᵐ U ∂μ, ENNReal.ofReal (w U / Z) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hm : MeasurableEmbedding
      (fun q : TransferLayerPair g s => transferAssemble q.1 q.2) :=
    (transferLayerMeasurableEquiv g s).symm.measurableEmbedding
  change (∫ U, F U ∂μ.withDensity (fun U => ENNReal.ofReal (w U / Z))) =
    (Z : ℂ)⁻¹ * ∫ q : TransferLayerPair g s,
      F (transferAssemble q.1 q.2) * (transferPublicRawProduct C N p s q : ℂ)
      ∂transferLayerPrior C s
  rw [integral_withDensity_eq_integral_toReal_smul₀ hd htop]
  calc
    _ = (Z : ℂ)⁻¹ * ∫ U, F U * (w U : ℂ) ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with U
      have hwu : 0 ≤ w U := (Real.exp_pos _).le
      rw [ENNReal.toReal_ofReal (div_nonneg hwu hZ.le), Complex.real_smul]
      rw [Complex.ofReal_div, div_eq_mul_inv]
      ring
    _ = _ := by
      congr 1
      calc
        _ = ∫ q : TransferLayerPair g s,
            F (transferAssemble q.1 q.2) * (w (transferAssemble q.1 q.2) : ℂ)
            ∂transferLayerPrior C s :=
          ((transferAssemble_measurePreserving C s).integral_comp hm
            (fun U : RectangularConfiguration g s => F U * (w U : ℂ))).symm
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with q
          have h : w (transferAssemble q.1 q.2) =
              transferPublicRawProduct C N p s q :=
            rectangularBoltzmann_transferAssembleProduct (C.beta N p) q.1 q.2
          rw [h]

/-- At fixed spatial layers, the actual temporal product with an arbitrary
mark, which may couple several different temporal layers. -/
def transferPublicMarkedSpatialWeight {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (F : RectangularConfiguration g s → ℂ)
    (A : TransferAllSpatial g s) : ℂ :=
  ∫ H : TransferAllTemporal g s,
    F (transferAssemble A H) * (transferPublicRawProduct C N p s (A,H) : ℂ)
    ∂transferAllTemporalPrior C s

/-- Multiplying by a bounded measurable insertion preserves integrability
against the original real Boltzmann product. -/
theorem transferPublicLayerMarked_integrable {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (F : RectangularConfiguration g s → ℂ) (hF : Measurable F)
    (M : ℝ) (hM : ∀ U, ‖F U‖ ≤ M) :
    Integrable (fun q : TransferLayerPair g s =>
      F (transferAssemble q.1 q.2) * (transferPublicRawProduct C N p s q : ℂ))
      (transferLayerPrior C s) := by
  have hw : Integrable (transferPublicRawProduct C N p s) (transferLayerPrior C s) :=
    transferLayerRawProduct_integrable C N p s
  have hm : Measurable (fun q : TransferLayerPair g s => F (transferAssemble q.1 q.2)) :=
    hF.comp (transferLayerMeasurableEquiv g s).symm.measurable
  have hcw : AEMeasurable (fun q : TransferLayerPair g s =>
      (transferPublicRawProduct C N p s q : ℂ)) (transferLayerPrior C s) :=
    Complex.continuous_ofReal.measurable.comp_aemeasurable hw.aestronglyMeasurable.aemeasurable
  refine (hw.norm.const_mul M).mono' (hm.aemeasurable.mul hcw).aestronglyMeasurable ?_
  filter_upwards with q
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (hM (transferAssemble q.1 q.2)) (norm_nonneg _)

/-- Actual marked expectation in the public measure, as an iterated
spatial and temporal integral, with the ORIGINAL trace normalization. -/
theorem wilsonPublicIntegral_eq_markedSpatial {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (F : Configuration g (C.period p * C.denominator N) → ℂ)
    (hF : Measurable F) (M : ℝ) (hM : ∀ U, ‖F U‖ ≤ M) :
    let s := cubeSides (C.period p * C.denominator N)
    (∫ U, F U ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ A, transferPublicMarkedSpatialWeight C N p s F A ∂transferAllSpatialPrior C s := by
  let s := cubeSides (C.period p * C.denominator N)
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferAllSpatialPrior C s) := by
    unfold transferAllSpatialPrior
    infer_instance
  letI : IsProbabilityMeasure (transferAllTemporalPrior C s) :=
    transferAllTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferAllSpatialPrior C s) := inferInstance
  letI : IsFiniteMeasure (transferAllTemporalPrior C s) := inferInstance
  letI : SFinite (transferAllSpatialPrior C s) := inferInstance
  letI : SFinite (transferAllTemporalPrior C s) := inferInstance
  dsimp only
  rw [wilsonPublicIntegral_eq_layerRaw C N p hβ F, rectangularWilsonPartition_eq_traceMoment]
  congr 1
  have hi := transferPublicLayerMarked_integrable C N p s F hF M hM
  unfold transferLayerPrior at hi ⊢
  exact integral_prod (fun q : TransferLayerPair g s =>
    F (transferAssemble q.1 q.2) * (transferPublicRawProduct C N p s q : ℂ)) hi

/-! ## The marks are the actual public ones, continuous at each cutoff -/

/-- The unitary matrices form a closed subset of the compact product
of closed complex unit disks. This supplies compactness without
assuming any additional property of the public gauge group. -/
private theorem transferPublicUnitary_compact (n : ℕ) :
    CompactSpace (UnitaryRepresentation n) := by
  classical
  let I := Fin (n+1)
  let K : Set (Matrix I I ℂ) :=
    Set.univ.pi (fun _ : I => Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℂ) 1))
  have hK : IsCompact K := by
    exact isCompact_univ_pi (fun _ : I =>
      isCompact_univ_pi (fun _ : I => isCompact_closedBall (0 : ℂ) 1))
  have hc : IsClosed (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) := by
    have heq : (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) =
        {U : Matrix I I ℂ | U * star U = 1} := by
      ext U
      exact Matrix.mem_unitaryGroup_iff
    rw [heq]
    have hcont : Continuous (fun U : Matrix I I ℂ => U * star U) :=
      continuous_id.mul continuous_star
    exact isClosed_eq hcont continuous_const
  have hsub : (Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)) ⊆ K := by
    intro U hU
    change (∀ i : I, i ∈ (Set.univ : Set I) →
      ∀ j : I, j ∈ (Set.univ : Set I) →
        dist (U i j) (0 : ℂ) ≤ 1)
    intro i hi j hj
    rw [dist_zero_right]
    exact entry_norm_bound_of_unitary hU i j
  change CompactSpace (↥(Matrix.unitaryGroup I ℂ : Set (Matrix I I ℂ)))
  exact isCompact_iff_compactSpace.mp (hK.of_isClosed_subset hc hsub)

private theorem transferPublicGauge_secondCountable (g : GaugeGroup) :
    SecondCountableTopology g.image := by
  letI : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  letI : SecondCountableTopology (UnitaryRepresentation g.n) := by
    change SecondCountableTopology
      (↥(Matrix.unitaryGroup (Fin (g.n+1)) ℂ : Set (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)))
    infer_instance
  change SecondCountableTopology (↥(g.image : Set (UnitaryRepresentation g.n)))
  infer_instance

/-- A finite product of the actual public insertions is measurable and
bounded at fixed N,p. Neither this bound nor its proof is uniform in N,p. -/
theorem wilsonPublicMoment_mark_regular {g : GaugeGroup}
    (C : WilsonFamily g) (hReg : WilsonRegularity C) (N p n : ℕ)
    (v : Fin n → C.Token) (x : Fin n → Site (C.period p * C.denominator N)) :
    Measurable (fun U => ∏ i, C.insertion N p (v i) (x i) U) ∧
      ∃ M : ℝ, ∀ U, ‖∏ i, C.insertion N p (v i) (x i) U‖ ≤ M := by
  let l := C.period p * C.denominator N
  letI : SecondCountableTopology g.image := transferPublicGauge_secondCountable g
  letI : Countable (Site l × Axis) := inferInstance
  letI : OpensMeasurableSpace (Configuration g l) := Pi.opensMeasurableSpace
  letI : CompactSpace (UnitaryRepresentation g.n) := transferPublicUnitary_compact g.n
  letI : CompactSpace g.image := isCompact_iff_compactSpace.mp g.imageClosed.isCompact
  letI : CompactSpace (Configuration g l) := inferInstance
  have hc : Continuous (fun U => ∏ i, C.insertion N p (v i) (x i) U) :=
    continuous_finsetProd _ (fun i _ => hReg.continuous N p (v i) (x i))
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨hc.measurable, M, fun U => hM U (Set.mem_univ _)⟩

/-- Exact formula for the PUBLIC finiteMoment, for all tokens and sites.
The arbitrary temporal mark has not been dropped. -/
theorem wilsonPublicFiniteMoment_eq_markedSpatial {g : GaugeGroup}
    (C : WilsonFamily g) (hReg : WilsonRegularity C) (N p n : ℕ)
    (hβ : 0 ≤ C.beta N p) (v : Fin n → C.Token)
    (x : Fin n → Site (C.period p * C.denominator N)) :
    let s := cubeSides (C.period p * C.denominator N)
    C.finiteMoment N p v x =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ A, transferPublicMarkedSpatialWeight C N p s
          (fun U => ∏ i, C.insertion N p (v i) (x i) U) A
          ∂transferAllSpatialPrior C s := by
  obtain ⟨hm,M,hM⟩ := wilsonPublicMoment_mark_regular C hReg N p n v x
  exact wilsonPublicIntegral_eq_markedSpatial C N p hβ _ hm M hM

/-- Preserve the exact public mesh factor and the separated test.
This is an identity at finite cutoff, not an interchange of limits. -/
theorem wilsonPublicSmear_eq_markedSpatial {g : GaugeGroup}
    (C : WilsonFamily g) (hReg : WilsonRegularity C) (N p n : ℕ)
    (hβ : 0 ≤ C.beta N p) (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n) :
    let s := cubeSides (C.period p * C.denominator N)
    C.smear N p v t =
      (C.mesh N : ℂ)^(4*n) * ∑ x : Fin n → Site (C.period p * C.denominator N),
        t (WithLp.toLp 2 fun i => C.place N p (x i)) *
        ((wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
          ∫ A, transferPublicMarkedSpatialWeight C N p s
            (fun U => ∏ i, C.insertion N p (v i) (x i) U) A
            ∂transferAllSpatialPrior C s) := by
  classical
  dsimp only
  unfold WilsonFamily.smear
  simp only [wilsonPublicFiniteMoment_eq_markedSpatial C hReg N p n hβ v]

/-! ## Temporal locality from the actual fixed stencil -/

/-- A token involves only the projected time levels of its original
integer site stencil. Agreement of both kinds of links on those levels
suffices, even on a periodic torus. The stencil is fixed for all N,p. -/
theorem wilsonPublicInsertion_timeLocal {g : GaugeGroup} (C : WilsonFamily g)
    (hReg : WilsonRegularity C) (v : C.Token) :
    ∃ stencil : Finset (Axis → ℤ), ∀ N p (x : Site (C.period p * C.denominator N)),
      let s := cubeSides (C.period p * C.denominator N)
      let times := stencil.image fun z =>
        (z timeAxis : ZMod (C.period p * C.denominator N).val) + x timeAxis
      ∀ (A A' : TransferAllSpatial g s) (H H' : TransferAllTemporal g s),
        (∀ k ∈ times, A k = A' k) →
        (∀ k ∈ times, H k = H' k) →
        C.insertion N p v x (transferAssemble A H) =
          C.insertion N p v x (transferAssemble A' H') := by
  classical
  obtain ⟨stencil,hstencil⟩ := hReg.localSupport v
  refine ⟨stencil,?_⟩
  intro N p x
  dsimp only
  intro A A' H H' hA hH
  apply hstencil N p x (transferAssemble A H) (transferAssemble A' H')
  intro e he _
  have ht : e.1 timeAxis ∈ stencil.image (fun z =>
      (z timeAxis : ZMod (C.period p * C.denominator N).val) + x timeAxis) := by
    obtain ⟨z,hz,heq⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨z,hz,congrFun heq timeAxis⟩
  rcases e with ⟨y,i⟩
  refine Fin.lastCases ?_ ?_ i
  · simp only [transferAssemble, Fin.lastCases_last, hH _ ht]
  · intro j
    simp only [transferAssemble, Fin.lastCases_castSucc, hA _ ht]

/-! ## Pointwise control of marked temporal integrals -/

/-- Generic norm domination for a bounded complex mark on a nonnegative
integrable real weight, with no reliance on positivity of the mark. -/
theorem transferMarkedIntegral_norm_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (w : X → ℝ) (F : X → ℂ) (M : ℝ)
    (hi : Integrable w μ) (hw : ∀ x, 0 ≤ w x) (hM : ∀ x, ‖F x‖ ≤ M) :
    ‖∫ x, F x * (w x : ℂ) ∂μ‖ ≤ M * ∫ x, w x ∂μ := by
  calc
    _ ≤ ∫ x, M * w x ∂μ := by
      apply norm_integral_le_of_norm_le (hi.const_mul M)
      filter_upwards with x
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x)]
      exact mul_le_mul_of_nonneg_right (hM x) (hw x)
    _ = _ := integral_const_mul _ _

/-- The whole marked temporal integral is dominated by the actual
unmarked cyclic product of kernels at fixed spatial configuration. -/
theorem transferPublicMarkedSpatialWeight_norm_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (F : RectangularConfiguration g s → ℂ) (M : ℝ)
    (hM : ∀ U, ‖F U‖ ≤ M) (A : TransferAllSpatial g s) :
    ‖transferPublicMarkedSpatialWeight C N p s F A‖ ≤ M *
      ∏ t : TransferTimeIndex s, wilsonOneStepKernel C N p s (A t) (A (t+1)) := by
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  letI : SigmaFinite (transferTemporalPrior C s) := IsFiniteMeasure.toSigmaFinite _
  have hi : Integrable (fun H : TransferAllTemporal g s =>
      transferPublicRawProduct C N p s (A,H)) (transferAllTemporalPrior C s) := by
    unfold transferPublicRawProduct transferAllTemporalPrior
    exact Integrable.fintype_prod_dep (fun t => wilsonOneStepRawWeight_integrable C N p s (A t) (A (t+1)))
  have hn (H : TransferAllTemporal g s) : 0 ≤ transferPublicRawProduct C N p s (A,H) := by
    unfold transferPublicRawProduct
    exact Finset.prod_nonneg (fun t _ => (Real.exp_pos _).le.trans
      (wilsonOneStepRawWeight_bounds (C.beta N p) (A t) (A (t+1)) (H t)).1)
  unfold transferPublicMarkedSpatialWeight
  calc
    _ ≤ M * ∫ H : TransferAllTemporal g s, transferPublicRawProduct C N p s (A,H)
        ∂transferAllTemporalPrior C s :=
      transferMarkedIntegral_norm_le _ _ _ M hi hn (fun H => hM (transferAssemble A H))
    _ = _ := by
      unfold transferPublicRawProduct
      rw [transferRawTemporalIntegral_eq_kernelProduct]

/-- A single, arbitrarily marked step. If the mark is 1, this is the
original kernel of Stage 8, now viewed as complex valued. -/
def wilsonMarkedStepKernel {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ)
    (s : RectangularSides) (A B : TransferSpatialLinks g s)
    (F : TransferTemporalLinks g s → ℂ) : ℂ :=
  ∫ H, F H * (wilsonOneStepRawWeight (C.beta N p) A B H : ℂ)
    ∂transferTemporalPrior C s

theorem wilsonMarkedStepKernel_one {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s) :
    wilsonMarkedStepKernel C N p s A B (fun _ => 1) =
      (wilsonOneStepKernel C N p s A B : ℂ) := by
  unfold wilsonMarkedStepKernel
  rw [wilsonOneStepKernel_eq_rawIntegral, ← integral_complex_ofReal]
  simp only [one_mul]

theorem wilsonMarkedStepKernel_norm_le {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (A B : TransferSpatialLinks g s)
    (F : TransferTemporalLinks g s → ℂ) (M : ℝ) (hM : ∀ H, ‖F H‖ ≤ M) :
    ‖wilsonMarkedStepKernel C N p s A B F‖ ≤ M * wilsonOneStepKernel C N p s A B := by
  unfold wilsonMarkedStepKernel
  rw [wilsonOneStepKernel_eq_rawIntegral]
  exact transferMarkedIntegral_norm_le _ _ _ M
    (wilsonOneStepRawWeight_integrable C N p s A B)
    (fun H => (Real.exp_pos _).le.trans (wilsonOneStepRawWeight_bounds (C.beta N p) A B H).1) hM

/-- When a mark factors over individual temporal layers (with the full
spatial configuration held fixed), the actual marked weight factors
into the corresponding marked kernels. No such factorization of general
public marks is assumed: coupled marks use the earlier general formula. -/
theorem transferPublicMarkedSpatialWeight_factor {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (F : RectangularConfiguration g s → ℂ) (A : TransferAllSpatial g s)
    (marks : TransferTimeIndex s → TransferTemporalLinks g s → ℂ)
    (hF : ∀ H : TransferAllTemporal g s,
      F (transferAssemble A H) = ∏ t : TransferTimeIndex s, marks t (H t)) :
    transferPublicMarkedSpatialWeight C N p s F A =
      ∏ t : TransferTimeIndex s, wilsonMarkedStepKernel C N p s (A t) (A (t+1)) (marks t) := by
  classical
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  letI : IsFiniteMeasure (transferTemporalPrior C s) := inferInstance
  letI : SigmaFinite (transferTemporalPrior C s) := IsFiniteMeasure.toSigmaFinite _
  unfold transferPublicMarkedSpatialWeight
  calc
    _ = ∫ H : TransferAllTemporal g s, ∏ t : TransferTimeIndex s,
        marks t (H t) * (wilsonOneStepRawWeight (C.beta N p) (A t) (A (t+1)) (H t) : ℂ)
        ∂transferAllTemporalPrior C s := by
      apply integral_congr_ae
      filter_upwards with H
      rw [hF H, transferPublicRawProduct, Complex.ofReal_prod, Finset.prod_mul_distrib]
    _ = _ := by
      unfold transferAllTemporalPrior wilsonMarkedStepKernel
      exact integral_fintype_prod_eq_prod
        (μ := fun _ : TransferTimeIndex s => transferTemporalPrior C s)
        (fun t H => marks t H * (wilsonOneStepRawWeight (C.beta N p) (A t) (A (t+1)) H : ℂ))

end YangMills

#print axioms YangMills.transferPublicRawProduct
#print axioms YangMills.wilsonPublicIntegral_eq_layerRaw
#print axioms YangMills.transferPublicMarkedSpatialWeight
#print axioms YangMills.transferPublicLayerMarked_integrable
#print axioms YangMills.wilsonPublicIntegral_eq_markedSpatial
#print axioms YangMills.wilsonPublicMoment_mark_regular
#print axioms YangMills.wilsonPublicFiniteMoment_eq_markedSpatial
#print axioms YangMills.wilsonPublicSmear_eq_markedSpatial
#print axioms YangMills.wilsonPublicInsertion_timeLocal
#print axioms YangMills.transferMarkedIntegral_norm_le
#print axioms YangMills.transferPublicMarkedSpatialWeight_norm_le
#print axioms YangMills.wilsonMarkedStepKernel
#print axioms YangMills.wilsonMarkedStepKernel_one
#print axioms YangMills.wilsonMarkedStepKernel_norm_le
#print axioms YangMills.transferPublicMarkedSpatialWeight_factor
