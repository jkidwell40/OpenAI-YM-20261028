import WilsonContinuumPublicMoments

/-!
# Stage 9G — Coupled marked open Wilson blocks

Fix 1: typed endpoint functions and explicit real-to-complex integral lift.
Candidate after verified Stage 9F (831e55344e6007006d90939b2cea5de79de52ef7;
511 axiom reports). A block with n internal spatial slices has n+1
temporal layers. Keep the arbitrary joint complex mark on ALL these
variables and the two endpoints. The unmarked open-block kernel is
the actual Wilson power kernel. Domination is relative to that kernel,
not an extensive exponential bound on the original normalization.
The marked kernel defines an actual complex L2 operator.

These statements are at finite cutoff. They do not yet identify a
reflected public periodic moment with the inserted operator trace, or
give a uniform bound on renormalized marks, a selected-phase limit,
or the weak-coupling seed.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped BigOperators Topology ENNReal InnerProductSpace Matrix.Norms.Frobenius

/-! ## Open block geometry and the exact raw weights -/

/-- n internal spatial vertices, n+1 temporal layers, two fixed endpoints. -/
abbrev TransferOpenBlockData (X Y : Type*) (n : ℕ) :=
  (X × X) × ((Fin n → X) × (Fin (n+1) → Y))

def transferOpenBlockEdge {X : Type*} (n : ℕ) (A B : X) (v : Fin n → X)
    (i : Fin (n+1)) : X × X :=
  (Fin.cases A v i,
    Fin.lastCases B (fun j : Fin n => Fin.cases A v j.succ) i)

theorem transferOpenBlock_product_eq_path {X : Type*}
    (K : X × X → ℝ) (n : ℕ) (A B : X) (v : Fin n → X) :
    (∏ i : Fin (n+1), K (transferOpenBlockEdge n A B v i)) =
      transferFinitePathWeight K n A B v := by
  rw [Fin.prod_univ_castSucc]
  let w : Fin (n+1) → X := Fin.cases A v
  have h := (transferFinitePathWeight_eq_edges K n w B).symm
  simp only [transferOpenBlockEdge, Fin.lastCases_castSucc, Fin.lastCases_last]
  simpa only [w, Fin.cases_zero, Fin.cases_succ] using h

private theorem transferOpenBlock_edge_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun q : TransferOpenBlockData X Y n =>
      transferOpenBlockEdge n q.1.1 q.1.2 q.2.1 i) := by
  let leftEnd : Fin (n+1) → TransferOpenBlockData X Y n → X :=
    fun k q => Fin.cases q.1.1 q.2.1 k
  let rightEnd : Fin (n+1) → TransferOpenBlockData X Y n → X :=
    fun k q => Fin.lastCases q.1.2 (fun j : Fin n => leftEnd j.succ q) k
  have hleft : ∀ k : Fin (n+1), Measurable (leftEnd k) := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simpa only [leftEnd, Fin.cases_zero] using
        (show Measurable (fun q : TransferOpenBlockData X Y n => q.1.1) from
          measurable_fst.comp measurable_fst)
    · intro j
      simpa only [leftEnd, Fin.cases_succ] using
        (show Measurable (fun q : TransferOpenBlockData X Y n => q.2.1 j) from
          (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have hright : ∀ k : Fin (n+1), Measurable (rightEnd k) := by
    intro k
    refine Fin.lastCases ?_ ?_ k
    · simpa only [rightEnd, Fin.lastCases_last] using
        (show Measurable (fun q : TransferOpenBlockData X Y n => q.1.2) from
          measurable_snd.comp measurable_fst)
    · intro j
      simpa only [rightEnd, Fin.lastCases_castSucc] using hleft j.succ
  change Measurable (fun q : TransferOpenBlockData X Y n => (leftEnd i q, rightEnd i q))
  exact (hleft i).prodMk (hright i)

/-- The unintegrated product uses every original intervening temporal layer. -/
def transferOpenBlockRaw {X Y : Type*} (W : (X × X) × Y → ℝ)
    (n : ℕ) (q : TransferOpenBlockData X Y n) : ℝ :=
  ∏ i : Fin (n+1), W (transferOpenBlockEdge n q.1.1 q.1.2 q.2.1 i, q.2.2 i)

theorem transferOpenBlockRaw_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (W : (X × X) × Y → ℝ)
    (hW : Measurable W) (n : ℕ) :
    Measurable (transferOpenBlockRaw W n) := by
  classical
  unfold transferOpenBlockRaw
  exact Finset.measurable_prod _ (fun i _ => hW.comp
    ((transferOpenBlock_edge_measurable (X := X) (Y := Y) n i).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))))

theorem transferOpenBlockRaw_nonneg {X Y : Type*} (W : (X × X) × Y → ℝ)
    (hW : ∀ z, 0 ≤ W z) (n : ℕ) (q : TransferOpenBlockData X Y n) :
    0 ≤ transferOpenBlockRaw W n q := by
  unfold transferOpenBlockRaw
  exact Finset.prod_nonneg (fun i _ => hW _)

theorem transferOpenBlockRaw_norm_le {X Y : Type*} (W : (X × X) × Y → ℝ)
    (b : ℝ) (hW : ∀ z, 0 ≤ W z) (hb : ∀ z, W z ≤ b)
    (n : ℕ) (q : TransferOpenBlockData X Y n) :
    ‖transferOpenBlockRaw W n q‖ ≤ b^(n+1) := by
  classical
  rw [Real.norm_of_nonneg (transferOpenBlockRaw_nonneg W hW n q)]
  unfold transferOpenBlockRaw
  calc
    _ ≤ ∏ _i : Fin (n+1), b := Finset.prod_le_prod
      (fun i _ => hW _) (fun i _ => hb _)
    _ = _ := by simp

/-- Integrate over internal spatial variables and ALL temporal variables.
The mark is a single arbitrary function of the whole block, not a product
of single-step observables. -/
def transferOpenMarkedBlockKernel {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (W : (X × X) × Y → ℝ)
    (n : ℕ) (F : TransferOpenBlockData X Y n → ℂ) (q : X × X) : ℂ :=
  ∫ z : (Fin n → X) × (Fin (n+1) → Y),
    F (q,z) * (transferOpenBlockRaw W n (q,z) : ℂ)
      ∂((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν)))

/-- Joint measurability includes both endpoints and the coupled mark. -/
theorem transferOpenMarkedBlockKernel_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : (X × X) × Y → ℝ) (hW : Measurable W)
    (n : ℕ) (F : TransferOpenBlockData X Y n → ℂ) (hF : Measurable F) :
    Measurable (transferOpenMarkedBlockKernel μ ν W n F) := by
  let ρ := (Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν))
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  letI : IsFiniteMeasure ρ := inferInstance
  letI : SFinite ρ := inferInstance
  have hm : Measurable (fun q : TransferOpenBlockData X Y n =>
      F q * (transferOpenBlockRaw W n q : ℂ)) :=
    hF.mul (Complex.continuous_ofReal.measurable.comp
      (transferOpenBlockRaw_measurable W hW n))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable

private theorem transferOpenBlockRaw_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : (X × X) × Y → ℝ) (hW : Measurable W)
    (b : ℝ) (hW0 : ∀ z, 0 ≤ W z) (hWb : ∀ z, W z ≤ b)
    (n : ℕ) (q : X × X) :
    Integrable (fun z : (Fin n → X) × (Fin (n+1) → Y) =>
      transferOpenBlockRaw W n (q,z))
      ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν))) := by
  let ρ := (Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν))
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  refine (integrable_const (μ := ρ) (b^(n+1))).mono'
    ((transferOpenBlockRaw_measurable W hW n).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun z =>
    transferOpenBlockRaw_norm_le W b hW0 hWb n (q,z))

/-- The unmarked raw open block actually integrates to the chain of its
temporally integrated kernel. Fubini and independent temporal Haar
coordinates are used only for the UNMARKED weight. -/
theorem transferOpenBlockRaw_integral_eq_chain {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : (X × X) × Y → ℝ) (hW : Measurable W)
    (b : ℝ) (hb : 0 ≤ b) (hW0 : ∀ z, 0 ≤ W z) (hWb : ∀ z, W z ≤ b)
    (K : X × X → ℝ) (hK : Measurable K) (hKb : ∀ q, ‖K q‖ ≤ b)
    (hEq : ∀ q, K q = ∫ h, W (q,h) ∂ν)
    (n : ℕ) (q : X × X) :
    (∫ z : (Fin n → X) × (Fin (n+1) → Y),
        transferOpenBlockRaw W n (q,z)
        ∂((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν)))) =
      transferKernelChain μ K n q := by
  let σ := Measure.pi (fun _ : Fin n => μ)
  let τ := Measure.pi (fun _ : Fin (n+1) => ν)
  letI : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  letI : IsProbabilityMeasure τ := by dsimp [τ]; infer_instance
  letI : IsFiniteMeasure σ := inferInstance
  letI : IsFiniteMeasure τ := inferInstance
  letI : SFinite σ := inferInstance
  letI : SFinite τ := inferInstance
  letI : IsFiniteMeasure ν := inferInstance
  letI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let G : (Fin n → X) × (Fin (n+1) → Y) → ℝ :=
    fun z => transferOpenBlockRaw W n (q,z)
  have hi : Integrable G (σ.prod τ) :=
    transferOpenBlockRaw_integrable μ ν W hW b hW0 hWb n q
  calc
    _ = ∫ v : Fin n → X, ∫ H : Fin (n+1) → Y, G (v,H) ∂τ ∂σ :=
      integral_prod G hi
    _ = ∫ v : Fin n → X, transferFinitePathWeight K n q.1 q.2 v ∂σ := by
      apply integral_congr_ae
      filter_upwards with v
      unfold G transferOpenBlockRaw
      change (∫ H : Fin (n+1) → Y,
        ∏ i : Fin (n+1), W (transferOpenBlockEdge n q.1 q.2 v i, H i) ∂τ) = _
      dsimp only [τ]
      rw [integral_fintype_prod_eq_prod
        (μ := fun _ : Fin (n+1) => ν)
        (fun i h => W (transferOpenBlockEdge n q.1 q.2 v i,h))]
      have he : (∏ i : Fin (n+1), ∫ h,
          W (transferOpenBlockEdge n q.1 q.2 v i,h) ∂ν) =
          ∏ i : Fin (n+1), K (transferOpenBlockEdge n q.1 q.2 v i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact (hEq _).symm
      rw [he, transferOpenBlock_product_eq_path]
    _ = _ := transferFinitePathWeight_integral_eq_chain μ K hK b hb hKb n q.1 q.2

/-- Domination by the corresponding unmarked power kernel, with a single
factor equal to the amplitude bound of the whole coupled mark. -/
theorem transferOpenMarkedBlockKernel_norm_le {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : (X × X) × Y → ℝ) (hW : Measurable W)
    (b : ℝ) (hb : 0 ≤ b) (hW0 : ∀ z, 0 ≤ W z) (hWb : ∀ z, W z ≤ b)
    (K : X × X → ℝ) (hK : Measurable K) (hKb : ∀ q, ‖K q‖ ≤ b)
    (hEq : ∀ q, K q = ∫ h, W (q,h) ∂ν)
    (n : ℕ) (F : TransferOpenBlockData X Y n → ℂ) (M : ℝ)
    (hM : ∀ z, ‖F z‖ ≤ M) (q : X × X) :
    ‖transferOpenMarkedBlockKernel μ ν W n F q‖ ≤ M * transferKernelChain μ K n q := by
  unfold transferOpenMarkedBlockKernel
  calc
    _ ≤ M * ∫ z : (Fin n → X) × (Fin (n+1) → Y),
        transferOpenBlockRaw W n (q,z)
        ∂((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin (n+1) => ν))) :=
      transferMarkedIntegral_norm_le _ _ _ M
        (transferOpenBlockRaw_integrable μ ν W hW b hW0 hWb n q)
        (fun z => transferOpenBlockRaw_nonneg W hW0 n (q,z))
        (fun z => hM (q,z))
    _ = _ := by rw [transferOpenBlockRaw_integral_eq_chain μ ν W hW b hb hW0 hWb K hK hKb hEq n q]

/-! ## Specialize to the original raw Wilson weight -/

private theorem transferBlockGauge_secondCountable (g : GaugeGroup) :
    SecondCountableTopology g.image := by
  letI : SecondCountableTopology (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n+1) → Fin (g.n+1) → ℂ))
  letI : SecondCountableTopology (UnitaryRepresentation g.n) := by
    change SecondCountableTopology
      (↥(Matrix.unitaryGroup (Fin (g.n+1)) ℂ : Set (Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)))
    infer_instance
  change SecondCountableTopology (↥(g.image : Set (UnitaryRepresentation g.n)))
  infer_instance

/-- Joint measurability of the original raw weight in both spatial
endpoints AND the whole temporal-link layer. -/
theorem wilsonOpenBlockRawStep_measurable {g : GaugeGroup}
    (β : ℝ) (s : RectangularSides) :
    Measurable (fun q : (TransferSpatialLinks g s × TransferSpatialLinks g s) ×
      TransferTemporalLinks g s => wilsonOneStepRawWeight β q.1.1 q.1.2 q.2) := by
  letI : SecondCountableTopology g.image := transferBlockGauge_secondCountable g
  letI : SecondCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : SecondCountableTopology (TransferTemporalLinks g s) := inferInstance
  letI : Countable (TransferSpatialSite s × SpaceAxis) := inferInstance
  letI : Countable (TransferSpatialSite s) := inferInstance
  letI : OpensMeasurableSpace (TransferSpatialLinks g s) := Pi.opensMeasurableSpace
  letI : OpensMeasurableSpace (TransferTemporalLinks g s) := Pi.opensMeasurableSpace
  let Q := (TransferSpatialLinks g s × TransferSpatialLinks g s) × TransferTemporalLinks g s
  have hcost : Continuous (fun u : g.image =>
      1 - u.val.val.trace.re / ((g.n + 1 : ℕ) : ℝ)) := by
    have hv : Continuous (fun u : g.image => u.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact continuous_const.sub ((Complex.continuous_re.comp hv.matrix_trace).div_const _)
  have hE : Continuous (fun q : Q => transferElectricEnergy q.1.1 q.1.2 q.2) := by
    classical
    unfold transferElectricEnergy
    refine continuous_finsetSum _ (fun i _ => ?_)
    have hp : Continuous (fun q : Q =>
        transferTemporalPlaquette q.1.1 q.1.2 q.2 i.1 i.2) := by
      unfold transferTemporalPlaquette
      dsimp only [Q]
      fun_prop
    exact hcost.comp hp
  have hA : Continuous (fun q : Q => transferMagneticEnergy q.1.1) :=
    transferMagneticEnergy_continuous.comp (continuous_fst.comp continuous_fst)
  have hB : Continuous (fun q : Q => transferMagneticEnergy q.1.2) :=
    transferMagneticEnergy_continuous.comp (continuous_snd.comp continuous_fst)
  have hc : Continuous (fun q : Q => wilsonOneStepRawWeight β q.1.1 q.1.2 q.2) := by
    unfold wilsonOneStepRawWeight
    exact Real.continuous_exp.comp
      ((continuous_const.mul (hA.add hB)).sub (continuous_const.mul hE))
  exact hc.measurable

abbrev WilsonOpenBlockData (g : GaugeGroup) (s : RectangularSides) (n : ℕ) :=
  TransferOpenBlockData (TransferSpatialLinks g s) (TransferTemporalLinks g s) n

/-- The exact Wilson block with a mark coupled over any number of time layers. -/
def wilsonOpenMarkedBlockKernel {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ) (F : WilsonOpenBlockData g s n → ℂ) :
    TransferSpatialLinks g s × TransferSpatialLinks g s → ℂ :=
  transferOpenMarkedBlockKernel (transferSpatialPrior C s) (transferTemporalPrior C s)
    (fun q => wilsonOneStepRawWeight (C.beta N p) q.1.1 q.1.2 q.2) n F

theorem wilsonOpenMarkedBlockKernel_measurable {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (hF : Measurable F) :
    Measurable (wilsonOpenMarkedBlockKernel C N p s n F) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  exact transferOpenMarkedBlockKernel_measurable _ _ _
    (wilsonOpenBlockRawStep_measurable (C.beta N p) s) n F hF

theorem wilsonOpenMarkedBlockKernel_norm_le {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (M : ℝ) (hM : ∀ z, ‖F z‖ ≤ M)
    (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
    ‖wilsonOpenMarkedBlockKernel C N p s n F q‖ ≤
      M * wilsonTransferKernelChain C N p s n q := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  let b := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
  exact transferOpenMarkedBlockKernel_norm_le _ _ _
    (wilsonOpenBlockRawStep_measurable (C.beta N p) s)
    b (Real.exp_pos _).le
    (fun z => (Real.exp_pos _).le.trans
      (wilsonOneStepRawWeight_bounds (C.beta N p) z.1.1 z.1.2 z.2).1)
    (fun z => (wilsonOneStepRawWeight_bounds (C.beta N p) z.1.1 z.1.2 z.2).2)
    (fun r => wilsonOneStepKernel C N p s r.1 r.2)
    (wilsonOneStepKernel_measurable C N p s)
    (by
      intro r
      rw [Real.norm_of_nonneg (wilsonOneStepKernel_pos C N p s r.1 r.2).le]
      exact (wilsonOneStepKernel_bounds C N p s r.1 r.2).2)
    (fun r => wilsonOneStepKernel_eq_rawIntegral C N p s r.1 r.2) n F M hM q

/-- With the mark one, the complex block kernel is exactly the original
real chain kernel, not merely bounded by it. -/
theorem wilsonOpenMarkedBlockKernel_one {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
    wilsonOpenMarkedBlockKernel C N p s n (fun _ => 1) q =
      (wilsonTransferKernelChain C N p s n q : ℂ) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  let b := Real.exp (|C.beta N p| * transferKernelEnergyBound s)
  have he := transferOpenBlockRaw_integral_eq_chain
    (transferSpatialPrior C s) (transferTemporalPrior C s)
    (fun z => wilsonOneStepRawWeight (C.beta N p) z.1.1 z.1.2 z.2)
    (wilsonOpenBlockRawStep_measurable (C.beta N p) s) b (Real.exp_pos _).le
    (fun z => (Real.exp_pos _).le.trans
      (wilsonOneStepRawWeight_bounds (C.beta N p) z.1.1 z.1.2 z.2).1)
    (fun z => (wilsonOneStepRawWeight_bounds (C.beta N p) z.1.1 z.1.2 z.2).2)
    (fun r => wilsonOneStepKernel C N p s r.1 r.2)
    (wilsonOneStepKernel_measurable C N p s)
    (by
      intro r
      rw [Real.norm_of_nonneg (wilsonOneStepKernel_pos C N p s r.1 r.2).le]
      exact (wilsonOneStepKernel_bounds C N p s r.1 r.2).2)
    (fun r => wilsonOneStepKernel_eq_rawIntegral C N p s r.1 r.2) n q
  unfold wilsonOpenMarkedBlockKernel transferOpenMarkedBlockKernel
  simp only [one_mul, integral_complex_ofReal]
  exact congrArg (fun r : ℝ => (r : ℂ)) he

/-! ## The actual bounded complex integral operator -/
private structure TransferBlockBoundedComplexKernel (X : Type*) [MeasurableSpace X] where
  eval : X × X → ℂ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  measurable_eval : Measurable eval
  norm_le_bound : ∀ q, ‖eval q‖ ≤ bound

section BoundedComplexBlockKernel

variable {X : Type*} [MeasurableSpace X]

variable (μ : Measure X) [hμ : IsProbabilityMeasure μ]
include hμ

/-- On a probability space, L² embeds in L¹ with norm at most one. -/
private theorem transferBlockL2_integral_norm_le (f : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have h1 : MemLp (fun x => f x) 1 μ :=
    (Lp.memLp f).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let f1 : Lp ℂ 1 μ := h1.toLp (fun x => f x)
  calc
    (∫ x, ‖f x‖ ∂μ) = ∫ x, ‖f1 x‖ ∂μ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp h1] with x hx
      change f1 x = f x at hx
      rw [hx]
    _ = ‖f1‖ := (L1.norm_eq_integral_norm f1).symm
    _ = (eLpNorm (fun x => f x) 1 μ).toReal := Lp.norm_toLp _ h1
    _ ≤ ‖f‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_mono (ne_of_lt (Lp.memLp f).2)
        (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          (Lp.aestronglyMeasurable f))

/-- The pointwise formula applied to Mathlib's chosen measurable L² representative. -/
private def transferBlockKernelApply (K : TransferBlockBoundedComplexKernel X) (f : Lp ℂ 2 μ)
    (x : X) : ℂ :=
  ∫ y, K.eval (x, y) * f y ∂μ

private theorem transferBlockKernelSection_integrable (K : TransferBlockBoundedComplexKernel X)
    (f : Lp ℂ 2 μ) (x : X) :
    Integrable (fun y => K.eval (x, y) * f y) μ := by
  have hf : Integrable (fun y => f y) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hk : Measurable (fun y : X => K.eval (x, y)) :=
    (K.measurable_eval).comp (measurable_const.prodMk measurable_id)
  refine (hf.norm.const_mul K.bound).mono'
    (hk.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (K.norm_le_bound (x, y))
    (norm_nonneg _)

private theorem transferBlockKernelApply_stronglyMeasurable (K : TransferBlockBoundedComplexKernel X)
    (f : Lp ℂ 2 μ) : StronglyMeasurable (transferBlockKernelApply μ K f) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  have hm : Measurable (fun q : X × X => K.eval q * f q.2) :=
    (K.measurable_eval).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'

private theorem transferBlockKernelApply_bound (K : TransferBlockBoundedComplexKernel X)
    (f : Lp ℂ 2 μ) (x : X) : ‖transferBlockKernelApply μ K f x‖ ≤ K.bound * ‖f‖ := by
  have hf : Integrable (fun y => f y) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  unfold transferBlockKernelApply
  calc
    _ ≤ ∫ y, K.bound * ‖f y‖ ∂μ := by
      apply norm_integral_le_of_norm_le (hf.norm.const_mul K.bound)
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_le_bound (x, y))
        (norm_nonneg _)
    _ = K.bound * (∫ y, ‖f y‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (transferBlockL2_integral_norm_le μ f) K.bound_nonneg

private theorem transferBlockKernelApply_memLp (K : TransferBlockBoundedComplexKernel X)
    (f : Lp ℂ 2 μ) : MemLp (transferBlockKernelApply μ K f) 2 μ := by
  refine (memLp_const (μ := μ) (p := (2 : ℝ≥0∞)) (K.bound * ‖f‖)).mono'
    (transferBlockKernelApply_stronglyMeasurable μ K f).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (transferBlockKernelApply_bound μ K f)

/-- Take the equivalence class of the integral, not a pointwise function space. -/
private def transferBlockKernelLp (K : TransferBlockBoundedComplexKernel X) (f : Lp ℂ 2 μ) :
    Lp ℂ 2 μ :=
  (transferBlockKernelApply_memLp μ K f).toLp (transferBlockKernelApply μ K f)

private theorem transferBlockKernelLp_ae (K : TransferBlockBoundedComplexKernel X) (f : Lp ℂ 2 μ) :
    ⇑(transferBlockKernelLp μ K f) =ᵐ[μ] transferBlockKernelApply μ K f :=
  MemLp.coeFn_toLp (transferBlockKernelApply_memLp μ K f)

private theorem transferBlockKernelLp_bound (K : TransferBlockBoundedComplexKernel X)
    (f : Lp ℂ 2 μ) : ‖transferBlockKernelLp μ K f‖ ≤ K.bound * ‖f‖ := by
  have h : ∀ᵐ x ∂μ, ‖transferBlockKernelLp μ K f x‖ ≤ K.bound * ‖f‖ := by
    filter_upwards [transferBlockKernelLp_ae μ K f] with x hx
    rw [hx]
    exact transferBlockKernelApply_bound μ K f x
  have hn := Lp.norm_le_of_ae_bound (f := transferBlockKernelLp μ K f)
    (mul_nonneg K.bound_nonneg (norm_nonneg f)) h
  simpa [measureUnivNNReal, measure_univ] using hn

/-! Linearity is checked on equivalence classes using a.e. addition and
scalar-multiplication of their representatives. -/

private theorem transferBlockKernelApply_add (K : TransferBlockBoundedComplexKernel X)
    (f g : Lp ℂ 2 μ) (x : X) :
    transferBlockKernelApply μ K (f + g) x =
      transferBlockKernelApply μ K f x + transferBlockKernelApply μ K g x := by
  unfold transferBlockKernelApply
  calc
    _ = ∫ y, K.eval (x, y) * f y + K.eval (x, y) * g y ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add f g] with y hy
      change (f + g) y = f y + g y at hy
      rw [hy, mul_add]
    _ = _ := integral_add (transferBlockKernelSection_integrable μ K f x)
      (transferBlockKernelSection_integrable μ K g x)

private theorem transferBlockKernelApply_smul (K : TransferBlockBoundedComplexKernel X)
    (c : ℂ) (f : Lp ℂ 2 μ) (x : X) :
    transferBlockKernelApply μ K (c • f) x = c * transferBlockKernelApply μ K f x := by
  unfold transferBlockKernelApply
  calc
    _ = ∫ y, c * (K.eval (x, y) * f y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f] with y hy
      change (c • f) y = c * f y at hy
      rw [hy]
      ring
    _ = _ := integral_const_mul _ _

private def transferBlockKernelLinear (K : TransferBlockBoundedComplexKernel X) :
    Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := transferBlockKernelLp μ K
  map_add' f g := by
    apply Lp.ext
    filter_upwards [transferBlockKernelLp_ae μ K (f + g),
      Lp.coeFn_add (transferBlockKernelLp μ K f) (transferBlockKernelLp μ K g),
      transferBlockKernelLp_ae μ K f, transferBlockKernelLp_ae μ K g] with x hfg hadd hf hg
    change (transferBlockKernelLp μ K (f + g)) x =
      (transferBlockKernelLp μ K f + transferBlockKernelLp μ K g) x
    change (transferBlockKernelLp μ K f + transferBlockKernelLp μ K g) x =
      transferBlockKernelLp μ K f x + transferBlockKernelLp μ K g x at hadd
    rw [hfg, hadd, hf, hg]
    exact transferBlockKernelApply_add μ K f g x
  map_smul' c f := by
    change transferBlockKernelLp μ K (c • f) = c • transferBlockKernelLp μ K f
    apply Lp.ext
    filter_upwards [transferBlockKernelLp_ae μ K (c • f),
      Lp.coeFn_smul c (transferBlockKernelLp μ K f),
      transferBlockKernelLp_ae μ K f] with x hcf hsmul hf
    change (transferBlockKernelLp μ K (c • f)) x = (c • transferBlockKernelLp μ K f) x
    change (c • transferBlockKernelLp μ K f) x = c * transferBlockKernelLp μ K f x at hsmul
    rw [hcf, hsmul, hf]
    exact transferBlockKernelApply_smul μ K c f x

private def transferBlockKernelOperator (K : TransferBlockBoundedComplexKernel X) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (transferBlockKernelLinear μ K).mkContinuous K.bound (transferBlockKernelLp_bound μ K)

private theorem transferBlockKernelOperator_ae (K : TransferBlockBoundedComplexKernel X)
    (f : Lp ℂ 2 μ) :
    ⇑(transferBlockKernelOperator μ K f) =ᵐ[μ] transferBlockKernelApply μ K f :=
  transferBlockKernelLp_ae μ K f

private theorem transferBlockKernelOperator_norm_le (K : TransferBlockBoundedComplexKernel X) :
    ‖transferBlockKernelOperator μ K‖ ≤ K.bound :=
  (transferBlockKernelOperator μ K).opNorm_le_bound K.bound_nonneg
    (transferBlockKernelLp_bound μ K)


end BoundedComplexBlockKernel

private def wilsonOpenBlockBoundedKernel {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, ‖F z‖ ≤ M) :
    TransferBlockBoundedComplexKernel (TransferSpatialLinks g s) where
  eval := wilsonOpenMarkedBlockKernel C N p s n F
  bound := M * (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(n+1)
  bound_nonneg := mul_nonneg hM0 (pow_nonneg (Real.exp_pos _).le _)
  measurable_eval := wilsonOpenMarkedBlockKernel_measurable C N p s n F hF
  norm_le_bound q := by
    apply (wilsonOpenMarkedBlockKernel_norm_le C N p s n F M hM q).trans
    apply mul_le_mul_of_nonneg_left _ hM0
    have h := wilsonTransferKernelChain_norm_le C N p s n q
    rwa [Real.norm_of_nonneg (wilsonTransferKernelChain_nonneg C N p s n q)] at h

/-- L2 realization for an arbitrary bounded measurable coupled mark. -/
def wilsonOpenMarkedBlockOperator {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, ‖F z‖ ≤ M) :
    WilsonTransferL2 C s →L[ℂ] WilsonTransferL2 C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferBlockKernelOperator (transferSpatialPrior C s)
    (wilsonOpenBlockBoundedKernel C N p s n F hF M hM0 hM)

theorem wilsonOpenMarkedBlockOperator_apply_ae {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, ‖F z‖ ≤ M)
    (f : WilsonTransferL2 C s) :
    ∀ᵐ A ∂transferSpatialPrior C s,
      (wilsonOpenMarkedBlockOperator C N p s n F hF M hM0 hM f) A =
        ∫ B : TransferSpatialLinks g s, wilsonOpenMarkedBlockKernel C N p s n F (A,B) * f B
          ∂transferSpatialPrior C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  exact transferBlockKernelOperator_ae (transferSpatialPrior C s)
    (wilsonOpenBlockBoundedKernel C N p s n F hF M hM0 hM) f

/-- The key relative operator bound. In particular one does not need the
extensive absolute bound on the kernel to estimate the operator norm.
Take the L2 class of the absolute value of f and dominate by the actual
positive-valued power kernel. No PSD condition on the marked operator
is asserted. -/
theorem wilsonOpenMarkedBlockOperator_relative_norm_le {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ)
    (F : WilsonOpenBlockData g s n → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ z, ‖F z‖ ≤ M) :
    ‖wilsonOpenMarkedBlockOperator C N p s n F hF M hM0 hM‖ ≤
      M * ‖(wilsonTransferOperator C N p s)^(n+1)‖ := by
  let μ := transferSpatialPrior C s
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure μ := inferInstance
  let L := wilsonOpenMarkedBlockOperator C N p s n F hF M hM0 hM
  let T := (wilsonTransferOperator C N p s)^(n+1)
  let K := wilsonTransferKernelChain C N p s n
  let b := (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(n+1)
  change ‖L‖ ≤ M * ‖T‖
  apply L.opNorm_le_bound (mul_nonneg hM0 (norm_nonneg T))
  intro f
  let u : TransferSpatialLinks g s → ℂ := fun x => Complex.ofReal ‖f x‖
  have humeas : AEStronglyMeasurable u μ :=
    (Complex.continuous_ofReal.measurable.comp
      (Lp.stronglyMeasurable f).measurable.norm).aestronglyMeasurable
  have hunorm : ∀ᵐ x ∂μ, ‖f x‖ = ‖u x‖ := by
    filter_upwards with x
    change ‖f x‖ = ‖Complex.ofReal ‖f x‖‖
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (f x))]
  have hu : MemLp u 2 μ :=
    (Lp.memLp f).congr_norm humeas hunorm
  let v : WilsonTransferL2 C s := hu.toLp u
  have hv : ∀ᵐ x ∂μ, v x = Complex.ofReal ‖f x‖ := MemLp.coeFn_toLp hu
  have hvnorm : ‖v‖ ≤ ‖f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hv] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg (f x))]
  have hfv : Integrable (fun y => f y) μ :=
    (Lp.memLp f).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmajor (A : TransferSpatialLinks g s) :
      Integrable (fun y => K (A,y) * ‖f y‖) μ := by
    have hk : Measurable (fun y : TransferSpatialLinks g s => K (A,y)) :=
      (wilsonTransferKernelChain_measurable C N p s n).comp
        (measurable_const.prodMk measurable_id)
    refine (hfv.norm.const_mul b).mono'
      (hk.mul (Lp.stronglyMeasurable f).measurable.norm).aestronglyMeasurable ?_
    filter_upwards with y
    rw [norm_mul, Real.norm_of_nonneg (norm_nonneg (f y))]
    exact mul_le_mul_of_nonneg_right (wilsonTransferKernelChain_norm_le C N p s n (A,y))
      (norm_nonneg _)
  have hLift (A : TransferSpatialLinks g s) :
      (∫ y, (K (A,y) : ℂ) * v y ∂μ) =
        Complex.ofReal (∫ y, K (A,y) * ‖f y‖ ∂μ) := by
    calc
      _ = ∫ y, Complex.ofReal (K (A,y) * ‖f y‖) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hv] with y hy
        rw [hy, Complex.ofReal_mul]
      _ = _ := integral_complex_ofReal
  have hpoint : ∀ᵐ A ∂μ, ‖(L f) A‖ ≤ M * ‖(T v) A‖ := by
    filter_upwards [wilsonOpenMarkedBlockOperator_apply_ae C N p s n F hF M hM0 hM f,
      wilsonTransferOperator_power_apply_ae C N p s n v] with A hL hT
    change (L f) A = _ at hL
    change (T v) A = ∫ y, (K (A,y) : ℂ) * v y ∂μ at hT
    rw [hL, hT, hLift A]
    calc
      _ ≤ ∫ y, M * (K (A,y) * ‖f y‖) ∂μ := by
        apply norm_integral_le_of_norm_le ((hmajor A).const_mul M)
        filter_upwards with y
        rw [norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (wilsonOpenMarkedBlockKernel_norm_le C N p s n F M hM (A,y)) (norm_nonneg _)
      _ = M * ∫ y, K (A,y) * ‖f y‖ ∂μ := integral_const_mul _ _
      _ ≤ _ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hM0
  calc
    ‖L f‖ ≤ M * ‖T v‖ := Lp.norm_le_mul_norm_of_ae_le_mul hpoint
    _ ≤ M * (‖T‖ * ‖v‖) := mul_le_mul_of_nonneg_left (T.le_opNorm v) hM0
    _ ≤ M * (‖T‖ * ‖f‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hvnorm (norm_nonneg T)) hM0
    _ = (M * ‖T‖) * ‖f‖ := by ring

/-- The unmarked operator coincides with the verified power on L2,
not just with a representative-level kernel formula. -/
theorem wilsonOpenMarkedBlockOperator_one {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (n : ℕ) :
    wilsonOpenMarkedBlockOperator C N p s n (fun _ => 1) measurable_const
      1 zero_le_one (fun _ => by simp) = (wilsonTransferOperator C N p s)^(n+1) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [wilsonOpenMarkedBlockOperator_apply_ae C N p s n
      (fun _ => 1) measurable_const 1 zero_le_one (fun _ => by simp) f,
    wilsonTransferOperator_power_apply_ae C N p s n f] with A hL hT
  rw [hL, hT]
  apply integral_congr_ae
  filter_upwards with y
  rw [wilsonOpenMarkedBlockKernel_one C N p s n (A,y)]

end YangMills

#print axioms YangMills.transferOpenBlockEdge
#print axioms YangMills.transferOpenBlock_product_eq_path
#print axioms YangMills.transferOpenBlockRaw
#print axioms YangMills.transferOpenBlockRaw_measurable
#print axioms YangMills.transferOpenBlockRaw_nonneg
#print axioms YangMills.transferOpenBlockRaw_norm_le
#print axioms YangMills.transferOpenMarkedBlockKernel
#print axioms YangMills.transferOpenMarkedBlockKernel_measurable
#print axioms YangMills.transferOpenBlockRaw_integral_eq_chain
#print axioms YangMills.transferOpenMarkedBlockKernel_norm_le
#print axioms YangMills.wilsonOpenBlockRawStep_measurable
#print axioms YangMills.wilsonOpenMarkedBlockKernel
#print axioms YangMills.wilsonOpenMarkedBlockKernel_measurable
#print axioms YangMills.wilsonOpenMarkedBlockKernel_norm_le
#print axioms YangMills.wilsonOpenMarkedBlockKernel_one
#print axioms YangMills.wilsonOpenMarkedBlockOperator
#print axioms YangMills.wilsonOpenMarkedBlockOperator_apply_ae
#print axioms YangMills.wilsonOpenMarkedBlockOperator_relative_norm_le
#print axioms YangMills.wilsonOpenMarkedBlockOperator_one
