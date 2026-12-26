import WilsonTransferPowers
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Stage 8.6D — The actual periodic partition function is the chain diagonal (Fix 1)

COMPILATION CANDIDATE. Stage 8.6C was verified at commit
093a41f5843d3a1e8abb810ff2c0ab9d0217d140 (210 cumulative axiom reports).

For a bounded measurable kernel on a probability space, prove the
finite path integral equals the recursively convolved kernel. The
proof uses a measure-preserving separation of the initial coordinate
from the remaining finite tuple. Identify the closed path with the
cyclic product on Fin, then reindex the actual ZMod time coordinate
by its ring equivalence with Fin, preserving the product Haar measure.
Finally specialize to rectangularWilsonPartition without changing
the coupling or the lattice, using the verified cyclic kernel integral.

Fix 1 addresses the two elaboration errors at commit
61bed5a51cbd31e21f0a6a3063eba623240622fc: explicit Fin.castSucc_zero
and the explicit constant family of the coordinate equivalence.

This is the geometric side of the trace-of-powers identity, not yet
a theorem about the trace of the operator powers themselves.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal

/-! ## Separate a finite product probability measure into head and tail -/

theorem transferFinHeadTail_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ)
    (F : X × (Fin n → X) → ℝ)
    (hF : Integrable F (μ.prod (Measure.pi (fun _ : Fin n => μ)))) :
    (∫ v : Fin (n+1) → X, F (v 0, fun i : Fin n => v i.succ)
      ∂(Measure.pi (fun _ : Fin (n+1) => μ))) =
      ∫ x, ∫ v : Fin n → X, F (x, v) ∂(Measure.pi (fun _ : Fin n => μ)) ∂μ := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let ν : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => μ)
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsFiniteMeasure ν := inferInstance
  letI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  letI : SFinite ν := inferInstance
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1))
  calc
    _ = ∫ q : X × (Fin n → X), F q ∂μ.prod ν := by
      exact he.integral_comp' F
    _ = _ := integral_prod F hF

/-! ## An open path with n internal slice variables -/

/-- n internal vertices, hence n+1 factors, with fixed endpoints A and B. -/
def transferFinitePathWeight {X : Type*} (K : X × X → ℝ) :
    (n : ℕ) → X → X → (Fin n → X) → ℝ
  | 0, A, B, _ => K (A, B)
  | n+1, A, B, v => K (A, v 0) * transferFinitePathWeight K n (v 0) B (fun i => v i.succ)

/-- Joint measurability, in any measurable parametrization of the path. -/
theorem transferFinitePathWeight_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (K : X × X → ℝ)
    (hK : Measurable K) (n : ℕ) :
    ∀ (a b : Y → X) (v : Y → Fin n → X),
      Measurable a → Measurable b → Measurable v →
      Measurable (fun y => transferFinitePathWeight K n (a y) (b y) (v y)) := by
  induction n with
  | zero =>
    intro a b v ha hb hv
    exact hK.comp (ha.prodMk hb)
  | succ n ih =>
    intro a b v ha hb hv
    have hz : Measurable (fun y => v y 0) := (measurable_pi_apply 0).comp hv
    have ht : Measurable (fun y => fun i : Fin n => v y i.succ) := by
      apply measurable_pi_lambda
      intro i
      exact (measurable_pi_apply i.succ).comp hv
    exact (hK.comp (ha.prodMk hz)).mul
      (ih (fun y => v y 0) b (fun y i => v y i.succ) hz hb ht)

theorem transferFinitePathWeight_norm_le {X : Type*}
    (K : X × X → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hK : ∀ q, ‖K q‖ ≤ b) (n : ℕ) :
    ∀ (A B : X) (v : Fin n → X), ‖transferFinitePathWeight K n A B v‖ ≤ b^(n+1) := by
  induction n with
  | zero =>
    intro A B v
    simpa only [transferFinitePathWeight, zero_add, pow_one] using hK (A, B)
  | succ n ih =>
    intro A B v
    change ‖K (A, v 0) * transferFinitePathWeight K n (v 0) B (fun i => v i.succ)‖ ≤
      b^((n+1)+1)
    rw [norm_mul, pow_succ']
    exact mul_le_mul (hK (A, v 0)) (ih (v 0) B (fun i => v i.succ)) (norm_nonneg _) hb

theorem transferFinitePathWeight_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ)
    (hK : Measurable K) (b : ℝ) (hb : 0 ≤ b) (hKb : ∀ q, ‖K q‖ ≤ b)
    (n : ℕ) (A B : X) :
    Integrable (fun v : Fin n → X => transferFinitePathWeight K n A B v)
      (Measure.pi (fun _ : Fin n => μ)) := by
  have hm : Measurable (fun v : Fin n → X => transferFinitePathWeight K n A B v) :=
    transferFinitePathWeight_measurable K hK n
      (fun _ : Fin n → X => A) (fun _ => B) id measurable_const measurable_const measurable_id
  refine (integrable_const (μ := Measure.pi (fun _ : Fin n => μ)) (b^(n+1))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with v
  exact transferFinitePathWeight_norm_le K b hb hKb n A B v

/-- The n-fold integration over a finite tuple gives exactly the
previously verified kernel chain with n intermediate integrations. -/
theorem transferFinitePathWeight_integral_eq_chain {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ)
    (hK : Measurable K) (b : ℝ) (hb : 0 ≤ b) (hKb : ∀ q, ‖K q‖ ≤ b)
    (n : ℕ) :
    ∀ A B : X,
      (∫ v : Fin n → X, transferFinitePathWeight K n A B v
        ∂(Measure.pi (fun _ : Fin n => μ))) = transferKernelChain μ K n (A, B) := by
  induction n with
  | zero =>
    intro A B
    simp [transferFinitePathWeight, transferKernelChain, integral_const, measureReal_def]
  | succ n ih =>
    intro A B
    let ν : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => μ)
    letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
    let F : X × (Fin n → X) → ℝ :=
      fun q => K (A, q.1) * transferFinitePathWeight K n q.1 B q.2
    have hm : Measurable F :=
      (hK.comp (measurable_const.prodMk measurable_fst)).mul
        (transferFinitePathWeight_measurable K hK n
          (fun q : X × (Fin n → X) => q.1) (fun _ => B) (fun q => q.2)
          measurable_fst measurable_const measurable_snd)
    have hi : Integrable F (μ.prod ν) := by
      refine (integrable_const (μ := μ.prod ν) (b * b^(n+1))).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards with q
      change ‖K (A, q.1) * transferFinitePathWeight K n q.1 B q.2‖ ≤ b * b^(n+1)
      rw [norm_mul]
      exact mul_le_mul (hKb (A, q.1))
        (transferFinitePathWeight_norm_le K b hb hKb n q.1 B q.2) (norm_nonneg _) hb
    calc
      _ = ∫ x, ∫ v : Fin n → X, F (x, v) ∂ν ∂μ :=
        transferFinHeadTail_integral μ n F hi
      _ = ∫ x, K (A, x) * transferKernelChain μ K n (x, B) ∂μ := by
        apply integral_congr_ae
        filter_upwards with x
        change (∫ v : Fin n → X, K (A, x) * transferFinitePathWeight K n x B v ∂ν) = _
        rw [integral_const_mul]
        exact congrArg (fun r : ℝ => K (A, x) * r) (ih x B)
      _ = _ := rfl

/-! ## Closing the path is exactly the cyclic product -/

theorem transferFinitePathWeight_eq_edges {X : Type*} (K : X × X → ℝ) (n : ℕ) :
    ∀ (v : Fin (n+1) → X) (B : X),
      transferFinitePathWeight K n (v 0) B (fun i => v i.succ) =
        (∏ i : Fin n, K (v i.castSucc, v i.succ)) * K (v (Fin.last n), B) := by
  induction n with
  | zero =>
    intro v B
    simp [transferFinitePathWeight]
  | succ n ih =>
    intro v B
    change K (v 0, v ((0 : Fin (n+1)).succ)) *
      transferFinitePathWeight K n (v ((0 : Fin (n+1)).succ)) B (fun i => v i.succ.succ) = _
    rw [ih (fun i : Fin (n+1) => v i.succ) B]
    rw [Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last, mul_assoc]

theorem transferFin_castSucc_add_one (n : ℕ) (i : Fin n) :
    i.castSucc + 1 = i.succ := by
  apply Fin.ext
  exact Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)

theorem transferFinitePathWeight_eq_cycle {X : Type*}
    (K : X × X → ℝ) (n : ℕ) (v : Fin (n+1) → X) :
    transferFinitePathWeight K n (v 0) (v 0) (fun i => v i.succ) =
      ∏ i : Fin (n+1), K (v i, v (i+1)) := by
  rw [transferFinitePathWeight_eq_edges, Fin.prod_univ_castSucc]
  simp only [transferFin_castSucc_add_one, Fin.last_add_one]

theorem transferKernelChain_diagonal_eq_cycleFin {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ) (hK : Measurable K)
    (b : ℝ) (hb : 0 ≤ b) (hKb : ∀ q, ‖K q‖ ≤ b) (n : ℕ) :
    (∫ v : Fin (n+1) → X, ∏ i : Fin (n+1), K (v i, v (i+1))
      ∂(Measure.pi (fun _ : Fin (n+1) => μ))) =
      ∫ x, transferKernelChain μ K n (x, x) ∂μ := by
  let ν : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => μ)
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let F : X × (Fin n → X) → ℝ := fun q => transferFinitePathWeight K n q.1 q.1 q.2
  have hm : Measurable F :=
    transferFinitePathWeight_measurable K hK n
      (fun q : X × (Fin n → X) => q.1) (fun q => q.1) (fun q => q.2)
      measurable_fst measurable_fst measurable_snd
  have hF : Integrable F (μ.prod ν) := by
    refine (integrable_const (μ := μ.prod ν) (b^(n+1))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with q
    exact transferFinitePathWeight_norm_le K b hb hKb n q.1 q.1 q.2
  calc
    _ = ∫ v : Fin (n+1) → X, F (v 0, fun i : Fin n => v i.succ)
          ∂(Measure.pi (fun _ : Fin (n+1) => μ)) := by
      apply integral_congr_ae
      filter_upwards with v
      exact (transferFinitePathWeight_eq_cycle K n v).symm
    _ = ∫ x, ∫ v : Fin n → X, F (x, v) ∂ν ∂μ :=
      transferFinHeadTail_integral μ n F hF
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      exact transferFinitePathWeight_integral_eq_chain μ K hK b hb hKb n x x

/-! ## Reindex the actual ZMod time cycle without changing the measure -/

theorem transfer_cycleZMod_eq_cycleFin {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ) (n : ℕ) :
    (∫ A : ZMod (n+1) → X, ∏ t : ZMod (n+1), K (A t, A (t+1))
      ∂(Measure.pi (fun _ : ZMod (n+1) => μ))) =
      ∫ v : Fin (n+1) → X, ∏ i : Fin (n+1), K (v i, v (i+1))
        ∂(Measure.pi (fun _ : Fin (n+1) => μ)) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let e : Fin (n+1) ≃ ZMod (n+1) := (ZMod.finEquiv (n+1)).toEquiv
  let E : (Fin (n+1) → X) ≃ᵐ (ZMod (n+1) → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : ZMod (n+1) => X) e
  have he : MeasurePreserving E (Measure.pi (fun _ : Fin (n+1) => μ))
      (Measure.pi (fun _ : ZMod (n+1) => μ)) :=
    measurePreserving_piCongrLeft (fun _ : ZMod (n+1) => μ) e
  have hadd (i : Fin (n+1)) : e (i+1) = e i + 1 := by
    change (ZMod.finEquiv (n+1)) (i+1) = (ZMod.finEquiv (n+1)) i + 1
    rw [map_add, map_one]
  calc
    _ = ∫ v : Fin (n+1) → X, ∏ t : ZMod (n+1), K (E v t, E v (t+1))
          ∂(Measure.pi (fun _ : Fin (n+1) => μ)) :=
      (he.integral_comp' (fun A : ZMod (n+1) → X => ∏ t : ZMod (n+1), K (A t, A (t+1)))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      symm
      apply Fintype.prod_equiv e
      intro i
      have hv (j : Fin (n+1)) : E v (e j) = v j := by
        change MeasurableEquiv.piCongrLeft (fun _ : ZMod (n+1) => X) e v (e j) = v j
        exact MeasurableEquiv.piCongrLeft_apply_apply
          (β := fun _ : ZMod (n+1) => X) e v j
      rw [← hadd i, hv i, hv (i+1)]

theorem transfer_cycleZMod_eq_chainDiagonal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : X × X → ℝ) (hK : Measurable K)
    (b : ℝ) (hb : 0 ≤ b) (hKb : ∀ q, ‖K q‖ ≤ b) (m : ℕ) [NeZero m] :
    (∫ A : ZMod m → X, ∏ t : ZMod m, K (A t, A (t+1))
      ∂(Measure.pi (fun _ : ZMod m => μ))) =
      ∫ x, transferKernelChain μ K (m-1) (x, x) ∂μ := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    simpa only [Nat.succ_sub_one] using
      (transfer_cycleZMod_eq_cycleFin μ K n).trans
        (transferKernelChain_diagonal_eq_cycleFin μ K hK b hb hKb n)

/-! ## Actual rectangular Wilson geometry, no proxy kernel -/

/-- The original rectangular Wilson partition function is exactly the
diagonal integral of the actual kernel for the positive operator power
whose exponent is the periodic time length.  The trace of that operator
power is a separate subsequent obligation. -/
theorem rectangularWilsonPartition_eq_chainDiagonal {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p s =
      ∫ A : TransferSpatialLinks g s,
        wilsonTransferKernelChain C N p s ((s timeAxis).val - 1) (A, A)
          ∂transferSpatialPrior C s := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : NeZero (s timeAxis).val := ⟨Nat.ne_of_gt (s timeAxis).pos⟩
  rw [rectangularWilsonPartition_eq_cyclicKernelIntegral]
  exact transfer_cycleZMod_eq_chainDiagonal (transferSpatialPrior C s)
    (fun q => wilsonOneStepKernel C N p s q.1 q.2)
    (wilsonOneStepKernel_measurable C N p s)
    (Real.exp (|C.beta N p| * transferKernelEnergyBound s)) (Real.exp_pos _).le
    (by
      intro q
      rw [Real.norm_eq_abs, abs_of_pos (wilsonOneStepKernel_pos C N p s q.1 q.2)]
      exact (wilsonOneStepKernel_bounds C N p s q.1 q.2).2)
    (s timeAxis).val

end YangMills

#print axioms YangMills.transferFinHeadTail_integral
#print axioms YangMills.transferFinitePathWeight
#print axioms YangMills.transferFinitePathWeight_measurable
#print axioms YangMills.transferFinitePathWeight_norm_le
#print axioms YangMills.transferFinitePathWeight_integrable
#print axioms YangMills.transferFinitePathWeight_integral_eq_chain
#print axioms YangMills.transferFinitePathWeight_eq_edges
#print axioms YangMills.transferFin_castSucc_add_one
#print axioms YangMills.transferFinitePathWeight_eq_cycle
#print axioms YangMills.transferKernelChain_diagonal_eq_cycleFin
#print axioms YangMills.transfer_cycleZMod_eq_cycleFin
#print axioms YangMills.transfer_cycleZMod_eq_chainDiagonal
#print axioms YangMills.rectangularWilsonPartition_eq_chainDiagonal
