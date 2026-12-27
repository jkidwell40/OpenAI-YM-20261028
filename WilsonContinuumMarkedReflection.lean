import WilsonContinuumMarkedTrace
import Mathlib.Data.Fin.Rev

/-!
# Stage 9I — Reflected marked Wilson blocks and the adjoint

Candidate after verified Stage 9H (180c4f8c771b2b8aa9e9707299a15290bc1e189f,
540 axiom reports). Reverse the order of the open block, swap endpoints,
invert every temporal link, and conjugate its mark. Prove the internal
coordinate change preserves the actual product Haar prior, the raw
Wilson product is invariant, and the resulting marked kernel is the
conjugate-transposed kernel. Prove the actual reflected block operator
is the Hilbert-space adjoint. The paired trace consequently has an
oriented closed-cycle kernel representation. No assertion of equality
to the full periodic public observable is made without the remaining
periodic-coordinate identification.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Exact reversal of the finite open block -/

def transferReverseInternal {X Y : Type*} (r : Y → Y) (k : ℕ)
    (z : (Fin k → X) × (Fin (k+1) → Y)) :
    (Fin k → X) × (Fin (k+1) → Y) :=
  (fun i => z.1 i.rev, fun i => r (z.2 i.rev))

def transferReflectOpenBlock {X Y : Type*} (r : Y → Y) (k : ℕ)
    (q : TransferOpenBlockData X Y k) : TransferOpenBlockData X Y k :=
  ((q.1.2,q.1.1), transferReverseInternal r k q.2)

theorem transferReverseInternal_involutive {X Y : Type*} (r : Y → Y)
    (hr : Function.Involutive r) (k : ℕ) :
    Function.Involutive (transferReverseInternal (X := X) r k) := by
  intro z
  apply Prod.ext
  · funext i
    simp only [transferReverseInternal, Fin.rev_rev]
  · funext i
    simp only [transferReverseInternal, Fin.rev_rev]
    exact hr (z.2 i)

theorem transferReflectOpenBlock_involutive {X Y : Type*} (r : Y → Y)
    (hr : Function.Involutive r) (k : ℕ) :
    Function.Involutive (transferReflectOpenBlock (X := X) r k) := by
  intro q
  apply Prod.ext
  · exact Prod.ext rfl rfl
  · exact transferReverseInternal_involutive r hr k q.2

theorem transferOpenBlockEdge_reverse {X : Type*} (k : ℕ) (A B : X)
    (v : Fin k → X) (i : Fin (k+1)) :
    transferOpenBlockEdge k B A (fun j => v j.rev) i =
      (transferOpenBlockEdge k A B v i.rev).swap := by
  apply Prod.ext
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [transferOpenBlockEdge, Fin.rev_zero]
    · simp only [transferOpenBlockEdge, Fin.cases_succ, Fin.rev_succ,
        Fin.lastCases_castSucc, Prod.swap]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [transferOpenBlockEdge, Fin.rev_last]
    · simp only [transferOpenBlockEdge, Fin.lastCases_castSucc, Fin.cases_succ,
        Fin.rev_castSucc, Prod.swap]

/-- Reordering the factors is a permutation, not a replacement of the
Wilson weight by a different model. -/
theorem transferOpenBlockRaw_reflect {X Y : Type*} (r : Y → Y)
    (W : (X × X) × Y → ℝ)
    (hW : ∀ (A B : X) (h : Y), W ((B,A),r h) = W ((A,B),h))
    (k : ℕ) (q : TransferOpenBlockData X Y k) :
    transferOpenBlockRaw W k (transferReflectOpenBlock r k q) =
      transferOpenBlockRaw W k q := by
  unfold transferOpenBlockRaw
  apply Fintype.prod_equiv (Fin.revPerm (n := k+1))
  intro i
  change W (transferOpenBlockEdge k q.1.2 q.1.1 (fun j => q.2.1 j.rev) i,
      r (q.2.2 i.rev)) =
    W (transferOpenBlockEdge k q.1.1 q.1.2 q.2.1 i.rev, q.2.2 i.rev)
  rw [transferOpenBlockEdge_reverse]
  exact hW _ _ _

/-! ## The internal-coordinate reversal preserves the actual prior -/

theorem transferFinRev_measurePreserving {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    MeasurePreserving (fun v : Fin k → X => fun i => v i.rev)
      (Measure.pi (fun _ : Fin k => μ)) (Measure.pi (fun _ : Fin k => μ)) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let e : (Fin k → X) ≃ᵐ (Fin k → X) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin k => X) Fin.revPerm
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin k => μ))
      (Measure.pi (fun _ : Fin k => μ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin k => μ) Fin.revPerm
  have hfun : (fun v : Fin k → X => fun i => v i.rev) = ⇑e := by
    funext v i
    have h := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin k => X) Fin.revPerm v i.rev
    change e v i.rev.rev = v i.rev at h
    rw [Fin.rev_rev] at h
    exact h.symm
  rw [hfun]
  exact he

theorem transferReverseInternal_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → Y) (hr : MeasurePreserving r ν ν) (k : ℕ) :
    MeasurePreserving (transferReverseInternal (X := X) r k)
      ((Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin (k+1) => ν)))
      ((Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin (k+1) => ν))) := by
  letI : IsFiniteMeasure ν := inferInstance
  letI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let σ := Measure.pi (fun _ : Fin k => μ)
  let τ := Measure.pi (fun _ : Fin (k+1) => ν)
  letI : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  letI : IsProbabilityMeasure τ := by dsimp [τ]; infer_instance
  letI : IsFiniteMeasure σ := inferInstance
  letI : IsFiniteMeasure τ := inferInstance
  letI : SFinite σ := inferInstance
  letI : SFinite τ := inferInstance
  have hx := transferFinRev_measurePreserving μ k
  have hy := transferFinRev_measurePreserving ν (k+1)
  have hz : MeasurePreserving (fun v : Fin (k+1) → Y => fun i => r (v i)) τ τ :=
    measurePreserving_pi (fun _ : Fin (k+1) => ν) (fun _ : Fin (k+1) => ν) (fun _ => hr)
  exact hx.prod (hz.comp hy)

def transferReflectedMark {X Y : Type*} (r : Y → Y) (k : ℕ)
    (F : TransferOpenBlockData X Y k → ℂ) : TransferOpenBlockData X Y k → ℂ :=
  fun q => conj (F (transferReflectOpenBlock r k q))

theorem transferReflectedMark_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → Y) (hr : MeasurePreserving r ν ν) (k : ℕ)
    (F : TransferOpenBlockData X Y k → ℂ) (hF : Measurable F) :
    Measurable (transferReflectedMark r k F) := by
  have hR : Measurable (transferReflectOpenBlock (X := X) r k) :=
    ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)).prodMk
      ((transferReverseInternal_measurePreserving μ ν r hr k).measurable.comp measurable_snd)
  exact Complex.continuous_conj.measurable.comp (hF.comp hR)

theorem transferReflectedMark_norm_le {X Y : Type*} (r : Y → Y) (k : ℕ)
    (F : TransferOpenBlockData X Y k → ℂ) (M : ℝ)
    (hM : ∀ q, ‖F q‖ ≤ M) (q : TransferOpenBlockData X Y k) :
    ‖transferReflectedMark r k F q‖ ≤ M := by
  unfold transferReflectedMark
  rw [RCLike.norm_conj]
  exact hM _

/-- The reflected mark produces the conjugate transpose at the kernel
level, by an actual measure-preserving change of every internal variable. -/
theorem transferOpenMarkedBlockKernel_reflect {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r : Y → Y) (hr : MeasurePreserving r ν ν) (hri : Function.Involutive r)
    (W : (X × X) × Y → ℝ)
    (hW : ∀ (A B : X) (h : Y), W ((B,A),r h) = W ((A,B),h))
    (k : ℕ) (F : TransferOpenBlockData X Y k → ℂ) (A B : X) :
    transferOpenMarkedBlockKernel μ ν W k (transferReflectedMark r k F) (A,B) =
      conj (transferOpenMarkedBlockKernel μ ν W k F (B,A)) := by
  let ρ := (Measure.pi (fun _ : Fin k => μ)).prod (Measure.pi (fun _ : Fin (k+1) => ν))
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  have hMP := transferReverseInternal_measurePreserving μ ν r hr k
  let e : ((Fin k → X) × (Fin (k+1) → Y)) ≃ᵐ ((Fin k → X) × (Fin (k+1) → Y)) :=
    { toEquiv :=
        { toFun := transferReverseInternal r k
          invFun := transferReverseInternal r k
          left_inv := transferReverseInternal_involutive r hri k
          right_inv := transferReverseInternal_involutive r hri k }
      measurable_toFun := hMP.measurable
      measurable_invFun := hMP.measurable }
  have he : MeasurableEmbedding (transferReverseInternal (X := X) r k) :=
    e.measurableEmbedding
  let G : (Fin k → X) × (Fin (k+1) → Y) → ℂ :=
    fun z => F ((B,A),z) * (transferOpenBlockRaw W k ((B,A),z) : ℂ)
  calc
    _ = ∫ z, conj (G (transferReverseInternal r k z)) ∂ρ := by
      unfold transferOpenMarkedBlockKernel
      apply integral_congr_ae
      filter_upwards with z
      change conj (F (transferReflectOpenBlock r k ((A,B),z))) *
          (transferOpenBlockRaw W k ((A,B),z) : ℂ) =
        conj (F (transferReflectOpenBlock r k ((A,B),z)) *
          (transferOpenBlockRaw W k (transferReflectOpenBlock r k ((A,B),z)) : ℂ))
      rw [map_mul, Complex.conj_ofReal, transferOpenBlockRaw_reflect r W hW]
    _ = ∫ z, conj (G z) ∂ρ := hMP.integral_comp he (fun z => conj (G z))
    _ = _ := by
      rw [integral_conj] <;> rfl

/-! ## Conjugate-transposed realized kernels give adjoint operators -/

namespace TransferRealizedComplexKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

private def reflectedPairing (K : TransferRealizedComplexKernel X μ)
    (f g : Lp ℂ 2 μ) (q : X × X) : ℂ :=
  conj (f q.1) * (K.kernel q * g q.2)

private theorem reflectedPairing_integrable (K : TransferRealizedComplexKernel X μ)
    (f g : Lp ℂ 2 μ) : Integrable (reflectedPairing μ K f g) (μ.prod μ) := by
  have hfsq : Integrable (fun x => ‖f x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hgsq : Integrable (fun y => ‖g y‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hmajor : Integrable (fun q : X × X =>
      K.bound * (‖f q.1‖^2 + ‖g q.2‖^2)) (μ.prod μ) :=
    ((hfsq.comp_fst μ).add (hgsq.comp_snd μ)).const_mul K.bound
  have hf : Measurable (fun q : X × X => conj (f q.1)) :=
    Complex.continuous_conj.measurable.comp ((Lp.stronglyMeasurable f).measurable.comp measurable_fst)
  have hg : Measurable (fun q : X × X => K.kernel q * g q.2) :=
    K.measurable_kernel.mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have hm : Measurable (reflectedPairing μ K f g) := hf.mul hg
  refine hmajor.mono' hm.aestronglyMeasurable ?_
  filter_upwards with q
  unfold reflectedPairing
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  calc
    _ ≤ ‖f q.1‖ * (K.bound * ‖g q.2‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (K.norm_bound q) (norm_nonneg _))
        (norm_nonneg _)
    _ = K.bound * (‖f q.1‖ * ‖g q.2‖) := by ring
    _ ≤ K.bound * (‖f q.1‖^2 + ‖g q.2‖^2) := by
      apply mul_le_mul_of_nonneg_left _ K.bound_nonneg
      nlinarith [sq_nonneg (‖f q.1‖ - ‖g q.2‖), sq_nonneg ‖f q.1‖, sq_nonneg ‖g q.2‖]

theorem eq_adjoint_of_conjTranspose (K L : TransferRealizedComplexKernel X μ)
    (h : ∀ x y, L.kernel (x,y) = conj (K.kernel (y,x))) :
    L.op = K.op.adjoint := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  apply (ContinuousLinearMap.eq_adjoint_iff L.op K.op).2
  intro f g
  rw [L2.inner_def, L2.inner_def]
  let H := reflectedPairing μ K f g
  have hH : Integrable H (μ.prod μ) := reflectedPairing_integrable μ K f g
  calc
    _ = ∫ x, g x * conj (∫ y, L.kernel (x,y) * f y ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [L.action f] with x hx
      rw [hx, RCLike.inner_apply]
    _ = ∫ x, ∫ y, H (y,x) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      change g x * conj (L.kernel (x,y) * f y) =
        conj (f y) * (K.kernel (y,x) * g x)
      rw [map_mul, h x y]
      simp [mul_comm, mul_left_comm, mul_assoc]
    _ = ∫ x, ∫ y, H (x,y) ∂μ ∂μ :=
      (integral_prod_symm H hH).symm.trans (integral_prod H hH)
    _ = ∫ x, (∫ y, K.kernel (x,y) * g y ∂μ) * conj (f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      change conj (f x) * (K.kernel (x,y) * g y) =
        (K.kernel (x,y) * g y) * conj (f x)
      ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [K.action g] with x hx
      rw [hx, RCLike.inner_apply]

end TransferRealizedComplexKernel

/-! ## The exact Wilson reflection and the actual paired trace -/

def wilsonReflectedBlockMark {g : GaugeGroup} {s : RectangularSides}
    (k : ℕ) (F : WilsonOpenBlockData g s k → ℂ) : WilsonOpenBlockData g s k → ℂ :=
  transferReflectedMark (fun H : TransferTemporalLinks g s => H⁻¹) k F

theorem wilsonReflectedBlockMark_measurable {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) (k : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hF : Measurable F) : Measurable (wilsonReflectedBlockMark k F) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  exact transferReflectedMark_measurable (transferSpatialPrior C s) (transferTemporalPrior C s)
    _ (transferTemporalPrior_inv_measurePreserving C s) k F hF

theorem wilsonReflectedBlockMark_norm_le {g : GaugeGroup} {s : RectangularSides}
    (k : ℕ) (F : WilsonOpenBlockData g s k → ℂ) (M : ℝ)
    (hM : ∀ q, ‖F q‖ ≤ M) (q : WilsonOpenBlockData g s k) :
    ‖wilsonReflectedBlockMark k F q‖ ≤ M :=
  transferReflectedMark_norm_le _ k F M hM q

theorem wilsonOpenMarkedBlockKernel_reflect {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (k : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (A B : TransferSpatialLinks g s) :
    wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F) (A,B) =
      conj (wilsonOpenMarkedBlockKernel C N p s k F (B,A)) := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  exact transferOpenMarkedBlockKernel_reflect (transferSpatialPrior C s) (transferTemporalPrior C s)
    _ (transferTemporalPrior_inv_measurePreserving C s) (fun H => inv_inv H)
    (fun q => wilsonOneStepRawWeight (C.beta N p) q.1.1 q.1.2 q.2)
    (fun A B H => wilsonOneStepRawWeight_reverse (C.beta N p) A B H) k F A B

/-- This is an equality of actual bounded L2 operators, not only a
pointwise symmetry of an unmarked kernel. -/
theorem wilsonOpenMarkedBlockOperator_reflect {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (k : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M) :
    wilsonOpenMarkedBlockOperator C N p s k (wilsonReflectedBlockMark k F)
      (wilsonReflectedBlockMark_measurable C s k F hF) M hM0
      (wilsonReflectedBlockMark_norm_le k F M hM) =
      (wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM).adjoint := by
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  let K := wilsonRealizedMarkedKernel C N p s k F hF M hM0 hM
  let L := wilsonRealizedMarkedKernel C N p s k (wilsonReflectedBlockMark k F)
    (wilsonReflectedBlockMark_measurable C s k F hF) M hM0
    (wilsonReflectedBlockMark_norm_le k F M hM)
  exact TransferRealizedComplexKernel.eq_adjoint_of_conjTranspose (transferSpatialPrior C s)
    K L (wilsonOpenMarkedBlockKernel_reflect C N p s k F)

theorem wilsonMarkedBlock_reflectedTrace_hasSum {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) (k a n : ℕ)
    (F : WilsonOpenBlockData g s k → ℂ) (hF : Measurable F)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    {I : Type*} [Countable I] (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) :
    let μ := transferSpatialPrior C s
    let B := wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM
    let R := wilsonOpenMarkedBlockOperator C N p s k (wilsonReflectedBlockMark k F)
      (wilsonReflectedBlockMark_measurable C s k F hF) M hM0
      (wilsonReflectedBlockMark_norm_le k F M hM)
    let T := wilsonTransferOperator C N p s
    let K := wilsonOpenMarkedBlockKernel C N p s k F
    let Kr := wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F)
    let Ka : TransferSpatialLinks g s × TransferSpatialLinks g s → ℂ :=
      fun q => (wilsonTransferKernelChain C N p s a q : ℂ)
    let Kn : TransferSpatialLinks g s × TransferSpatialLinks g s → ℂ :=
      fun q => (wilsonTransferKernelChain C N p s n q : ℂ)
    HasSum (fun i => ⟪b i, R ((T^(n+1)) (B ((T^(a+1)) (b i))))⟫_ℂ)
      (∫ q, Kr (q.2,q.1) *
        transferComplexKernelConvolution μ Kn
          (transferComplexKernelConvolution μ K Ka) q ∂(μ.prod μ)) := by
  dsimp only
  rw [wilsonOpenMarkedBlockOperator_reflect C N p s k F hF M hM0 hM]
  have hs := wilsonMarkedBlock_pairedTrace_hasSum C N p s k a n F hF M hM0 hM b
  dsimp only at hs
  have he (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
      wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F) (q.2,q.1) =
        conj (wilsonOpenMarkedBlockKernel C N p s k F q) :=
    wilsonOpenMarkedBlockKernel_reflect C N p s k F q.2 q.1
  simpa only [he] using hs

end YangMills

#print axioms YangMills.transferReverseInternal
#print axioms YangMills.transferReflectOpenBlock
#print axioms YangMills.transferReverseInternal_involutive
#print axioms YangMills.transferReflectOpenBlock_involutive
#print axioms YangMills.transferOpenBlockEdge_reverse
#print axioms YangMills.transferOpenBlockRaw_reflect
#print axioms YangMills.transferFinRev_measurePreserving
#print axioms YangMills.transferReverseInternal_measurePreserving
#print axioms YangMills.transferReflectedMark
#print axioms YangMills.transferReflectedMark_measurable
#print axioms YangMills.transferReflectedMark_norm_le
#print axioms YangMills.transferOpenMarkedBlockKernel_reflect
#print axioms YangMills.TransferRealizedComplexKernel.eq_adjoint_of_conjTranspose
#print axioms YangMills.wilsonReflectedBlockMark
#print axioms YangMills.wilsonReflectedBlockMark_measurable
#print axioms YangMills.wilsonReflectedBlockMark_norm_le
#print axioms YangMills.wilsonOpenMarkedBlockKernel_reflect
#print axioms YangMills.wilsonOpenMarkedBlockOperator_reflect
#print axioms YangMills.wilsonMarkedBlock_reflectedTrace_hasSum
