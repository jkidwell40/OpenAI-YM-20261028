import WilsonContinuumMomentThermal

/-!
# Stage 9O — Public realization of the same-period four-mark trace

Verified baseline: 75b584070628af86cb1ecbcba321bc97bb8dc6de (626 reports).

Stage 9N bounds the actual reflected-pair error by eta*(1+Q).
Here Q is identified with the real part of an explicit original Wilson-law
correlation of four (two reflected, two ordinary) bounded measurable
block marks. The eight cyclic segments are R, n, B, c, R, n, B, d.
All four gaps are positive in this realization. No coupling or spatial
shape is changed. The normalization uses the full original period,
including all FOUR marked block lengths.

The proof uses the Stage 9J verified disintegration pattern for eight
segments (not a different theory), exact complex kernel composition
and reflection, the Stage 9N actual trace summability, and uniqueness of
the sum. It does NOT establish localization of renormalized public
smeared words, their continuum convergence along these placements,
nor the weak-coupling seed.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 20000000

noncomputable section

namespace YangMills
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

abbrev TransferEightBlockIndex (k : Fin 8 → ℕ) := Σ i : Fin 8, Fin (k i + 1)

abbrev TransferEightGroupedCycle (X Y : Type*) (k : Fin 8 → ℕ) :=
  (Fin 8 → X) × (∀ i : Fin 8, TransferBlockInterior X Y (k i))

def transferEightGroupedCyclePrior {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (k : Fin 8 → ℕ) :
    Measure (TransferEightGroupedCycle X Y k) :=
  (Measure.pi fun _ : Fin 8 => μ).prod
    (Measure.pi fun i : Fin 8 => transferBlockInteriorPrior μ ν (k i))

def transferEightGroupedCycleAssemble {T X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (k : Fin 8 → ℕ)
    (e : TransferEightBlockIndex k ≃ T) :
    TransferEightGroupedCycle X Y k ≃ᵐ ((T → X) × (T → Y)) :=
  (transferDependentPairSplit (A := fun _ : Fin 8 => X)
    (B := fun i => TransferBlockInterior X Y (k i))).symm.trans
      ((MeasurableEquiv.piCongrRight (fun i : Fin 8 =>
        (transferBlockSliceSplit (X := X) (Y := Y) (k i)).symm)).trans
        (transferSigmaFlatten.trans
          ((MeasurableEquiv.piCongrLeft (fun _ : T => X × Y) e).trans
            (MeasurableEquiv.arrowProdEquivProdArrow X Y T))))

theorem transferEightGroupedCycleAssemble_measurePreserving {T X Y : Type*} [Fintype T]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : Fin 8 → ℕ) (e : TransferEightBlockIndex k ≃ T) :
    MeasurePreserving (transferEightGroupedCycleAssemble (X := X) (Y := Y) k e)
      (transferEightGroupedCyclePrior μ ν k)
      ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => ν)) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : IsFiniteMeasure ν := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  letI : ∀ i : Fin 8, IsFiniteMeasure (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => inferInstance
  letI : ∀ i : Fin 8, SigmaFinite (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => IsFiniteMeasure.toSigmaFinite _
  have h₁ := MeasurePreserving.symm (transferDependentPairSplit (A := fun _ : Fin 8 => X)
    (B := fun i => TransferBlockInterior X Y (k i)))
    (transferDependentPairSplit_measurePreserving (fun _ : Fin 8 => μ)
      (fun i => transferBlockInteriorPrior μ ν (k i)))
  have h₂ : MeasurePreserving (MeasurableEquiv.piCongrRight (fun i : Fin 8 =>
      (transferBlockSliceSplit (X := X) (Y := Y) (k i)).symm))
      (Measure.pi fun i : Fin 8 => μ.prod (transferBlockInteriorPrior μ ν (k i)))
      (Measure.pi fun i : Fin 8 => Measure.pi (fun _ : Fin (k i+1) => μ.prod ν)) := by
    exact measurePreserving_pi _ _ (fun i =>
      MeasurePreserving.symm (transferBlockSliceSplit (k i))
        (transferBlockSliceSplit_measurePreserving μ ν (k i)))
  have h₃ := transferSigmaFlatten_measurePreserving (J := Fin 8)
    (D := fun i => Fin (k i+1)) (μ.prod ν)
  letI : IsFiniteMeasure (μ.prod ν) := inferInstance
  letI : SigmaFinite (μ.prod ν) := IsFiniteMeasure.toSigmaFinite _
  have h₄ := measurePreserving_piCongrLeft (fun _ : T => μ.prod ν) e
  have h₅ := measurePreserving_arrowProdEquivProdArrow X Y T (fun _ => μ) (fun _ => ν)
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- The inverse exposes the original time coordinates explicitly. -/
def transferEightPeriodicBlockData {T X Y : Type*}
    (k : Fin 8 → ℕ) (e : TransferEightBlockIndex k ≃ T)
    (q : (T → X) × (T → Y)) (i : Fin 8) : TransferOpenBlockData X Y (k i) :=
  ((q.1 (e ⟨i,0⟩), q.1 (e ⟨i+1,0⟩)),
    ((fun j => q.1 (e ⟨i,j.succ⟩)), (fun j => q.2 (e ⟨i,j⟩))))

def transferEightGroupedBlockData {X Y : Type*}
    (k : Fin 8 → ℕ) (q : TransferEightGroupedCycle X Y k) (i : Fin 8) :
    TransferOpenBlockData X Y (k i) :=
  ((q.1 i, q.1 (i+1)),q.2 i)

theorem transferEightPeriodicBlockData_assemble {T X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (k : Fin 8 → ℕ) (e : TransferEightBlockIndex k ≃ T)
    (q : TransferEightGroupedCycle X Y k) (i : Fin 8) :
    transferEightPeriodicBlockData k e (transferEightGroupedCycleAssemble k e q) i =
      transferEightGroupedBlockData k q i := by
  let E := transferEightGroupedCycleAssemble (X := X) (Y := Y) k e
  have h (p : (T → X) × (T → Y)) :
      transferEightGroupedBlockData k (E.symm p) i = transferEightPeriodicBlockData k e p i := by
    rfl
  rw [← h (E q), E.symm_apply_apply]

/-- Every edge is either internal to a block or joins its last vertex
to the next block. These are explicit cyclic-coordinate conditions. -/
structure TransferEightCyclicCut (T : Type*) [Add T] [One T] (k : Fin 8 → ℕ) where
  index : TransferEightBlockIndex k ≃ T
  internal : ∀ (i : Fin 8) (j : Fin (k i)), index ⟨i,j.succ⟩ = index ⟨i,j.castSucc⟩ + 1
  boundary : ∀ i : Fin 8, index ⟨i+1,0⟩ = index ⟨i,Fin.last (k i)⟩ + 1

theorem transferEightPeriodicBlockData_edge {T X Y : Type*} [Add T] [One T]
    (k : Fin 8 → ℕ) (e : TransferEightCyclicCut T k)
    (q : (T → X) × (T → Y)) (i : Fin 8) (j : Fin (k i+1)) :
    transferOpenBlockEdge (k i)
      (transferEightPeriodicBlockData k e.index q i).1.1
      (transferEightPeriodicBlockData k e.index q i).1.2
      (transferEightPeriodicBlockData k e.index q i).2.1 j =
        (q.1 (e.index ⟨i,j⟩), q.1 (e.index ⟨i,j⟩+1)) := by
  apply Prod.ext
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp [transferOpenBlockEdge, transferEightPeriodicBlockData]
    · simp [transferOpenBlockEdge, transferEightPeriodicBlockData]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [transferOpenBlockEdge, Fin.lastCases_last, transferEightPeriodicBlockData]
      rw [e.boundary]
    · simp only [transferOpenBlockEdge, Fin.lastCases_castSucc, Fin.cases_succ,
        transferEightPeriodicBlockData]
      rw [e.internal]

theorem transferEightPeriodicRawProduct_eq_blocks {T X Y : Type*} [Fintype T] [Add T] [One T]
    (W : (X × X) × Y → ℝ) (k : Fin 8 → ℕ) (e : TransferEightCyclicCut T k)
    (q : (T → X) × (T → Y)) :
    (∏ t : T, W ((q.1 t,q.1 (t+1)),q.2 t)) =
      ∏ i : Fin 8, transferOpenBlockRaw W (k i) (transferEightPeriodicBlockData k e.index q i) := by
  classical
  calc
    _ = ∏ j : TransferEightBlockIndex k,
      W ((q.1 (e.index j),q.1 (e.index j+1)),q.2 (e.index j)) :=
      (e.index.prod_comp (fun t : T => W ((q.1 t,q.1 (t+1)),q.2 t))).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      unfold transferOpenBlockRaw
      apply Finset.prod_congr rfl
      intro j _
      rw [transferEightPeriodicBlockData_edge k e q i j]
      rfl

/-! ## A canonical cyclic cut in the actual ZMod time index -/

def transferEightCutTimeEquiv (k : Fin 8 → ℕ) (L : ℕ) [NeZero L]
    (h : (∑ i : Fin 8, (k i+1)) = L) : TransferEightBlockIndex k ≃ ZMod L :=
  (finSigmaFinEquiv.trans (finCongr h)).trans (ZMod.finEquiv L).toEquiv

private theorem transferEightFinEquiv_natCast (L : ℕ) [NeZero L] (j : Fin L) :
    ZMod.finEquiv L j = (j.val : ZMod L) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ L => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (L+1) j)).symm

theorem transferEightCutTimeEquiv_apply (k : Fin 8 → ℕ) (L : ℕ) [NeZero L]
    (h : (∑ i : Fin 8, (k i+1)) = L) (i : Fin 8) (j : Fin (k i+1)) :
    transferEightCutTimeEquiv k L h ⟨i,j⟩ =
      ((∑ l : Fin i.val, (k (Fin.castLE i.isLt.le l)+1)) + j.val : ℕ) := by
  change ZMod.finEquiv L (finCongr h (finSigmaFinEquiv ⟨i,j⟩)) = _
  rw [transferEightFinEquiv_natCast]
  exact congrArg (fun n : ℕ => (n : ZMod L))
    (finSigmaFinEquiv_apply (n := fun i : Fin 8 => k i+1) ⟨i,j⟩)

/-- There is an actual ordered cut whenever the eight positive block
lengths add to the period. The last boundary wraps modulo L. -/
def transferEightCanonicalCyclicCut (k : Fin 8 → ℕ) (L : ℕ) [NeZero L]
    (h : (∑ i : Fin 8, (k i+1)) = L) : TransferEightCyclicCut (ZMod L) k where
  index := transferEightCutTimeEquiv k L h
  internal := by
    intro i j
    rw [transferEightCutTimeEquiv_apply, transferEightCutTimeEquiv_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  boundary := by
    intro i
    have hL : ((k 0+1)+(k 1+1)+(k 2+1)+(k 3+1)+(k 4+1)+(k 5+1)+(k 6+1)+(k 7+1) : ℕ) = L := by
      rw [← h]
      simp [Fin.sum_univ_succ] <;> omega
    have hz : ((k 0+1 : ℕ) : ZMod L) + ((k 1+1 : ℕ) : ZMod L) + ((k 2+1 : ℕ) : ZMod L) + ((k 3+1 : ℕ) : ZMod L) + ((k 4+1 : ℕ) : ZMod L) + ((k 5+1 : ℕ) : ZMod L) + ((k 6+1 : ℕ) : ZMod L) + ((k 7+1 : ℕ) : ZMod L) = 0 := by
      rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hL, ZMod.natCast_self]
    push_cast at hz
    let offset (j : Fin 8) : ℕ :=
      ∑ l : Fin j.val, (k (Fin.castLE j.isLt.le l) + 1)
    have h0 : offset 0 = 0 := by
      change (∑ l : Fin 0, (k (Fin.castLE (by decide : 0 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h1 : offset 1 = (k 0+1) := by
      change (∑ l : Fin 1, (k (Fin.castLE (by decide : 1 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h2 : offset 2 = (k 0+1) + (k 1+1) := by
      change (∑ l : Fin 2, (k (Fin.castLE (by decide : 2 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h3 : offset 3 = (k 0+1) + (k 1+1) + (k 2+1) := by
      change (∑ l : Fin 3, (k (Fin.castLE (by decide : 3 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h4 : offset 4 = (k 0+1) + (k 1+1) + (k 2+1) + (k 3+1) := by
      change (∑ l : Fin 4, (k (Fin.castLE (by decide : 4 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h5 : offset 5 = (k 0+1) + (k 1+1) + (k 2+1) + (k 3+1) + (k 4+1) := by
      change (∑ l : Fin 5, (k (Fin.castLE (by decide : 5 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h6 : offset 6 = (k 0+1) + (k 1+1) + (k 2+1) + (k 3+1) + (k 4+1) + (k 5+1) := by
      change (∑ l : Fin 6, (k (Fin.castLE (by decide : 6 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h7 : offset 7 = (k 0+1) + (k 1+1) + (k 2+1) + (k 3+1) + (k 4+1) + (k 5+1) + (k 6+1) := by
      change (∑ l : Fin 7, (k (Fin.castLE (by decide : 7 ≤ 8) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have hstep (j : Fin 8) :
        (offset (j+1) : ZMod L) = (offset j : ZMod L) + (k j : ZMod L) + 1 := by
      fin_cases j
      · change (offset 1 : ZMod L) = (offset 0 : ZMod L) + (k 0 : ZMod L) + 1
        rw [h1, h0] <;> push_cast <;> ring
      · change (offset 2 : ZMod L) = (offset 1 : ZMod L) + (k 1 : ZMod L) + 1
        rw [h2, h1] <;> push_cast <;> ring
      · change (offset 3 : ZMod L) = (offset 2 : ZMod L) + (k 2 : ZMod L) + 1
        rw [h3, h2] <;> push_cast <;> ring
      · change (offset 4 : ZMod L) = (offset 3 : ZMod L) + (k 3 : ZMod L) + 1
        rw [h4, h3] <;> push_cast <;> ring
      · change (offset 5 : ZMod L) = (offset 4 : ZMod L) + (k 4 : ZMod L) + 1
        rw [h5, h4] <;> push_cast <;> ring
      · change (offset 6 : ZMod L) = (offset 5 : ZMod L) + (k 5 : ZMod L) + 1
        rw [h6, h5] <;> push_cast <;> ring
      · change (offset 7 : ZMod L) = (offset 6 : ZMod L) + (k 6 : ZMod L) + 1
        rw [h7, h6] <;> push_cast <;> ring
      · change (offset 0 : ZMod L) = (offset 7 : ZMod L) + (k 7 : ZMod L) + 1
        rw [h0, h7] <;> push_cast <;> linear_combination -hz
    rw [transferEightCutTimeEquiv_apply, transferEightCutTimeEquiv_apply]
    change ((offset (i+1) + 0 : ℕ) : ZMod L) =
      ((offset i + k i : ℕ) : ZMod L) + 1
    simpa only [Nat.add_zero, Nat.cast_add] using hstep i


/-! ## Coupled marks: exact finite-volume Fubini disintegration -/

def transferPeriodicEightSegmentMark {T X Y : Type*} (k : Fin 8 → ℕ)
    (e : TransferEightBlockIndex k ≃ T) (F : ∀ i : Fin 8, TransferOpenBlockData X Y (k i) → ℂ)
    (q : (T → X) × (T → Y)) : ℂ :=
  ∏ i : Fin 8, F i (transferEightPeriodicBlockData k e q i)

theorem transferEightGroupedBlockData_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (k : Fin 8 → ℕ) (i : Fin 8) :
    Measurable (fun q : TransferEightGroupedCycle X Y k => transferEightGroupedBlockData k q i) := by
  exact (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply (i+1)).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

/-- Closing eight independently integrated blocks recovers the *original*
periodic marked lattice integral. Marks are arbitrary within a block. -/
theorem transferPeriodicEightSegmentMark_integral_eq_kernels {T X Y : Type*}
    [Fintype T] [Add T] [One T] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : (X × X) × Y → ℝ) (hW : Measurable W)
    (b : ℝ) (hb : 0 ≤ b) (hW0 : ∀ z, 0 ≤ W z) (hWb : ∀ z, W z ≤ b)
    (k : Fin 8 → ℕ) (e : TransferEightCyclicCut T k)
    (F : ∀ i : Fin 8, TransferOpenBlockData X Y (k i) → ℂ)
    (hF : ∀ i, Measurable (F i))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i q, ‖F i q‖ ≤ M) :
    (∫ q : (T → X) × (T → Y),
      transferPeriodicEightSegmentMark k e.index F q *
        ((∏ t : T, W ((q.1 t,q.1 (t+1)),q.2 t)) : ℝ) ∂
        ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => ν))) =
      ∫ v : Fin 8 → X, ∏ i : Fin 8,
        transferOpenMarkedBlockKernel μ ν W (k i) (F i) (v i,v (i+1))
          ∂(Measure.pi fun _ : Fin 8 => μ) := by
  classical
  let σ := Measure.pi (fun _ : Fin 8 => μ)
  let τ := Measure.pi (fun i : Fin 8 => transferBlockInteriorPrior μ ν (k i))
  letI : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  letI : IsProbabilityMeasure τ := by dsimp [τ]; infer_instance
  letI : IsFiniteMeasure σ := inferInstance
  letI : IsFiniteMeasure τ := inferInstance
  letI : SFinite σ := inferInstance
  letI : SFinite τ := inferInstance
  letI : ∀ i : Fin 8, IsFiniteMeasure (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => inferInstance
  letI : ∀ i : Fin 8, SigmaFinite (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => IsFiniteMeasure.toSigmaFinite _
  let G : TransferEightGroupedCycle X Y k → ℂ := fun q =>
    ∏ i : Fin 8, F i (transferEightGroupedBlockData k q i) *
      (transferOpenBlockRaw W (k i) (transferEightGroupedBlockData k q i) : ℂ)
  have hm : Measurable G := by
    unfold G
    exact Finset.measurable_prod _ (fun i _ => ((hF i).comp (transferEightGroupedBlockData_measurable k i)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((transferOpenBlockRaw_measurable W hW (k i)).comp
          (transferEightGroupedBlockData_measurable k i))))
  have hi : Integrable G (σ.prod τ) := by
    refine (integrable_const (μ := σ.prod τ)
      (∏ i : Fin 8, M * b^(k i+1))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with q
    unfold G
    simp only [norm_prod, norm_mul, Complex.norm_real]
    exact Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i _ => mul_le_mul (hM i _) (transferOpenBlockRaw_norm_le W b hW0 hWb (k i) _)
        (norm_nonneg _) hM0)
  let E := transferEightGroupedCycleAssemble (X := X) (Y := Y) k e.index
  have hE := transferEightGroupedCycleAssemble_measurePreserving μ ν k e.index
  let H : (T → X) × (T → Y) → ℂ := fun q =>
    transferPeriodicEightSegmentMark k e.index F q *
      ((∏ t : T, W ((q.1 t,q.1 (t+1)),q.2 t)) : ℝ)
  calc
    _ = ∫ q : TransferEightGroupedCycle X Y k, H (E q) ∂(σ.prod τ) :=
      (hE.integral_comp' H).symm
    _ = ∫ q : TransferEightGroupedCycle X Y k, G q ∂(σ.prod τ) := by
      apply integral_congr_ae
      filter_upwards with q
      unfold H G transferPeriodicEightSegmentMark
      rw [transferEightPeriodicRawProduct_eq_blocks W k e (E q), Complex.ofReal_prod, Finset.prod_mul_distrib]
      simp only [E, transferEightPeriodicBlockData_assemble]
    _ = ∫ v, ∫ z, G (v,z) ∂τ ∂σ := integral_prod G hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      change (∫ z : (∀ i : Fin 8, TransferBlockInterior X Y (k i)),
        ∏ i : Fin 8, F i ((v i,v (i+1)),z i) *
          (transferOpenBlockRaw W (k i) ((v i,v (i+1)),z i) : ℂ)
          ∂(Measure.pi fun i : Fin 8 => transferBlockInteriorPrior μ ν (k i))) = _
      exact integral_fintype_prod_eq_prod
        (μ := fun i : Fin 8 => transferBlockInteriorPrior μ ν (k i))
        (fun i z => F i ((v i,v (i+1)),z) *
          (transferOpenBlockRaw W (k i) ((v i,v (i+1)),z) : ℂ))

/-! ## Specialize to the actual public Wilson law, not a proxy density -/

def wilsonPeriodicEightSegmentMark {g : GaugeGroup} {s : RectangularSides}
    (k : Fin 8 → ℕ) (e : TransferEightCyclicCut (TransferTimeIndex s) k)
    (F : ∀ i : Fin 8, WilsonOpenBlockData g s (k i) → ℂ)
    (U : RectangularConfiguration g s) : ℂ :=
  transferPeriodicEightSegmentMark k e.index F (transferSpatialLayers U,transferTemporalLayers U)

/-- Exact normalized expectation for the explicit product of eight
coupled block marks in the public periodic finite-volume law. -/
theorem wilsonPublicEightSegmentMark_integral_eq_kernels {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k : Fin 8 → ℕ)
    (e : TransferEightCyclicCut (TransferTimeIndex (cubeSides (C.period p * C.denominator N))) k)
    (F : ∀ i : Fin 8, WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) (k i) → ℂ)
    (hF : ∀ i, Measurable (F i)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i q, ‖F i q‖ ≤ M) :
    let s := cubeSides (C.period p * C.denominator N)
    (∫ U, wilsonPeriodicEightSegmentMark k e F U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ v : Fin 8 → TransferSpatialLinks g s, ∏ i : Fin 8,
          wilsonOpenMarkedBlockKernel C N p s (k i) (F i) (v i,v (i+1))
          ∂(Measure.pi fun _ : Fin 8 => transferSpatialPrior C s) := by
  let s := cubeSides (C.period p * C.denominator N)
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  dsimp only
  rw [wilsonPublicIntegral_eq_layerRaw C N p hβ, rectangularWilsonPartition_eq_traceMoment]
  congr 1
  calc
    _ = ∫ q : TransferLayerPair g s,
      transferPeriodicEightSegmentMark k e.index F q * (transferPublicRawProduct C N p s q : ℂ)
      ∂transferLayerPrior C s := by
      apply integral_congr_ae
      filter_upwards with q
      -- Pin both implicit side lengths to s; use the inverse law of
      -- the verified full link equivalence, rather than rewriting projections.
      change transferPeriodicEightSegmentMark k e.index F
          ((transferLinkEquiv g s) ((transferLinkEquiv g s).symm q)) *
            (transferPublicRawProduct C N p s q : ℂ) =
        transferPeriodicEightSegmentMark k e.index F q * (transferPublicRawProduct C N p s q : ℂ)
      exact congrArg (fun z : TransferLayerPair g s =>
        transferPeriodicEightSegmentMark k e.index F z * (transferPublicRawProduct C N p s q : ℂ))
        ((transferLinkEquiv g s).apply_symm_apply q)
    _ = _ := by
      exact transferPeriodicEightSegmentMark_integral_eq_kernels
        (transferSpatialPrior C s) (transferTemporalPrior C s)
        (fun q => wilsonOneStepRawWeight (C.beta N p) q.1.1 q.1.2 q.2)
        (wilsonOpenBlockRawStep_measurable (C.beta N p) s)
        (Real.exp (|C.beta N p| * transferKernelEnergyBound s)) (Real.exp_pos _).le
        (fun q => (Real.exp_pos _).le.trans
          (wilsonOneStepRawWeight_bounds (C.beta N p) q.1.1 q.1.2 q.2).1)
        (fun q => (wilsonOneStepRawWeight_bounds (C.beta N p) q.1.1 q.1.2 q.2).2)
        k e F hF M hM0 hM


/-! ## Close the actual eight-segment cycle -/

private theorem transferComplexEightProduct_integrable {X D : Type*}
    [MeasurableSpace X] [MeasurableSpace D]
    (ρ : Measure D) [IsFiniteMeasure ρ]
    (K : Fin 8 → X × X → ℂ) (hK : ∀ i, Measurable (K i))
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ i q, ‖K i q‖ ≤ b)
    (f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : D → X)
    (h₀ : Measurable f₀) (h₁ : Measurable f₁)
    (h₂ : Measurable f₂) (h₃ : Measurable f₃)
    (h₄ : Measurable f₄) (h₅ : Measurable f₅)
    (h₆ : Measurable f₆) (h₇ : Measurable f₇) :
    Integrable (fun d => (K 0 (f₀ d,f₁ d) * (K 1 (f₁ d,f₂ d) * (K 2 (f₂ d,f₃ d) * (K 3 (f₃ d,f₄ d) * (K 4 (f₄ d,f₅ d) * (K 5 (f₅ d,f₆ d) * (K 6 (f₆ d,f₇ d) * K 7 (f₇ d,f₀ d))))))))) ρ := by
  have hm := (((hK 0).comp (h₀.prodMk h₁))).mul ((((hK 1).comp (h₁.prodMk h₂))).mul ((((hK 2).comp (h₂.prodMk h₃))).mul ((((hK 3).comp (h₃.prodMk h₄))).mul ((((hK 4).comp (h₄.prodMk h₅))).mul ((((hK 5).comp (h₅.prodMk h₆))).mul ((((hK 6).comp (h₆.prodMk h₇))).mul (((hK 7).comp (h₇.prodMk h₀)))))))))
  refine (integrable_const (μ := ρ) ((b * (b * (b * (b * (b * (b * (b * b))))))))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with d
  simp only [norm_mul]
  exact mul_le_mul (hB 0 _) (mul_le_mul (hB 1 _) (mul_le_mul (hB 2 _) (mul_le_mul (hB 3 _) (mul_le_mul (hB 4 _) (mul_le_mul (hB 5 _) (mul_le_mul (hB 6 _) ((hB 7 _)) (norm_nonneg _) hb) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) hb) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))) hb) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))))) hb) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))))))) hb

theorem transferComplexEightCycle_eq_convolution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Fin 8 → X × X → ℂ) (hK : ∀ i, Measurable (K i))
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ i q, ‖K i q‖ ≤ b) :
    (∫ v : Fin 8 → X, ∏ i : Fin 8, K i (v i,v (i+1))
      ∂(Measure.pi fun _ : Fin 8 => μ)) =
      ∫ q, K 0 (q.2,q.1) * transferComplexKernelConvolution μ (K 1) (transferComplexKernelConvolution μ (K 2) (transferComplexKernelConvolution μ (K 3) (transferComplexKernelConvolution μ (K 4) (transferComplexKernelConvolution μ (K 5) (transferComplexKernelConvolution μ (K 6) (K 7)))))) q ∂(μ.prod μ) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := inferInstance
  letI : SFinite μ := inferInstance
  let P (w x y z u v₅ v₆ v₇ : X) := (K 0 (w,x) * (K 1 (x,y) * (K 2 (y,z) * (K 3 (z,u) * (K 4 (u,v₅) * (K 5 (v₅,v₆) * (K 6 (v₆,v₇) * K 7 (v₇,w))))))))
  let L7 := K 7
  let L6 := transferComplexKernelConvolution μ (K 6) L7
  let L5 := transferComplexKernelConvolution μ (K 5) L6
  let L4 := transferComplexKernelConvolution μ (K 4) L5
  let L3 := transferComplexKernelConvolution μ (K 3) L4
  let L2 := transferComplexKernelConvolution μ (K 2) L3
  let L1 := transferComplexKernelConvolution μ (K 1) L2
  let Q : X × X → ℂ := fun q => K 0 (q.2,q.1) * L1 q
  have hm7 : Measurable L7 := hK 7
  have hb7 (q : X × X) : ‖L7 q‖ ≤ b := hB 7 q
  have hm6 : Measurable L6 := transferComplexKernelConvolution_measurable μ _ _ (hK 6) hm7
  have hb6 (q : X × X) : ‖L6 q‖ ≤ (b * b) := transferComplexKernelConvolution_norm_le μ _ _ b (b) hb (hB 6) hb7 q
  have hm5 : Measurable L5 := transferComplexKernelConvolution_measurable μ _ _ (hK 5) hm6
  have hb5 (q : X × X) : ‖L5 q‖ ≤ (b * (b * b)) := transferComplexKernelConvolution_norm_le μ _ _ b ((b * b)) hb (hB 5) hb6 q
  have hm4 : Measurable L4 := transferComplexKernelConvolution_measurable μ _ _ (hK 4) hm5
  have hb4 (q : X × X) : ‖L4 q‖ ≤ (b * (b * (b * b))) := transferComplexKernelConvolution_norm_le μ _ _ b ((b * (b * b))) hb (hB 4) hb5 q
  have hm3 : Measurable L3 := transferComplexKernelConvolution_measurable μ _ _ (hK 3) hm4
  have hb3 (q : X × X) : ‖L3 q‖ ≤ (b * (b * (b * (b * b)))) := transferComplexKernelConvolution_norm_le μ _ _ b ((b * (b * (b * b)))) hb (hB 3) hb4 q
  have hm2 : Measurable L2 := transferComplexKernelConvolution_measurable μ _ _ (hK 2) hm3
  have hb2 (q : X × X) : ‖L2 q‖ ≤ (b * (b * (b * (b * (b * b))))) := transferComplexKernelConvolution_norm_le μ _ _ b ((b * (b * (b * (b * b))))) hb (hB 2) hb3 q
  have hm1 : Measurable L1 := transferComplexKernelConvolution_measurable μ _ _ (hK 1) hm2
  have hb1 (q : X × X) : ‖L1 q‖ ≤ (b * (b * (b * (b * (b * (b * b)))))) := transferComplexKernelConvolution_norm_le μ _ _ b ((b * (b * (b * (b * (b * b)))))) hb (hB 1) hb2 q
  have hmQ : Measurable Q := ((hK 0).comp measurable_swap).mul hm1
  have hiQ : Integrable Q (μ.prod μ) := by
    refine (integrable_const (μ := μ.prod μ) ((b * (b * (b * (b * (b * (b * (b * b))))))))).mono' hmQ.aestronglyMeasurable ?_
    filter_upwards with q
    unfold Q
    rw [norm_mul]
    exact mul_le_mul (hB 0 _) (hb1 q) (norm_nonneg _) hb
  calc
    _ = ∫ v : Fin 8 → X, P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∂(Measure.pi fun _ : Fin 8 => μ) := by
      apply integral_congr_ae
      filter_upwards with v
      simp [Fin.prod_univ_succ, P]
    _ = ∫ w, ∫ v : Fin 7 → X, P w (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ∂(Measure.pi fun _ : Fin 7 => μ) ∂μ := by
      exact transferComplexFinHeadTail_integral μ 7 (fun q => P q.1 (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5) (q.2 6))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_fst ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply 1).comp measurable_snd) ((measurable_pi_apply 2).comp measurable_snd) ((measurable_pi_apply 3).comp measurable_snd) ((measurable_pi_apply 4).comp measurable_snd) ((measurable_pi_apply 5).comp measurable_snd) ((measurable_pi_apply 6).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ v : Fin 6 → X, P w x (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) ∂(Measure.pi fun _ : Fin 6 => μ) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      exact transferComplexFinHeadTail_integral μ 6 (fun q => P w q.1 (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4) (q.2 5))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply 1).comp measurable_snd) ((measurable_pi_apply 2).comp measurable_snd) ((measurable_pi_apply 3).comp measurable_snd) ((measurable_pi_apply 4).comp measurable_snd) ((measurable_pi_apply 5).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ v : Fin 5 → X, P w x y (v 0) (v 1) (v 2) (v 3) (v 4) ∂(Measure.pi fun _ : Fin 5 => μ) ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      exact transferComplexFinHeadTail_integral μ 5 (fun q => P w x q.1 (q.2 0) (q.2 1) (q.2 2) (q.2 3) (q.2 4))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_const measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply 1).comp measurable_snd) ((measurable_pi_apply 2).comp measurable_snd) ((measurable_pi_apply 3).comp measurable_snd) ((measurable_pi_apply 4).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ z, ∫ v : Fin 4 → X, P w x y z (v 0) (v 1) (v 2) (v 3) ∂(Measure.pi fun _ : Fin 4 => μ) ∂μ ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      exact transferComplexFinHeadTail_integral μ 4 (fun q => P w x y q.1 (q.2 0) (q.2 1) (q.2 2) (q.2 3))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_const measurable_const measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply 1).comp measurable_snd) ((measurable_pi_apply 2).comp measurable_snd) ((measurable_pi_apply 3).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ z, ∫ u, ∫ v : Fin 3 → X, P w x y z u (v 0) (v 1) (v 2) ∂(Measure.pi fun _ : Fin 3 => μ) ∂μ ∂μ ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with z
      exact transferComplexFinHeadTail_integral μ 3 (fun q => P w x y z q.1 (q.2 0) (q.2 1) (q.2 2))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_const measurable_const measurable_const measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply 1).comp measurable_snd) ((measurable_pi_apply 2).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ z, ∫ u, ∫ v₅, ∫ v : Fin 2 → X, P w x y z u v₅ (v 0) (v 1) ∂(Measure.pi fun _ : Fin 2 => μ) ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with u
      exact transferComplexFinHeadTail_integral μ 2 (fun q => P w x y z u q.1 (q.2 0) (q.2 1))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_const measurable_const measurable_const measurable_const measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd) ((measurable_pi_apply 1).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ z, ∫ u, ∫ v₅, ∫ v₆, ∫ v : Fin 1 → X, P w x y z u v₅ v₆ (v 0) ∂(Measure.pi fun _ : Fin 1 => μ) ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with u
      apply integral_congr_ae
      filter_upwards with v₅
      exact transferComplexFinHeadTail_integral μ 1 (fun q => P w x y z u v₅ q.1 (q.2 0))
        (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
          measurable_const measurable_const measurable_const measurable_const measurable_const measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ z, ∫ u, ∫ v₅, ∫ v₆, ∫ v₇, P w x y z u v₅ v₆ v₇ ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with z
      apply integral_congr_ae
      filter_upwards with u
      apply integral_congr_ae
      filter_upwards with v₅
      apply integral_congr_ae
      filter_upwards with v₆
      calc
        _ = ∫ v₇, ∫ _v : Fin 0 → X, P w x y z u v₅ v₆ v₇ ∂(Measure.pi fun _ : Fin 0 => μ) ∂μ := by
          exact transferComplexFinHeadTail_integral μ 0 (fun q => P w x y z u v₅ v₆ q.1)
            (transferComplexEightProduct_integrable _ K hK b hb hB _ _ _ _ _ _ _ _
              measurable_const measurable_const measurable_const measurable_const measurable_const measurable_const measurable_const measurable_fst)
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with v₇
          simp [integral_const, measureReal_def]
    _ = ∫ w, ∫ x, Q (x,w) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      simp only [P, Q, L1, L2, L3, L4, L5, L6, L7, transferComplexKernelConvolution, integral_const_mul]
    _ = _ := (integral_prod_symm Q hiQ).symm

theorem wilsonPublicEightSegmentMark_integral_eq_convolution {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k : Fin 8 → ℕ)
    (e : TransferEightCyclicCut (TransferTimeIndex (cubeSides (C.period p * C.denominator N))) k)
    (F : ∀ i : Fin 8, WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) (k i) → ℂ)
    (hF : ∀ i, Measurable (F i)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i q, ‖F i q‖ ≤ M) :
    let s := cubeSides (C.period p * C.denominator N)
    let μ := transferSpatialPrior C s
    let K := fun i : Fin 8 => wilsonOpenMarkedBlockKernel C N p s (k i) (F i)
    (∫ U, wilsonPeriodicEightSegmentMark k e F U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, K 0 (q.2,q.1) * transferComplexKernelConvolution μ (K 1) (transferComplexKernelConvolution μ (K 2) (transferComplexKernelConvolution μ (K 3) (transferComplexKernelConvolution μ (K 4) (transferComplexKernelConvolution μ (K 5) (transferComplexKernelConvolution μ (K 6) (K 7)))))) q ∂(μ.prod μ) := by
  let s := cubeSides (C.period p * C.denominator N)
  let μ := transferSpatialPrior C s
  let K := fun i : Fin 8 => wilsonOpenMarkedBlockKernel C N p s (k i) (F i)
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  let d := fun i : Fin 8 => M *
    (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(k i+1)
  have hd (i : Fin 8) : 0 ≤ d i := mul_nonneg hM0 (pow_nonneg (Real.exp_pos _).le _)
  have hbound (i : Fin 8) (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
      ‖K i q‖ ≤ ∑ j : Fin 8, d j := by
    calc
      _ ≤ M * wilsonTransferKernelChain C N p s (k i) q :=
        wilsonOpenMarkedBlockKernel_norm_le C N p s (k i) (F i) M (hM i) q
      _ ≤ d i := by
        apply mul_le_mul_of_nonneg_left _ hM0
        have hn := wilsonTransferKernelChain_norm_le C N p s (k i) q
        rw [Real.norm_eq_abs] at hn
        exact (le_abs_self _).trans hn
      _ ≤ _ := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
  dsimp only
  rw [wilsonPublicEightSegmentMark_integral_eq_kernels C N p hβ k e F hF M hM0 hM]
  congr 1
  exact transferComplexEightCycle_eq_convolution μ K
    (fun i => wilsonOpenMarkedBlockKernel_measurable C N p s (k i) (F i) (hF i))
    (∑ j : Fin 8, d j) (Finset.sum_nonneg (fun i _ => hd i)) hbound


/-! ## Specialize the eight segments to the same-period fourth moment -/

/-- The marked blocks are reflected, ordinary, reflected, ordinary,
with four unmarked gaps. As in the earlier block convention, length
index k denotes k+1 edges. -/
def wilsonFourthMomentBlocks {g : GaugeGroup} {s : RectangularSides}
    (k n c d : ℕ) (F : WilsonOpenBlockData g s k → ℂ) :
    Fin 8 → (Σ j : ℕ, WilsonOpenBlockData g s j → ℂ) :=
  Fin.cases ⟨k, wilsonReflectedBlockMark k F⟩
    (Fin.cases ⟨n, fun _ => 1⟩
      (Fin.cases ⟨k, F⟩
        (Fin.cases ⟨c, fun _ => 1⟩
          (Fin.cases ⟨k, wilsonReflectedBlockMark k F⟩
            (Fin.cases ⟨n, fun _ => 1⟩
              (Fin.cases ⟨k, F⟩ (fun _ => ⟨d, fun _ => 1⟩)))))))

theorem wilsonFourthMomentBlocks_measurable {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) (k n c d : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hF : Measurable F) (i : Fin 8) :
    Measurable (wilsonFourthMomentBlocks k n c d F i).2 := by
  fin_cases i
  · exact wilsonReflectedBlockMark_measurable C s k F hF
  · exact measurable_const
  · exact hF
  · exact measurable_const
  · exact wilsonReflectedBlockMark_measurable C s k F hF
  · exact measurable_const
  · exact hF
  · exact measurable_const

theorem wilsonFourthMomentBlocks_norm_le {g : GaugeGroup} {s : RectangularSides}
    (k n c d : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (M : ℝ) (hM : ∀ q, ‖F q‖ ≤ M) (i : Fin 8)
    (q : WilsonOpenBlockData g s (wilsonFourthMomentBlocks k n c d F i).1) :
    ‖(wilsonFourthMomentBlocks k n c d F i).2 q‖ ≤ max M 1 := by
  revert q
  fin_cases i <;> intro q
  · exact (wilsonReflectedBlockMark_norm_le k F M hM q).trans (le_max_left _ _)
  · change ‖(1 : ℂ)‖ ≤ max M 1
    rw [norm_one]
    exact le_max_right _ _
  · exact (hM q).trans (le_max_left _ _)
  · change ‖(1 : ℂ)‖ ≤ max M 1
    rw [norm_one]
    exact le_max_right _ _
  · exact (wilsonReflectedBlockMark_norm_le k F M hM q).trans (le_max_left _ _)
  · change ‖(1 : ℂ)‖ ≤ max M 1
    rw [norm_one]
    exact le_max_right _ _
  · exact (hM q).trans (le_max_left _ _)
  · change ‖(1 : ℂ)‖ ≤ max M 1
    rw [norm_one]
    exact le_max_right _ _

theorem wilsonFourthMomentBlocks_length {g : GaugeGroup} {s : RectangularSides}
    (k n c d : ℕ) (F : WilsonOpenBlockData g s k → ℂ) :
    (∑ i : Fin 8, ((wilsonFourthMomentBlocks k n c d F i).1 + 1)) =
      2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) := by
  simp [Fin.sum_univ_succ, wilsonFourthMomentBlocks] <;> omega

def wilsonFourthMomentCut {g : GaugeGroup} {s : RectangularSides}
    (k n c d : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = (s timeAxis).val) :
    TransferEightCyclicCut (TransferTimeIndex s)
      (fun i => (wilsonFourthMomentBlocks k n c d F i).1) := by
  letI : NeZero (s timeAxis).val := ⟨Nat.ne_of_gt (s timeAxis).pos⟩
  exact transferEightCanonicalCyclicCut _ (s timeAxis).val
    ((wilsonFourthMomentBlocks_length k n c d F).trans hL)

/-- Four marks on the actual periodic link configuration, not a
new measure or an abstract spectral observable. -/
def wilsonFourthMomentObservable {g : GaugeGroup} {s : RectangularSides}
    (k n c d : ℕ) (F : WilsonOpenBlockData g s k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = (s timeAxis).val) :
    RectangularConfiguration g s → ℂ :=
  wilsonPeriodicEightSegmentMark _ (wilsonFourthMomentCut k n c d F hL)
    (fun i => (wilsonFourthMomentBlocks k n c d F i).2)

/-- The public four-mark observable written with the original
open-block kernels and the original partition trace. -/
theorem wilsonFourthMoment_integral_eq_convolution {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val) :
    let s := cubeSides (C.period p*C.denominator N)
    let μ := transferSpatialPrior C s
    let Kr := wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F)
    let K := wilsonOpenMarkedBlockKernel C N p s k F
    let J (a : ℕ) := fun q => (wilsonTransferKernelChain C N p s a q : ℂ)
    (∫ U, wilsonFourthMomentObservable k n c d F hL U
      ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, Kr (q.2,q.1) * transferComplexKernelConvolution μ (J n)
          (transferComplexKernelConvolution μ K
            (transferComplexKernelConvolution μ (J c)
              (transferComplexKernelConvolution μ Kr
                (transferComplexKernelConvolution μ (J n)
                  (transferComplexKernelConvolution μ K (J d)))))) q ∂(μ.prod μ) := by
  let s := cubeSides (C.period p*C.denominator N)
  let μ := transferSpatialPrior C s
  let G := wilsonFourthMomentBlocks k n c d F
  let Kr := wilsonOpenMarkedBlockKernel C N p s k (wilsonReflectedBlockMark k F)
  let K := wilsonOpenMarkedBlockKernel C N p s k F
  let J₀ (a : ℕ) := wilsonOpenMarkedBlockKernel C N p s a (fun _ => 1)
  let J (a : ℕ) := fun q => (wilsonTransferKernelChain C N p s a q : ℂ)
  have h := wilsonPublicEightSegmentMark_integral_eq_convolution C N p hβ
    (fun i => (G i).1) (wilsonFourthMomentCut k n c d F hL)
    (fun i => (G i).2) (wilsonFourthMomentBlocks_measurable C s k n c d F hF)
    (max M 1) (zero_le_one.trans (le_max_right M 1))
    (wilsonFourthMomentBlocks_norm_le k n c d F M hM)
  have hgap (a : ℕ) : J₀ a = J a := by
    funext q
    exact wilsonOpenMarkedBlockKernel_one C N p s a q
  change (∫ U, wilsonFourthMomentObservable k n c d F hL U
      ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, Kr (q.2,q.1) * transferComplexKernelConvolution μ (J₀ n)
          (transferComplexKernelConvolution μ K
            (transferComplexKernelConvolution μ (J₀ c)
              (transferComplexKernelConvolution μ Kr
                (transferComplexKernelConvolution μ (J₀ n)
                  (transferComplexKernelConvolution μ K (J₀ d)))))) q ∂(μ.prod μ) at h
  rw [hgap n, hgap c, hgap d] at h
  exact h

/-- The self-adjoint composite used in the unnormalized periodic
trace follows just from symmetry of the transfer operator. -/
theorem transferFourthComposite_selfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T B : H →L[ℂ] H) (n : ℕ) (hT : T.adjoint = T) :
    (transferThermalCompositeMark T B n).adjoint =
      transferThermalCompositeMark T B n := by
  have hsym (x y : H) : inner ℂ (T x) y = inner ℂ x (T y) := by
    rw [← T.adjoint_inner_right, hT]
  have hp (m : ℕ) (x y : H) : inner ℂ ((T^m) x) y = inner ℂ x ((T^m) y) := by
    induction m generalizing x y with
    | zero => simp only [pow_zero, one_apply_eq_self]
    | succ m ih =>
      calc
        _ = inner ℂ (T ((T^m) x)) y := by rw [pow_succ'] <;> rfl
        _ = inner ℂ ((T^m) x) (T y) := hsym _ _
        _ = inner ℂ x ((T^m) (T y)) := ih x (T y)
        _ = _ := by rw [pow_succ] <;> rfl
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  change inner ℂ (B.adjoint ((T^n) (B f))) g =
    inner ℂ f (B.adjoint ((T^n) (B g)))
  rw [B.adjoint_inner_left, B.adjoint_inner_right, hp]

/-- Actual unnormalized trace of the four separated block marks. -/
theorem wilsonFourthMoment_trace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p*C.denominator N)))) :
    let s := cubeSides (C.period p*C.denominator N)
    let B := wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM
    let T := wilsonTransferOperator C N p s
    let G := transferThermalCompositeMark T B (n+1)
    HasSum (fun i => ⟪b i, G.adjoint ((T^(c+1)) (G ((T^(d+1)) (b i))))⟫_ℂ)
      ((wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ) *
        ∫ U, wilsonFourthMomentObservable k n c d F hL U
        ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar) := by
  let s := cubeSides (C.period p*C.denominator N)
  let μ := transferSpatialPrior C s
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  let B := wilsonRealizedMarkedKernel C N p s k F hF M hM0 hM
  let R := wilsonRealizedMarkedKernel C N p s k (wilsonReflectedBlockMark k F)
    (wilsonReflectedBlockMark_measurable C s k F hF) M hM0
    (wilsonReflectedBlockMark_norm_le k F M hM)
  let A := wilsonRealizedGapKernel C N p s n
  let Cgap := wilsonRealizedGapKernel C N p s c
  let Dgap := wilsonRealizedGapKernel C N p s d
  let V := TransferRealizedComplexKernel.comp μ A
    (TransferRealizedComplexKernel.comp μ B
      (TransferRealizedComplexKernel.comp μ Cgap
        (TransferRealizedComplexKernel.comp μ R
          (TransferRealizedComplexKernel.comp μ A
            (TransferRealizedComplexKernel.comp μ B Dgap)))))
  let T := wilsonTransferOperator C N p s
  let G := transferThermalCompositeMark T B.op (n+1)
  have hR : R.op = B.op.adjoint :=
    wilsonOpenMarkedBlockOperator_reflect C N p s k F hF M hM0 hM
  have hT : T.adjoint = T := by
    change IsSelfAdjoint T
    exact wilsonTransferOperator_selfAdjoint C N p s
  have hG : G.adjoint = G :=
    transferFourthComposite_selfAdjoint T B.op (n+1) hT
  have hterm (i : I) : ⟪b i, B.op.adjoint (V.op (b i))⟫_ℂ =
      ⟪b i, G.adjoint ((T^(c+1)) (G ((T^(d+1)) (b i))))⟫_ℂ := by
    change ⟪b i, B.op.adjoint ((T^(n+1)) (B.op ((T^(c+1))
      (R.op ((T^(n+1)) (B.op ((T^(d+1)) (b i))))))))⟫_ℂ = _
    rw [hR, hG] <;> rfl
  have hs := TransferRealizedComplexKernel.adjointProduct_hasSum μ B V b
  have h := wilsonFourthMoment_integral_eq_convolution C N p hβ
    k n c d F hF M hM hL
  have he (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
      R.kernel (q.2,q.1) = conj (B.kernel q) :=
    wilsonOpenMarkedBlockKernel_reflect C N p s k F q.2 q.1
  have h' : (∫ U, wilsonFourthMomentObservable k n c d F hL U
      ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, R.kernel (q.2,q.1) * V.kernel q ∂(μ.prod μ) := h
  have hz : 0 < wilsonTransferTraceMoment C N p s (s timeAxis).val := by
    rw [← rectangularWilsonPartition_eq_traceMoment]
    exact rectangularWilsonPartition_pos_of_beta_nonneg C N p s hβ
  have hz' : (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hz)
  change HasSum (fun i => ⟪b i, G.adjoint ((T^(c+1)) (G ((T^(d+1)) (b i))))⟫_ℂ)
    ((wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ) *
      ∫ U, wilsonFourthMomentObservable k n c d F hL U
        ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar)
  rw [h', ← mul_assoc, mul_inv_cancel₀ hz', one_mul]
  simpa only [he, hterm] using hs

/-! ## Normalize all four insertions and identify Stage 9N's Q -/

theorem transferAdjoint_real_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : H →L[ℂ] H) (t : ℝ) :
    (((t : ℂ) • B).adjoint) = (t : ℂ) • B.adjoint := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, B.adjoint_inner_left]

/-- A composite block has 2b+n edges. Its normalization must count
the two marked blocks, not merely their interior gap. -/
theorem transferFourthComposite_real_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T B : H →L[ℂ] H) (t : ℝ) (k n : ℕ) :
    transferThermalCompositeMark ((t : ℂ) • T) (((t^k : ℝ) : ℂ) • B) n =
      ((t^(k+n+k) : ℝ) : ℂ) • transferThermalCompositeMark T B n := by
  -- Explicit complex scalar on both sides, including the adjoint.
  have hpow : (((t : ℂ) • T)^n) = ((t^n : ℝ) : ℂ) • T^n := by
    rw [smul_pow, Complex.ofReal_pow]
  ext v
  change (((((t^k : ℝ) : ℂ) • B).adjoint)
    ((((t : ℂ) • T)^n) ((((t^k : ℝ) : ℂ) • B) v))) = _
  rw [transferAdjoint_real_smul, hpow]
  simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul,
    ← Complex.ofReal_mul, ← pow_add, transferThermalCompositeMark,
    ContinuousLinearMap.comp_apply, Nat.add_assoc]


/-- The normalized actual four-mark trace with the original full
period. The lambda normalization includes all four marked lengths. -/
theorem wilsonFourthMoment_normalizedTrace_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k n c d : ℕ) (leading : ℝ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p*C.denominator N)))) :
    let s := cubeSides (C.period p*C.denominator N)
    let P := wilsonNormalizedTransfer C N p leading
    let B := wilsonNormalizedMarkedPairOperator C N p k leading F hF M hM0 hM
    let G := transferThermalCompositeMark P B (n+1)
    let Z := wilsonTransferTraceMoment C N p s (s timeAxis).val / leading^(s timeAxis).val
    HasSum (fun i => ⟪b i, G.adjoint ((P^(c+1)) (G ((P^(d+1)) (b i))))⟫_ℂ)
      ((Z : ℂ) * ∫ U, wilsonFourthMomentObservable k n c d F hL U
        ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar) := by
  let s := cubeSides (C.period p*C.denominator N)
  let T := wilsonTransferOperator C N p s
  let B₀ := wilsonOpenMarkedBlockOperator C N p s k F hF M hM0 hM
  let B := wilsonNormalizedMarkedPairOperator C N p k leading F hF M hM0 hM
  let P := wilsonNormalizedTransfer C N p leading
  let G₀ := transferThermalCompositeMark T B₀ (n+1)
  let G := transferThermalCompositeMark P B (n+1)
  let t := leading⁻¹
  let ell := (k+1)+(n+1)+(k+1)
  have hp (r : ℕ) : P^r = ((t^r : ℝ) : ℂ) • T^r := by
    change (((t : ℂ) • T)^r) = _
    rw [smul_pow, Complex.ofReal_pow]
  have hG : G = ((t^ell : ℝ) : ℂ) • G₀ :=
    transferFourthComposite_real_smul T B₀ t (k+1) (n+1)
  have hlen : ell+ell+(c+1)+(d+1) = (s timeAxis).val := by
    change 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = (s timeAxis).val at hL
    dsimp [ell]
    omega
  have hterm (i : I) :
      ⟪b i, G.adjoint ((P^(c+1)) (G ((P^(d+1)) (b i))))⟫_ℂ =
        ((t^(s timeAxis).val : ℝ) : ℂ) *
          ⟪b i, G₀.adjoint ((T^(c+1)) (G₀ ((T^(d+1)) (b i))))⟫_ℂ := by
    rw [hp (c+1), hp (d+1), hG, transferPairedTrace_real_smul,
      ← pow_add, ← pow_add, ← pow_add, hlen]
  let Z₀ := wilsonTransferTraceMoment C N p s (s timeAxis).val
  let E : ℂ := ∫ U, wilsonFourthMomentObservable k n c d F hL U
    ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar
  have hs := (wilsonFourthMoment_trace_hasSum C N p hβ k n c d F hF M hM0 hM hL b).mul_left
    ((t^(s timeAxis).val : ℝ) : ℂ)
  change HasSum (fun i => ((t^(s timeAxis).val : ℝ) : ℂ) *
      ⟪b i, G₀.adjoint ((T^(c+1)) (G₀ ((T^(d+1)) (b i))))⟫_ℂ)
    (((t^(s timeAxis).val : ℝ) : ℂ) * ((Z₀ : ℂ) * E)) at hs
  change HasSum (fun i => ⟪b i, G.adjoint ((P^(c+1)) (G ((P^(d+1)) (b i))))⟫_ℂ)
    (((Z₀ / leading^(s timeAxis).val : ℝ) : ℂ) * E)
  have hvalue : ((t^(s timeAxis).val : ℝ) : ℂ) * ((Z₀ : ℂ) * E) =
      ((Z₀ / leading^(s timeAxis).val : ℝ) : ℂ) * E := by
    simp only [t, inv_pow, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  rw [hvalue] at hs
  simpa only [hterm] using hs

/-- Real public four-mark expectation, at the same cutoff and period. -/
def wilsonPublicFourthMomentReal {g : GaugeGroup}
    (C : WilsonFamily g) (N p k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val) : ℝ :=
  (∫ U, wilsonFourthMomentObservable k n c d F hL U
    ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar).re

/-- This is the exact identification of the Q in verified Stage 9N with
the original, positive-period Wilson marked expectation. No bound on
the supremum norm as the cutoff varies is used. -/
theorem wilsonPublicFourthMoment_eq_transferMoment {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p*C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p*C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let s := cubeSides (C.period p*C.denominator N)
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    let Z := wilsonTransferTraceMoment C N p s (s timeAxis).val / (ev i)^(s timeAxis).val
    transferThermalFourthMoment P B b (fun q => ev q/ev i) (n+1) (c+1) (d+1) Z =
      wilsonPublicFourthMomentReal C N p k n c d F hL := by
  let s := cubeSides (C.period p*C.denominator N)
  letI : Countable I := wilsonTransferBasis_countable C s b
  let P := wilsonNormalizedTransfer C N p (ev i)
  let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
  let r : I → ℝ := fun q => ev q / ev i
  let L := (s timeAxis).val
  let Z := wilsonTransferTraceMoment C N p s L / (ev i)^L
  let G := transferThermalCompositeMark P B (n+1)
  let Q := transferThermalFourthMoment P B b r (n+1) (c+1) (d+1) Z
  let E := wilsonPublicFourthMomentReal C N p k n c d F hL
  have hZ₀ : 0 < wilsonTransferTraceMoment C N p s L := by
    rw [← rectangularWilsonPartition_eq_traceMoment]
    exact rectangularWilsonPartition_pos_of_beta_nonneg C N p s hβ
  have hZ : 0 < Z := div_pos hZ₀ (pow_pos hi L)
  have hr (q : I) : 0 ≤ r q := div_nonneg (hn q) hi.le
  have hr1 (q : I) : r q ≤ 1 := (div_le_one hi).mpr (hmax q)
  have hPe (q : I) : P (b q) = (r q : ℂ) • b q :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev q) (b q) (he q)
  have hd : Summable (fun q => (r q)^(d+1)) := by
    have hs := (wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b ev he
      (d+1) (by omega)).div_const ((ev i)^(d+1))
    have hs' : HasSum (fun q => (r q)^(d+1))
        (wilsonTransferTraceMoment C N p s (d+1) / (ev i)^(d+1)) := by
      simpa only [r, div_pow] using hs
    exact hs'.summable
  have hq := (transferThermalFourthMoment_controlsSquares P B b r
    (n+1) (c+1) (d+1) Z hZ hPe hr hr1 hd).1
  have hs := Complex.hasSum_re
    (wilsonFourthMoment_normalizedTrace_hasSum C N p hβ k n c d
      (ev i) F hF M hM0 hM hL b)
  have hE : HasSum (fun q => (inner ℂ (b q)
      (G.adjoint ((P^(c+1)) (G ((P^(d+1)) (b q)))))).re) (Z*E) := by
    change HasSum (fun q => (inner ℂ (b q)
      (G.adjoint ((P^(c+1)) (G ((P^(d+1)) (b q)))))).re)
      (((Z : ℂ) * ∫ U, wilsonFourthMomentObservable k n c d F hL U
        ∂wilsonLaw g (C.period p*C.denominator N) (C.beta N p) C.haar).re) at hs
    simpa only [E, wilsonPublicFourthMomentReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hs
  have hEq : Z*Q = Z*E := hq.unique hE
  change Q = E
  have hcancel := congrArg (fun x : ℝ => Z⁻¹*x) hEq
  simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hZ), one_mul] using hcancel

/-- The Stage 9N thermal error now has an actual four-mark public
finite-volume expectation on its right-hand side. The only
geometric restriction added to that estimate is positive gaps. -/
theorem wilsonPublicReflectedPair_publicMomentComparison_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k a n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    (hfour : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p*C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p*C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    let eta := Real.exp (-wilsonTransferSeedRate base * ((C.period p).val : ℝ) / 2)
    let Q := wilsonPublicFourthMomentReal C N p k n c d F hfour
    0 ≤ Q ∧
      |wilsonPublicReflectedPairReal C N p k a n F hL -
        transferUncenteredDiagonal P (B (b i)) (n+1)| ≤ eta*(1+Q) := by
  have hfour' : 2*((k+1)+(n+1)+(k+1)) + (c+1) + (d+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val := hfour
  have h := wilsonPublicReflectedPair_momentComparison_of_seed C N p base j
    hβ hperiod hseed k a n (c+1) (d+1) F hF M hM0 hM hL hfour'
      (by omega) b ev i hn he hi hmax
  have hQ := wilsonPublicFourthMoment_eq_transferMoment C N p hβ k n c d
    F hF M hM0 hM hfour b ev i hn he hi hmax
  dsimp only at h hQ ⊢
  rw [hQ] at h
  exact h

/-- The three thermal error terms in the actual anchored comparison
are now ordinary real public four-block expectations, not operator
moments whose coordinate realization is missing. -/
theorem wilsonPublicReflectedPair_anchoredSub_publicMoment_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k n0 n extra a0 a1 a2 c d0 d1 d2 : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL0 : (k+1)+(n0+1)+(k+1)+(a0+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    (hL1 : (k+1)+(n0+n+1)+(k+1)+(a1+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    (hL2 : (k+1)+(n0+n+extra+1)+(k+1)+(a2+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    (hfour0 : 2*((k+1)+(n0+1)+(k+1))+(c+1)+(d0+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    (hfour1 : 2*((k+1)+(n0+n+1)+(k+1))+(c+1)+(d1+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val)
    (hfour2 : 2*((k+1)+(n0+n+extra+1)+(k+1))+(c+1)+(d2+1) =
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val) :
    let eta := Real.exp (-wilsonTransferSeedRate base * ((C.period p).val : ℝ) / 2)
    let E0 := wilsonPublicReflectedPairReal C N p k a0 n0 F hL0
    let E1 := wilsonPublicReflectedPairReal C N p k a1 (n0+n) F hL1
    let E2 := wilsonPublicReflectedPairReal C N p k a2 (n0+n+extra) F hL2
    let e0 := eta*(1+wilsonPublicFourthMomentReal C N p k n0 c d0 F hfour0)
    let e1 := eta*(1+wilsonPublicFourthMomentReal C N p k (n0+n) c d1 F hfour1)
    let e2 := eta*(1+wilsonPublicFourthMomentReal C N p k (n0+n+extra) c d2 F hfour2)
    E1-E2 ≤ (E0+e0)*Real.exp (-wilsonTransferSeedRate base * ((n : ℝ)*C.mesh N)) + e1+e2 := by
  let s := cubeSides (C.period p*C.denominator N)
  obtain ⟨I,b,ev,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p s hβ
  have h := wilsonPublicReflectedPair_anchoredSub_moment_of_seed C N p base j
    hβ hperiod hseed k n0 n extra a0 a1 a2 (c+1) (d0+1) (d1+1) (d2+1)
    F hF M hM0 hM hL0 hL1 hL2 hfour0 hfour1 hfour2
    (by omega) (by omega) (by omega) b ev i hn he hi hmax
  have hQ0 := wilsonPublicFourthMoment_eq_transferMoment C N p hβ k n0 c d0
    F hF M hM0 hM hfour0 b ev i hn he hi hmax
  have hQ1 := wilsonPublicFourthMoment_eq_transferMoment C N p hβ k (n0+n) c d1
    F hF M hM0 hM hfour1 b ev i hn he hi hmax
  have hQ2 := wilsonPublicFourthMoment_eq_transferMoment C N p hβ k (n0+n+extra) c d2
    F hF M hM0 hM hfour2 b ev i hn he hi hmax
  dsimp only at h hQ0 hQ1 hQ2 ⊢
  rw [hQ0, hQ1, hQ2] at h
  exact h

end YangMills

#print axioms YangMills.transferEightGroupedCyclePrior
#print axioms YangMills.transferEightGroupedCycleAssemble
#print axioms YangMills.transferEightGroupedCycleAssemble_measurePreserving
#print axioms YangMills.transferEightPeriodicBlockData
#print axioms YangMills.transferEightGroupedBlockData
#print axioms YangMills.transferEightPeriodicBlockData_assemble
#print axioms YangMills.transferEightPeriodicBlockData_edge
#print axioms YangMills.transferEightPeriodicRawProduct_eq_blocks
#print axioms YangMills.transferEightCutTimeEquiv
#print axioms YangMills.transferEightCutTimeEquiv_apply
#print axioms YangMills.transferEightCanonicalCyclicCut
#print axioms YangMills.transferPeriodicEightSegmentMark
#print axioms YangMills.transferEightGroupedBlockData_measurable
#print axioms YangMills.transferPeriodicEightSegmentMark_integral_eq_kernels
#print axioms YangMills.wilsonPeriodicEightSegmentMark
#print axioms YangMills.wilsonPublicEightSegmentMark_integral_eq_kernels
#print axioms YangMills.transferComplexEightCycle_eq_convolution
#print axioms YangMills.wilsonPublicEightSegmentMark_integral_eq_convolution
#print axioms YangMills.wilsonFourthMomentBlocks
#print axioms YangMills.wilsonFourthMomentBlocks_measurable
#print axioms YangMills.wilsonFourthMomentBlocks_norm_le
#print axioms YangMills.wilsonFourthMomentBlocks_length
#print axioms YangMills.wilsonFourthMomentCut
#print axioms YangMills.wilsonFourthMomentObservable
#print axioms YangMills.wilsonFourthMoment_integral_eq_convolution
#print axioms YangMills.transferFourthComposite_selfAdjoint
#print axioms YangMills.wilsonFourthMoment_trace_hasSum
#print axioms YangMills.transferAdjoint_real_smul
#print axioms YangMills.transferFourthComposite_real_smul
#print axioms YangMills.wilsonFourthMoment_normalizedTrace_hasSum
#print axioms YangMills.wilsonPublicFourthMomentReal
#print axioms YangMills.wilsonPublicFourthMoment_eq_transferMoment
#print axioms YangMills.wilsonPublicReflectedPair_publicMomentComparison_of_seed
#print axioms YangMills.wilsonPublicReflectedPair_anchoredSub_publicMoment_of_seed
