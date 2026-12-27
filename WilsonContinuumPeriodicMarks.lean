import WilsonContinuumMarkedReflection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Stage 9J — Exact periodic disintegration of coupled marked blocks

Candidate after verified Stage 9I (63854090ad008986484cf952b19f6d29d2c25144,
559 audited declarations). Partition the ORIGINAL periodic time index into
ordered blocks. Each independent block has one starting spatial slice,
its internal spatial slices, and all its temporal links; its endpoint is
the starting slice of the next block. Prove preservation of the product
Haar prior and exact Fubini disintegration for genuinely coupled marks.

The public moment theorem below uses explicit cyclic indexing and
measurable bounded marks on the blocks. No assumptions about continuum
convergence, localization of arbitrary smeared public words, or the
weak-coupling seed are discharged by this identity.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory MeasureTheory.Measure Filter Set
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

/-! ## Independent dependent-product measure coordinates -/

def transferDependentPairSplit {J : Type*} {A B : J → Type*}
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] :
    (∀ i, A i × B i) ≃ᵐ ((∀ i, A i) × (∀ i, B i)) where
  toEquiv :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i,p.2 i)
      left_inv := by intro f; funext i; exact Prod.ext rfl rfl
      right_inv := by intro p; exact Prod.ext rfl rfl }
  measurable_toFun := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun i => measurable_fst.comp (measurable_pi_apply i))
    · exact measurable_pi_lambda _ (fun i => measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_lambda _ (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))

theorem transferDependentPairSplit_measurePreserving {J : Type*} [Fintype J]
    {A B : J → Type*} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)]
    (μ : ∀ i, Measure (A i)) (ν : ∀ i, Measure (B i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (transferDependentPairSplit (A := A) (B := B))
      (Measure.pi fun i => (μ i).prod (ν i)) ((Measure.pi μ).prod (Measure.pi ν)) := by
  refine ⟨(transferDependentPairSplit (A := A) (B := B)).measurable, ?_⟩
  refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
    ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
      (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
  · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
    rw [MeasurableEquiv.map_apply]
    rw [show transferDependentPairSplit (A := A) (B := B) ⁻¹' (univ.pi s ×ˢ univ.pi t) =
        (univ.pi fun i => s i ×ˢ t i) by
        ext f
        simp [transferDependentPairSplit, Set.mem_pi, forall_and]]
    simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

def transferSigmaFlatten {J : Type*} {D : J → Type*} {X : Type*}
    [MeasurableSpace X] :
    (∀ i, D i → X) ≃ᵐ ((Σ i, D i) → X) where
  toEquiv :=
    { toFun := fun f j => f j.1 j.2
      invFun := fun f i j => f ⟨i,j⟩
      left_inv := by intro f; rfl
      right_inv := by intro f; funext j; cases j; rfl }
  measurable_toFun := measurable_pi_lambda _ (fun j =>
    (measurable_pi_apply j.2).comp (measurable_pi_apply j.1))
  measurable_invFun := measurable_pi_lambda _ (fun i =>
    measurable_pi_lambda _ (fun j => measurable_pi_apply (⟨i,j⟩ : Sigma D)))

theorem transferSigmaFlatten_measurePreserving {J : Type*} [Fintype J]
    {D : J → Type*} [∀ i, Fintype (D i)] {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (transferSigmaFlatten (J := J) (D := D) (X := X))
      (Measure.pi fun i : J => Measure.pi (fun _ : D i => μ))
      (Measure.pi fun _ : Sigma D => μ) := by
  classical
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  refine ⟨(transferSigmaFlatten (J := J) (D := D) (X := X)).measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have hbox : MeasurableSet (univ.pi s) :=
    MeasurableSet.pi countable_univ (fun i _ => hs i)
  rw [Measure.map_apply (transferSigmaFlatten (J := J) (D := D) (X := X)).measurable hbox]
  have he : transferSigmaFlatten (J := J) (D := D) (X := X) ⁻¹' (univ.pi s) =
      univ.pi (fun i => univ.pi (fun j => s ⟨i,j⟩)) := by
    ext f
    simp [transferSigmaFlatten, Set.mem_pi, Sigma.forall]
  rw [he]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun j : Sigma D => μ (s j))).symm

/-! ## One block's left endpoint and all internal variables -/

abbrev TransferBlockInterior (X Y : Type*) (k : ℕ) :=
  (Fin k → X) × (Fin (k+1) → Y)

def transferBlockInteriorPrior {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (k : ℕ) : Measure (TransferBlockInterior X Y k) :=
  (Measure.pi fun _ : Fin k => μ).prod (Measure.pi fun _ : Fin (k+1) => ν)

instance transferBlockInteriorPrior_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) : IsProbabilityMeasure (transferBlockInteriorPrior μ ν k) := by
  unfold transferBlockInteriorPrior
  infer_instance

def transferBlockSliceSplit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (k : ℕ) : (Fin (k+1) → X × Y) ≃ᵐ (X × TransferBlockInterior X Y k) :=
  (MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin (k+1))).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => X) 0).prodCongr
      (MeasurableEquiv.refl (Fin (k+1) → Y))).trans MeasurableEquiv.prodAssoc)

theorem transferBlockSliceSplit_measurePreserving {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : ℕ) :
    MeasurePreserving (transferBlockSliceSplit (X := X) (Y := Y) k)
      (Measure.pi fun _ : Fin (k+1) => μ.prod ν) (μ.prod (transferBlockInteriorPrior μ ν k)) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : IsFiniteMeasure ν := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let σ := Measure.pi (fun _ : Fin k => μ)
  let τ := Measure.pi (fun _ : Fin (k+1) => ν)
  letI : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  letI : IsProbabilityMeasure τ := by dsimp [τ]; infer_instance
  letI : IsFiniteMeasure σ := inferInstance
  letI : IsFiniteMeasure τ := inferInstance
  letI : SFinite σ := inferInstance
  letI : SFinite τ := inferInstance
  have h₁ := measurePreserving_arrowProdEquivProdArrow X Y (Fin (k+1))
    (fun _ => μ) (fun _ => ν)
  have h₂ := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ)
    (0 : Fin (k+1))).prod (MeasurePreserving.id τ)
  have h₃ := measurePreserving_prodAssoc μ σ τ
  exact h₃.comp (h₂.comp h₁)

/-! ## Assemble grouped blocks without duplicating boundary slices -/

abbrev TransferBlockIndex (k : Fin 4 → ℕ) := Σ i : Fin 4, Fin (k i + 1)

abbrev TransferGroupedCycle (X Y : Type*) (k : Fin 4 → ℕ) :=
  (Fin 4 → X) × (∀ i : Fin 4, TransferBlockInterior X Y (k i))

def transferGroupedCyclePrior {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (k : Fin 4 → ℕ) :
    Measure (TransferGroupedCycle X Y k) :=
  (Measure.pi fun _ : Fin 4 => μ).prod
    (Measure.pi fun i : Fin 4 => transferBlockInteriorPrior μ ν (k i))

def transferGroupedCycleAssemble {T X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (k : Fin 4 → ℕ)
    (e : TransferBlockIndex k ≃ T) :
    TransferGroupedCycle X Y k ≃ᵐ ((T → X) × (T → Y)) :=
  (transferDependentPairSplit (A := fun _ : Fin 4 => X)
    (B := fun i => TransferBlockInterior X Y (k i))).symm.trans
      ((MeasurableEquiv.piCongrRight (fun i : Fin 4 =>
        (transferBlockSliceSplit (X := X) (Y := Y) (k i)).symm)).trans
        (transferSigmaFlatten.trans
          ((MeasurableEquiv.piCongrLeft (fun _ : T => X × Y) e).trans
            (MeasurableEquiv.arrowProdEquivProdArrow X Y T))))

theorem transferGroupedCycleAssemble_measurePreserving {T X Y : Type*} [Fintype T]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (k : Fin 4 → ℕ) (e : TransferBlockIndex k ≃ T) :
    MeasurePreserving (transferGroupedCycleAssemble (X := X) (Y := Y) k e)
      (transferGroupedCyclePrior μ ν k)
      ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => ν)) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : IsFiniteMeasure ν := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  letI : ∀ i : Fin 4, IsFiniteMeasure (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => inferInstance
  letI : ∀ i : Fin 4, SigmaFinite (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => IsFiniteMeasure.toSigmaFinite _
  have h₁ := MeasurePreserving.symm (transferDependentPairSplit (A := fun _ : Fin 4 => X)
    (B := fun i => TransferBlockInterior X Y (k i)))
    (transferDependentPairSplit_measurePreserving (fun _ : Fin 4 => μ)
      (fun i => transferBlockInteriorPrior μ ν (k i)))
  have h₂ : MeasurePreserving (MeasurableEquiv.piCongrRight (fun i : Fin 4 =>
      (transferBlockSliceSplit (X := X) (Y := Y) (k i)).symm))
      (Measure.pi fun i : Fin 4 => μ.prod (transferBlockInteriorPrior μ ν (k i)))
      (Measure.pi fun i : Fin 4 => Measure.pi (fun _ : Fin (k i+1) => μ.prod ν)) := by
    exact measurePreserving_pi _ _ (fun i =>
      MeasurePreserving.symm (transferBlockSliceSplit (k i))
        (transferBlockSliceSplit_measurePreserving μ ν (k i)))
  have h₃ := transferSigmaFlatten_measurePreserving (J := Fin 4)
    (D := fun i => Fin (k i+1)) (μ.prod ν)
  letI : IsFiniteMeasure (μ.prod ν) := inferInstance
  letI : SigmaFinite (μ.prod ν) := IsFiniteMeasure.toSigmaFinite _
  have h₄ := measurePreserving_piCongrLeft (fun _ : T => μ.prod ν) e
  have h₅ := measurePreserving_arrowProdEquivProdArrow X Y T (fun _ => μ) (fun _ => ν)
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- The inverse exposes the original time coordinates explicitly. -/
def transferPeriodicBlockData {T X Y : Type*}
    (k : Fin 4 → ℕ) (e : TransferBlockIndex k ≃ T)
    (q : (T → X) × (T → Y)) (i : Fin 4) : TransferOpenBlockData X Y (k i) :=
  ((q.1 (e ⟨i,0⟩), q.1 (e ⟨i+1,0⟩)),
    ((fun j => q.1 (e ⟨i,j.succ⟩)), (fun j => q.2 (e ⟨i,j⟩))))

def transferGroupedBlockData {X Y : Type*}
    (k : Fin 4 → ℕ) (q : TransferGroupedCycle X Y k) (i : Fin 4) :
    TransferOpenBlockData X Y (k i) :=
  ((q.1 i, q.1 (i+1)),q.2 i)

theorem transferPeriodicBlockData_assemble {T X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (k : Fin 4 → ℕ) (e : TransferBlockIndex k ≃ T)
    (q : TransferGroupedCycle X Y k) (i : Fin 4) :
    transferPeriodicBlockData k e (transferGroupedCycleAssemble k e q) i =
      transferGroupedBlockData k q i := by
  let E := transferGroupedCycleAssemble (X := X) (Y := Y) k e
  have h (p : (T → X) × (T → Y)) :
      transferGroupedBlockData k (E.symm p) i = transferPeriodicBlockData k e p i := by
    rfl
  rw [← h (E q), E.symm_apply_apply]

/-- Every edge is either internal to a block or joins its last vertex
to the next block. These are explicit cyclic-coordinate conditions. -/
structure TransferCyclicCut (T : Type*) [Add T] [One T] (k : Fin 4 → ℕ) where
  index : TransferBlockIndex k ≃ T
  internal : ∀ (i : Fin 4) (j : Fin (k i)), index ⟨i,j.succ⟩ = index ⟨i,j.castSucc⟩ + 1
  boundary : ∀ i : Fin 4, index ⟨i+1,0⟩ = index ⟨i,Fin.last (k i)⟩ + 1

theorem transferPeriodicBlockData_edge {T X Y : Type*} [Add T] [One T]
    (k : Fin 4 → ℕ) (e : TransferCyclicCut T k)
    (q : (T → X) × (T → Y)) (i : Fin 4) (j : Fin (k i+1)) :
    transferOpenBlockEdge (k i)
      (transferPeriodicBlockData k e.index q i).1.1
      (transferPeriodicBlockData k e.index q i).1.2
      (transferPeriodicBlockData k e.index q i).2.1 j =
        (q.1 (e.index ⟨i,j⟩), q.1 (e.index ⟨i,j⟩+1)) := by
  apply Prod.ext
  · refine Fin.cases ?_ (fun l => ?_) j
    · simp [transferOpenBlockEdge, transferPeriodicBlockData]
    · simp [transferOpenBlockEdge, transferPeriodicBlockData]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [transferOpenBlockEdge, Fin.lastCases_last, transferPeriodicBlockData]
      rw [e.boundary]
    · simp only [transferOpenBlockEdge, Fin.lastCases_castSucc, Fin.cases_succ,
        transferPeriodicBlockData]
      rw [e.internal]

theorem transferPeriodicRawProduct_eq_blocks {T X Y : Type*} [Fintype T] [Add T] [One T]
    (W : (X × X) × Y → ℝ) (k : Fin 4 → ℕ) (e : TransferCyclicCut T k)
    (q : (T → X) × (T → Y)) :
    (∏ t : T, W ((q.1 t,q.1 (t+1)),q.2 t)) =
      ∏ i : Fin 4, transferOpenBlockRaw W (k i) (transferPeriodicBlockData k e.index q i) := by
  classical
  calc
    _ = ∏ j : TransferBlockIndex k,
      W ((q.1 (e.index j),q.1 (e.index j+1)),q.2 (e.index j)) :=
      (e.index.prod_comp (fun t : T => W ((q.1 t,q.1 (t+1)),q.2 t))).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro i _
      unfold transferOpenBlockRaw
      apply Finset.prod_congr rfl
      intro j _
      rw [transferPeriodicBlockData_edge k e q i j]
      rfl

/-! ## A canonical cyclic cut in the actual ZMod time index -/

def transferCutTimeEquiv (k : Fin 4 → ℕ) (L : ℕ) [NeZero L]
    (h : (∑ i : Fin 4, (k i+1)) = L) : TransferBlockIndex k ≃ ZMod L :=
  (finSigmaFinEquiv.trans (finCongr h)).trans (ZMod.finEquiv L).toEquiv

private theorem transferFinEquiv_natCast (L : ℕ) [NeZero L] (j : Fin L) :
    ZMod.finEquiv L j = (j.val : ZMod L) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ L => exact (ZMod.natCast_zmod_val (ZMod.finEquiv (L+1) j)).symm

theorem transferCutTimeEquiv_apply (k : Fin 4 → ℕ) (L : ℕ) [NeZero L]
    (h : (∑ i : Fin 4, (k i+1)) = L) (i : Fin 4) (j : Fin (k i+1)) :
    transferCutTimeEquiv k L h ⟨i,j⟩ =
      ((∑ l : Fin i.val, (k (Fin.castLE i.isLt.le l)+1)) + j.val : ℕ) := by
  change ZMod.finEquiv L (finCongr h (finSigmaFinEquiv ⟨i,j⟩)) = _
  rw [transferFinEquiv_natCast]
  exact congrArg (fun n : ℕ => (n : ZMod L))
    (finSigmaFinEquiv_apply (n := fun i : Fin 4 => k i+1) ⟨i,j⟩)

/-- There is an actual ordered cut whenever the four positive block
lengths add to the period. The last boundary wraps modulo L. -/
def transferCanonicalCyclicCut (k : Fin 4 → ℕ) (L : ℕ) [NeZero L]
    (h : (∑ i : Fin 4, (k i+1)) = L) : TransferCyclicCut (ZMod L) k where
  index := transferCutTimeEquiv k L h
  internal := by
    intro i j
    rw [transferCutTimeEquiv_apply, transferCutTimeEquiv_apply]
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  boundary := by
    intro i
    have hL : ((k 0+1)+(k 1+1)+(k 2+1)+(k 3+1) : ℕ) = L := by
      rw [← h]
      simp [Fin.sum_univ_succ]
      <;> omega
    -- Final block closes the circle. Its end plus one is exactly L.
    have hz : ((k 0+1 : ℕ) : ZMod L) + ((k 1+1 : ℕ) : ZMod L) +
        ((k 2+1 : ℕ) : ZMod L) + ((k 3+1 : ℕ) : ZMod L) = 0 := by
      rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, hL, ZMod.natCast_self]
    push_cast at hz
    -- Evaluate the prefix sums at concrete Fin indices before casting.
    let offset (j : Fin 4) : ℕ :=
      ∑ l : Fin j.val, (k (Fin.castLE j.isLt.le l) + 1)
    have h0 : offset 0 = 0 := by
      change (∑ l : Fin 0, (k (Fin.castLE (by decide : 0 ≤ 4) l) + 1)) = 0
      simp
    have h1 : offset 1 = k 0 + 1 := by
      change (∑ l : Fin 1, (k (Fin.castLE (by decide : 1 ≤ 4) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> rfl
    have h2 : offset 2 = (k 0 + 1) + (k 1 + 1) := by
      change (∑ l : Fin 2, (k (Fin.castLE (by decide : 2 ≤ 4) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have h3 : offset 3 = (k 0 + 1) + ((k 1 + 1) + (k 2 + 1)) := by
      change (∑ l : Fin 3, (k (Fin.castLE (by decide : 3 ≤ 4) l) + 1)) = _
      simp [Fin.sum_univ_succ] <;> omega
    have hstep (j : Fin 4) :
        (offset (j+1) : ZMod L) = (offset j : ZMod L) + (k j : ZMod L) + 1 := by
      fin_cases j
      · change (offset 1 : ZMod L) = (offset 0 : ZMod L) + (k 0 : ZMod L) + 1
        rw [h1, h0] <;> push_cast <;> ring
      · change (offset 2 : ZMod L) = (offset 1 : ZMod L) + (k 1 : ZMod L) + 1
        rw [h2, h1] <;> push_cast <;> ring
      · change (offset 3 : ZMod L) = (offset 2 : ZMod L) + (k 2 : ZMod L) + 1
        rw [h3, h2] <;> push_cast <;> ring
      · change (offset 0 : ZMod L) = (offset 3 : ZMod L) + (k 3 : ZMod L) + 1
        rw [h0, h3] <;> push_cast <;> linear_combination -hz
    rw [transferCutTimeEquiv_apply, transferCutTimeEquiv_apply]
    change ((offset (i+1) + 0 : ℕ) : ZMod L) =
      ((offset i + k i : ℕ) : ZMod L) + 1
    simpa only [Nat.add_zero, Nat.cast_add] using hstep i

/-! ## Coupled marks: exact finite-volume Fubini disintegration -/

def transferPeriodicFourMark {T X Y : Type*} (k : Fin 4 → ℕ)
    (e : TransferBlockIndex k ≃ T) (F : ∀ i : Fin 4, TransferOpenBlockData X Y (k i) → ℂ)
    (q : (T → X) × (T → Y)) : ℂ :=
  ∏ i : Fin 4, F i (transferPeriodicBlockData k e q i)

theorem transferGroupedBlockData_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (k : Fin 4 → ℕ) (i : Fin 4) :
    Measurable (fun q : TransferGroupedCycle X Y k => transferGroupedBlockData k q i) := by
  exact (((measurable_pi_apply i).comp measurable_fst).prodMk
    ((measurable_pi_apply (i+1)).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

/-- Closing four independently integrated blocks recovers the *original*
periodic marked lattice integral. Marks are arbitrary within a block. -/
theorem transferPeriodicFourMark_integral_eq_kernels {T X Y : Type*}
    [Fintype T] [Add T] [One T] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (W : (X × X) × Y → ℝ) (hW : Measurable W)
    (b : ℝ) (hb : 0 ≤ b) (hW0 : ∀ z, 0 ≤ W z) (hWb : ∀ z, W z ≤ b)
    (k : Fin 4 → ℕ) (e : TransferCyclicCut T k)
    (F : ∀ i : Fin 4, TransferOpenBlockData X Y (k i) → ℂ)
    (hF : ∀ i, Measurable (F i))
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ i q, ‖F i q‖ ≤ M) :
    (∫ q : (T → X) × (T → Y),
      transferPeriodicFourMark k e.index F q *
        ((∏ t : T, W ((q.1 t,q.1 (t+1)),q.2 t)) : ℝ) ∂
        ((Measure.pi fun _ : T => μ).prod (Measure.pi fun _ : T => ν))) =
      ∫ v : Fin 4 → X, ∏ i : Fin 4,
        transferOpenMarkedBlockKernel μ ν W (k i) (F i) (v i,v (i+1))
          ∂(Measure.pi fun _ : Fin 4 => μ) := by
  classical
  let σ := Measure.pi (fun _ : Fin 4 => μ)
  let τ := Measure.pi (fun i : Fin 4 => transferBlockInteriorPrior μ ν (k i))
  letI : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  letI : IsProbabilityMeasure τ := by dsimp [τ]; infer_instance
  letI : IsFiniteMeasure σ := inferInstance
  letI : IsFiniteMeasure τ := inferInstance
  letI : SFinite σ := inferInstance
  letI : SFinite τ := inferInstance
  letI : ∀ i : Fin 4, IsFiniteMeasure (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => inferInstance
  letI : ∀ i : Fin 4, SigmaFinite (transferBlockInteriorPrior μ ν (k i)) :=
    fun _ => IsFiniteMeasure.toSigmaFinite _
  let G : TransferGroupedCycle X Y k → ℂ := fun q =>
    ∏ i : Fin 4, F i (transferGroupedBlockData k q i) *
      (transferOpenBlockRaw W (k i) (transferGroupedBlockData k q i) : ℂ)
  have hm : Measurable G := by
    unfold G
    exact Finset.measurable_prod _ (fun i _ => ((hF i).comp (transferGroupedBlockData_measurable k i)).mul
      (Complex.continuous_ofReal.measurable.comp
        ((transferOpenBlockRaw_measurable W hW (k i)).comp
          (transferGroupedBlockData_measurable k i))))
  have hi : Integrable G (σ.prod τ) := by
    refine (integrable_const (μ := σ.prod τ)
      (∏ i : Fin 4, M * b^(k i+1))).mono' hm.aestronglyMeasurable ?_
    filter_upwards with q
    unfold G
    simp only [norm_prod, norm_mul, Complex.norm_real]
    exact Finset.prod_le_prod (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun i _ => mul_le_mul (hM i _) (transferOpenBlockRaw_norm_le W b hW0 hWb (k i) _)
        (norm_nonneg _) hM0)
  let E := transferGroupedCycleAssemble (X := X) (Y := Y) k e.index
  have hE := transferGroupedCycleAssemble_measurePreserving μ ν k e.index
  let H : (T → X) × (T → Y) → ℂ := fun q =>
    transferPeriodicFourMark k e.index F q *
      ((∏ t : T, W ((q.1 t,q.1 (t+1)),q.2 t)) : ℝ)
  calc
    _ = ∫ q : TransferGroupedCycle X Y k, H (E q) ∂(σ.prod τ) :=
      (hE.integral_comp' H).symm
    _ = ∫ q : TransferGroupedCycle X Y k, G q ∂(σ.prod τ) := by
      apply integral_congr_ae
      filter_upwards with q
      unfold H G transferPeriodicFourMark
      rw [transferPeriodicRawProduct_eq_blocks W k e (E q), Complex.ofReal_prod, Finset.prod_mul_distrib]
      simp only [E, transferPeriodicBlockData_assemble]
    _ = ∫ v, ∫ z, G (v,z) ∂τ ∂σ := integral_prod G hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with v
      change (∫ z : (∀ i : Fin 4, TransferBlockInterior X Y (k i)),
        ∏ i : Fin 4, F i ((v i,v (i+1)),z i) *
          (transferOpenBlockRaw W (k i) ((v i,v (i+1)),z i) : ℂ)
          ∂(Measure.pi fun i : Fin 4 => transferBlockInteriorPrior μ ν (k i))) = _
      exact integral_fintype_prod_eq_prod
        (μ := fun i : Fin 4 => transferBlockInteriorPrior μ ν (k i))
        (fun i z => F i ((v i,v (i+1)),z) *
          (transferOpenBlockRaw W (k i) ((v i,v (i+1)),z) : ℂ))

/-! ## Specialize to the actual public Wilson law, not a proxy density -/

def wilsonPeriodicFourMark {g : GaugeGroup} {s : RectangularSides}
    (k : Fin 4 → ℕ) (e : TransferCyclicCut (TransferTimeIndex s) k)
    (F : ∀ i : Fin 4, WilsonOpenBlockData g s (k i) → ℂ)
    (U : RectangularConfiguration g s) : ℂ :=
  transferPeriodicFourMark k e.index F (transferSpatialLayers U,transferTemporalLayers U)

/-- Exact normalized expectation for the explicit product of four
coupled block marks in the public periodic finite-volume law. -/
theorem wilsonPublicFourMark_integral_eq_kernels {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k : Fin 4 → ℕ)
    (e : TransferCyclicCut (TransferTimeIndex (cubeSides (C.period p * C.denominator N))) k)
    (F : ∀ i : Fin 4, WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) (k i) → ℂ)
    (hF : ∀ i, Measurable (F i)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i q, ‖F i q‖ ≤ M) :
    let s := cubeSides (C.period p * C.denominator N)
    (∫ U, wilsonPeriodicFourMark k e F U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ v : Fin 4 → TransferSpatialLinks g s, ∏ i : Fin 4,
          wilsonOpenMarkedBlockKernel C N p s (k i) (F i) (v i,v (i+1))
          ∂(Measure.pi fun _ : Fin 4 => transferSpatialPrior C s) := by
  let s := cubeSides (C.period p * C.denominator N)
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := transferTemporalPrior_probability C s
  dsimp only
  rw [wilsonPublicIntegral_eq_layerRaw C N p hβ, rectangularWilsonPartition_eq_traceMoment]
  congr 1
  calc
    _ = ∫ q : TransferLayerPair g s,
      transferPeriodicFourMark k e.index F q * (transferPublicRawProduct C N p s q : ℂ)
      ∂transferLayerPrior C s := by
      apply integral_congr_ae
      filter_upwards with q
      -- Pin both implicit side lengths to s; use the inverse law of
      -- the verified full link equivalence, rather than rewriting projections.
      change transferPeriodicFourMark k e.index F
          ((transferLinkEquiv g s) ((transferLinkEquiv g s).symm q)) *
            (transferPublicRawProduct C N p s q : ℂ) =
        transferPeriodicFourMark k e.index F q * (transferPublicRawProduct C N p s q : ℂ)
      exact congrArg (fun z : TransferLayerPair g s =>
        transferPeriodicFourMark k e.index F z * (transferPublicRawProduct C N p s q : ℂ))
        ((transferLinkEquiv g s).apply_symm_apply q)
    _ = _ := by
      exact transferPeriodicFourMark_integral_eq_kernels
        (transferSpatialPrior C s) (transferTemporalPrior C s)
        (fun q => wilsonOneStepRawWeight (C.beta N p) q.1.1 q.1.2 q.2)
        (wilsonOpenBlockRawStep_measurable (C.beta N p) s)
        (Real.exp (|C.beta N p| * transferKernelEnergyBound s)) (Real.exp_pos _).le
        (fun q => (Real.exp_pos _).le.trans
          (wilsonOneStepRawWeight_bounds (C.beta N p) q.1.1 q.1.2 q.2).1)
        (fun q => (wilsonOneStepRawWeight_bounds (C.beta N p) q.1.1 q.1.2 q.2).2)
        k e F hF M hM0 hM


/-! ## Four boundary slices: close the oriented complex kernel cycle -/

theorem transferComplexFinHeadTail_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ)
    (F : X × (Fin n → X) → ℂ)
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

private theorem transferComplexFourProduct_integrable {X D : Type*}
    [MeasurableSpace X] [MeasurableSpace D]
    (ρ : Measure D) [IsFiniteMeasure ρ]
    (K : Fin 4 → X × X → ℂ) (hK : ∀ i, Measurable (K i))
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ i q, ‖K i q‖ ≤ b)
    (f₀ f₁ f₂ f₃ : D → X)
    (h₀ : Measurable f₀) (h₁ : Measurable f₁)
    (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Integrable (fun d => K 0 (f₀ d,f₁ d) *
      (K 1 (f₁ d,f₂ d) * (K 2 (f₂ d,f₃ d) * K 3 (f₃ d,f₀ d)))) ρ := by
  have hm := ((hK 0).comp (h₀.prodMk h₁)).mul
    (((hK 1).comp (h₁.prodMk h₂)).mul
      (((hK 2).comp (h₂.prodMk h₃)).mul ((hK 3).comp (h₃.prodMk h₀))))
  refine (integrable_const (μ := ρ) (b * (b * (b * b)))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with d
  simp only [norm_mul]
  exact mul_le_mul (hB 0 _) (mul_le_mul (hB 1 _)
    (mul_le_mul (hB 2 _) (hB 3 _) (norm_nonneg _) hb) 
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hb

/-- The orientation agrees with Stage 9I: reflected block, gap, marked
block, and gap. This is an equality of four closed kernel integrals. -/
theorem transferComplexFourCycle_eq_convolution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Fin 4 → X × X → ℂ) (hK : ∀ i, Measurable (K i))
    (b : ℝ) (hb : 0 ≤ b) (hB : ∀ i q, ‖K i q‖ ≤ b) :
    (∫ v : Fin 4 → X, ∏ i : Fin 4, K i (v i,v (i+1))
      ∂(Measure.pi fun _ : Fin 4 => μ)) =
      ∫ q, K 0 (q.2,q.1) * transferComplexKernelConvolution μ (K 1)
        (transferComplexKernelConvolution μ (K 2) (K 3)) q ∂(μ.prod μ) := by
  letI : IsFiniteMeasure μ := inferInstance
  letI : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  letI : SFinite μ := inferInstance
  let P (w x y z : X) := K 0 (w,x) * (K 1 (x,y) * (K 2 (y,z) * K 3 (z,w)))
  let Q : X × X → ℂ := fun q => K 0 (q.2,q.1) *
    transferComplexKernelConvolution μ (K 1)
      (transferComplexKernelConvolution μ (K 2) (K 3)) q
  have hmQ : Measurable Q := by
    exact ((hK 0).comp measurable_swap).mul
      (transferComplexKernelConvolution_measurable μ (K 1)
        (transferComplexKernelConvolution μ (K 2) (K 3)) (hK 1)
        (transferComplexKernelConvolution_measurable μ (K 2) (K 3) (hK 2) (hK 3)))
  have hiQ : Integrable Q (μ.prod μ) := by
    refine (integrable_const (μ := μ.prod μ) (b * (b * (b * b)))).mono'
      hmQ.aestronglyMeasurable ?_
    filter_upwards with q
    unfold Q
    rw [norm_mul]
    exact mul_le_mul (hB 0 _) (transferComplexKernelConvolution_norm_le μ
      (K 1) (transferComplexKernelConvolution μ (K 2) (K 3)) b (b*b) hb
      (hB 1) (fun r => transferComplexKernelConvolution_norm_le μ (K 2) (K 3)
        b b hb (hB 2) (hB 3) r) q) (norm_nonneg _) hb
  calc
    _ = ∫ v : Fin 4 → X, P (v 0) (v 1) (v 2) (v 3)
        ∂(Measure.pi fun _ : Fin 4 => μ) := by
      apply integral_congr_ae
      filter_upwards with v
      simp [Fin.prod_univ_succ, P]
    _ = ∫ w, ∫ v : Fin 3 → X, P w (v 0) (v 1) (v 2)
        ∂(Measure.pi fun _ : Fin 3 => μ) ∂μ := by
      exact transferComplexFinHeadTail_integral μ 3 (fun q => P q.1 (q.2 0) (q.2 1) (q.2 2))
        (transferComplexFourProduct_integrable _ K hK b hb hB _ _ _ _
          measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
          ((measurable_pi_apply 1).comp measurable_snd) ((measurable_pi_apply 2).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ v : Fin 2 → X, P w x (v 0) (v 1)
        ∂(Measure.pi fun _ : Fin 2 => μ) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      exact transferComplexFinHeadTail_integral μ 2 (fun q => P w q.1 (q.2 0) (q.2 1))
        (transferComplexFourProduct_integrable _ K hK b hb hB _ _ _ _
          measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd)
          ((measurable_pi_apply 1).comp measurable_snd))
    _ = ∫ w, ∫ x, ∫ y, ∫ z, P w x y z ∂μ ∂μ ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      calc
        _ = ∫ y, ∫ v : Fin 1 → X, P w x y (v 0)
            ∂(Measure.pi fun _ : Fin 1 => μ) ∂μ := by
          exact transferComplexFinHeadTail_integral μ 1 (fun q => P w x q.1 (q.2 0))
            (transferComplexFourProduct_integrable _ K hK b hb hB _ _ _ _
              measurable_const measurable_const measurable_fst ((measurable_pi_apply 0).comp measurable_snd))
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with y
          calc
            _ = ∫ z, ∫ _v : Fin 0 → X, P w x y z
                ∂(Measure.pi fun _ : Fin 0 => μ) ∂μ := by
              exact transferComplexFinHeadTail_integral μ 0 (fun q => P w x y q.1)
                (transferComplexFourProduct_integrable _ K hK b hb hB _ _ _ _
                  measurable_const measurable_const measurable_const measurable_fst)
            _ = _ := by simp [integral_const, measureReal_def]
    _ = ∫ w, ∫ x, Q (x,w) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with w
      apply integral_congr_ae
      filter_upwards with x
      simp only [P, Q, transferComplexKernelConvolution, integral_const_mul]
    _ = _ := (integral_prod_symm Q hiQ).symm

/-- Normalized public expectation of explicit periodic block marks, in the
same convolution orientation as the verified Stage 9I trace formula. -/
theorem wilsonPublicFourMark_integral_eq_convolution {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (hβ : 0 ≤ C.beta N p)
    (k : Fin 4 → ℕ)
    (e : TransferCyclicCut (TransferTimeIndex (cubeSides (C.period p * C.denominator N))) k)
    (F : ∀ i : Fin 4, WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) (k i) → ℂ)
    (hF : ∀ i, Measurable (F i)) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ i q, ‖F i q‖ ≤ M) :
    let s := cubeSides (C.period p * C.denominator N)
    let μ := transferSpatialPrior C s
    let K := fun i : Fin 4 => wilsonOpenMarkedBlockKernel C N p s (k i) (F i)
    (∫ U, wilsonPeriodicFourMark k e F U
      ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar) =
      (wilsonTransferTraceMoment C N p s (s timeAxis).val : ℂ)⁻¹ *
        ∫ q, K 0 (q.2,q.1) * transferComplexKernelConvolution μ (K 1)
          (transferComplexKernelConvolution μ (K 2) (K 3)) q ∂(μ.prod μ) := by
  let s := cubeSides (C.period p * C.denominator N)
  let μ := transferSpatialPrior C s
  let K := fun i : Fin 4 => wilsonOpenMarkedBlockKernel C N p s (k i) (F i)
  letI : IsProbabilityMeasure μ := transferSpatialPrior_probability C s
  let d := fun i : Fin 4 => M *
    (Real.exp (|C.beta N p| * transferKernelEnergyBound s))^(k i+1)
  have hd (i : Fin 4) : 0 ≤ d i := mul_nonneg hM0 (pow_nonneg (Real.exp_pos _).le _)
  have hbound (i : Fin 4) (q : TransferSpatialLinks g s × TransferSpatialLinks g s) :
      ‖K i q‖ ≤ ∑ j : Fin 4, d j := by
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
  rw [wilsonPublicFourMark_integral_eq_kernels C N p hβ k e F hF M hM0 hM]
  congr 1
  exact transferComplexFourCycle_eq_convolution μ K
    (fun i => wilsonOpenMarkedBlockKernel_measurable C N p s (k i) (F i) (hF i))
    (∑ j : Fin 4, d j) (Finset.sum_nonneg (fun i _ => hd i)) hbound

end YangMills

#print axioms YangMills.transferDependentPairSplit
#print axioms YangMills.transferDependentPairSplit_measurePreserving
#print axioms YangMills.transferSigmaFlatten
#print axioms YangMills.transferSigmaFlatten_measurePreserving
#print axioms YangMills.transferBlockInteriorPrior
#print axioms YangMills.transferBlockInteriorPrior_probability
#print axioms YangMills.transferBlockSliceSplit
#print axioms YangMills.transferBlockSliceSplit_measurePreserving
#print axioms YangMills.transferGroupedCyclePrior
#print axioms YangMills.transferGroupedCycleAssemble
#print axioms YangMills.transferGroupedCycleAssemble_measurePreserving
#print axioms YangMills.transferPeriodicBlockData
#print axioms YangMills.transferGroupedBlockData
#print axioms YangMills.transferPeriodicBlockData_assemble
#print axioms YangMills.transferPeriodicBlockData_edge
#print axioms YangMills.transferPeriodicRawProduct_eq_blocks
#print axioms YangMills.transferCutTimeEquiv
#print axioms YangMills.transferCutTimeEquiv_apply
#print axioms YangMills.transferCanonicalCyclicCut
#print axioms YangMills.transferPeriodicFourMark
#print axioms YangMills.transferGroupedBlockData_measurable
#print axioms YangMills.transferPeriodicFourMark_integral_eq_kernels
#print axioms YangMills.wilsonPeriodicFourMark
#print axioms YangMills.wilsonPublicFourMark_integral_eq_kernels
#print axioms YangMills.transferComplexFinHeadTail_integral
#print axioms YangMills.transferComplexFourCycle_eq_convolution
#print axioms YangMills.wilsonPublicFourMark_integral_eq_convolution
