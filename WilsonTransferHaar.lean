import WilsonTransferEnergy

/-!
# Stage 8.4A: exact Haar product reindexing under link assembly

COMPILATION CANDIDATE, Fix 1. Uses the verified Stage 8.2 link equivalence;
no gauge fixing, coupling restriction, or new axiom.

The result concerns the ORIGINAL, unweighted Haar product measure used by
rectangularWilsonPartition. It does not assert independence under the
interacting Wilson law, integrate the Wilson weight, or establish positivity.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open MeasureTheory
open scoped BigOperators

abbrev TransferAllSpatial (g : GaugeGroup) (s : RectangularSides) :=
  TransferTimeIndex s → TransferSpatialLinks g s

abbrev TransferAllTemporal (g : GaugeGroup) (s : RectangularSides) :=
  TransferTimeIndex s → TransferTemporalLinks g s

abbrev TransferLayerPair (g : GaugeGroup) (s : RectangularSides) :=
  TransferAllSpatial g s × TransferAllTemporal g s

abbrev TransferSpatialIndex (s : RectangularSides) :=
  TransferTimeIndex s × (TransferSpatialSite s × SpaceAxis)

abbrev TransferTemporalIndex (s : RectangularSides) :=
  TransferTimeIndex s × TransferSpatialSite s

def transferSpatialLinkIndex (s : RectangularSides)
    (a : TransferSpatialIndex s) : RectangularSite s × Axis :=
  (transferJoinSite a.1 a.2.1, a.2.2.castSucc)

def transferTemporalLinkIndex (s : RectangularSides)
    (a : TransferTemporalIndex s) : RectangularSite s × Axis :=
  (transferJoinSite a.1 a.2, timeAxis)

def transferLinkIndexSplit (s : RectangularSides)
    (e : RectangularSite s × Axis) :
    TransferSpatialIndex s ⊕ TransferTemporalIndex s :=
  Fin.lastCases
    (Sum.inr (e.1 timeAxis, transferSpaceOf e.1))
    (fun i : SpaceAxis => Sum.inl (e.1 timeAxis, (transferSpaceOf e.1, i))) e.2

@[simp] theorem transferLinkIndexSplit_spatial (s : RectangularSides)
    (x : RectangularSite s) (i : SpaceAxis) :
    transferLinkIndexSplit s (x, i.castSucc) =
      Sum.inl (x timeAxis, (transferSpaceOf x, i)) := by
  simp only [transferLinkIndexSplit, Fin.lastCases_castSucc]

@[simp] theorem transferLinkIndexSplit_time (s : RectangularSides)
    (x : RectangularSite s) :
    transferLinkIndexSplit s (x, timeAxis) =
      Sum.inr (x timeAxis, transferSpaceOf x) := by
  change transferLinkIndexSplit s (x, Fin.last 3) =
    Sum.inr (x timeAxis, transferSpaceOf x)
  simp only [transferLinkIndexSplit, Fin.lastCases_last]

/-- Every original link index occurs exactly once in the two classes. -/
def transferLinkIndexEquiv (s : RectangularSides) :
    (TransferSpatialIndex s ⊕ TransferTemporalIndex s) ≃
      (RectangularSite s × Axis) where
  toFun := Sum.elim (transferSpatialLinkIndex s) (transferTemporalLinkIndex s)
  invFun := transferLinkIndexSplit s
  left_inv := by
    intro q
    cases q with
    | inl a =>
      rcases a with ⟨t, x, i⟩
      change transferLinkIndexSplit s (transferSpatialLinkIndex s (t, (x, i))) =
        Sum.inl (t, (x, i))
      simp only [transferSpatialLinkIndex, transferLinkIndexSplit_spatial,
        transferJoinSite_time, transferSpaceOf_join]
    | inr a =>
      rcases a with ⟨t, x⟩
      change transferLinkIndexSplit s (transferTemporalLinkIndex s (t, x)) =
        Sum.inr (t, x)
      simp only [transferTemporalLinkIndex, transferLinkIndexSplit_time,
        transferJoinSite_time, transferSpaceOf_join]
  right_inv := by
    rintro ⟨x, i⟩
    refine Fin.lastCases ?_ ?_ i
    · change Sum.elim (transferSpatialLinkIndex s) (transferTemporalLinkIndex s)
        (transferLinkIndexSplit s (x, timeAxis)) = (x, timeAxis)
      rw [transferLinkIndexSplit_time]
      change (transferJoinSite (x timeAxis) (transferSpaceOf x), timeAxis) =
        (x, timeAxis)
      rw [transferJoinSite_split]
    · intro j
      change Sum.elim (transferSpatialLinkIndex s) (transferTemporalLinkIndex s)
        (transferLinkIndexSplit s (x, j.castSucc)) = (x, j.castSucc)
      rw [transferLinkIndexSplit_spatial]
      change (transferJoinSite (x timeAxis) (transferSpaceOf x), j.castSucc) =
        (x, j.castSucc)
      rw [transferJoinSite_split]

/-- Strengthen the verified raw link equivalence to a measurable equivalence. -/
def transferLayerMeasurableEquiv (g : GaugeGroup) (s : RectangularSides) :
    RectangularConfiguration g s ≃ᵐ TransferLayerPair g s where
  toEquiv := transferLinkEquiv g s
  measurable_toFun := by
    change Measurable (fun U : RectangularConfiguration g s =>
      (transferSpatialLayers U, transferTemporalLayers U))
    apply Measurable.prodMk
    · apply measurable_pi_lambda
      intro t
      apply measurable_pi_lambda
      intro e
      exact measurable_pi_apply (transferJoinSite t e.1, e.2.castSucc)
    · apply measurable_pi_lambda
      intro t
      apply measurable_pi_lambda
      intro x
      exact measurable_pi_apply (transferJoinSite t x, timeAxis)
  measurable_invFun := by
    change Measurable (fun p : TransferLayerPair g s => transferAssemble p.1 p.2)
    apply measurable_pi_lambda
    rintro ⟨x, i⟩
    refine Fin.lastCases ?_ ?_ i
    · change Measurable (fun p : TransferLayerPair g s =>
        transferAssemble p.1 p.2 (x, Fin.last 3))
      simp only [transferAssemble, Fin.lastCases_last]
      have h : Measurable (fun p : TransferLayerPair g s => p.2 (x timeAxis)) :=
        (measurable_pi_apply (x timeAxis)).comp measurable_snd
      exact (measurable_pi_apply (transferSpaceOf x)).comp h
    · intro j
      simp only [transferAssemble, Fin.lastCases_castSucc]
      have h : Measurable (fun p : TransferLayerPair g s => p.1 (x timeAxis)) :=
        (measurable_pi_apply (x timeAxis)).comp measurable_fst
      exact (measurable_pi_apply (transferSpaceOf x, j)).comp h

theorem transferAssemble_at_spatial {g : GaugeGroup} {s : RectangularSides}
    (p : TransferLayerPair g s) (a : TransferSpatialIndex s) :
    transferAssemble p.1 p.2 (transferSpatialLinkIndex s a) = p.1 a.1 a.2 := by
  exact congrFun (congrFun (transferSpatialLayers_assemble p.1 p.2) a.1) a.2

theorem transferAssemble_at_temporal {g : GaugeGroup} {s : RectangularSides}
    (p : TransferLayerPair g s) (a : TransferTemporalIndex s) :
    transferAssemble p.1 p.2 (transferTemporalLinkIndex s a) = p.2 a.1 a.2 := by
  exact congrFun (congrFun (transferTemporalLayers_assemble p.1 p.2) a.1) a.2

/-- Exactly the prior used in rectangularWilsonPartition, not its density. -/
def transferRectangularPrior {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) : Measure (RectangularConfiguration g s) :=
  Measure.pi (fun _ => C.haar)

def transferAllSpatialPrior {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) : Measure (TransferAllSpatial g s) :=
  Measure.pi (fun _ => transferSpatialPrior C s)

def transferAllTemporalPrior {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) : Measure (TransferAllTemporal g s) :=
  Measure.pi (fun _ => transferTemporalPrior C s)

def transferLayerPrior {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) : Measure (TransferLayerPair g s) :=
  (transferAllSpatialPrior C s).prod (transferAllTemporalPrior C s)

/-- The preimage of each coordinate box under assembly factors into one
    spatial-layer box and one temporal-layer box. -/
theorem transferAssemble_preimage_box {g : GaugeGroup} {s : RectangularSides}
    (B : RectangularSite s × Axis → Set g.image) :
    (fun p : TransferLayerPair g s => transferAssemble p.1 p.2) ⁻¹'
        (Set.univ.pi B) =
      (Set.univ.pi (fun t : TransferTimeIndex s =>
        Set.univ.pi (fun e : TransferSpatialSite s × SpaceAxis =>
          B (transferSpatialLinkIndex s (t, e))))) ×ˢ
      (Set.univ.pi (fun t : TransferTimeIndex s =>
        Set.univ.pi (fun e : TransferSpatialSite s =>
          B (transferTemporalLinkIndex s (t, e))))) := by
  ext p
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
  constructor
  · intro h
    constructor
    · intro t e
      rw [← transferAssemble_at_spatial p (t, e)]
      exact h (transferSpatialLinkIndex s (t, e))
    · intro t e
      rw [← transferAssemble_at_temporal p (t, e)]
      exact h (transferTemporalLinkIndex s (t, e))
  · rintro ⟨hS, hT⟩ e
    obtain ⟨q, hq⟩ := (transferLinkIndexEquiv s).surjective e
    rw [← hq]
    cases q with
    | inl a =>
      change transferAssemble p.1 p.2 (transferSpatialLinkIndex s a) ∈
        B (transferSpatialLinkIndex s a)
      rw [transferAssemble_at_spatial]
      exact hS a.1 a.2
    | inr a =>
      change transferAssemble p.1 p.2 (transferTemporalLinkIndex s a) ∈
        B (transferTemporalLinkIndex s a)
      rw [transferAssemble_at_temporal]
      exact hT a.1 a.2

/-- Finite products over link indices factor into the two classes. -/
theorem transferLinkProduct_factor {s : RectangularSides}
    (f : RectangularSite s × Axis → ENNReal) :
    ((∏ t : TransferTimeIndex s,
        ∏ e : TransferSpatialSite s × SpaceAxis,
          f (transferSpatialLinkIndex s (t, e))) *
      (∏ t : TransferTimeIndex s,
        ∏ e : TransferSpatialSite s,
          f (transferTemporalLinkIndex s (t, e)))) =
      ∏ e : RectangularSite s × Axis, f e := by
  classical
  calc
    _ = (∏ a : TransferSpatialIndex s, f (transferSpatialLinkIndex s a)) *
        (∏ a : TransferTemporalIndex s, f (transferTemporalLinkIndex s a)) := by
      simp only [Fintype.prod_prod_type]
    _ = ∏ q : TransferSpatialIndex s ⊕ TransferTemporalIndex s,
          f (transferLinkIndexEquiv s q) := by
      rw [Fintype.prod_sum_type] <;> rfl
    _ = ∏ e : RectangularSite s × Axis, f e :=
      (transferLinkIndexEquiv s).prod_comp f

/- Isolate generic typeclass inference from the very large concrete gauge
   and lattice types. Every probability measure is finite and sigma-finite. -/
private theorem transferSigmaFinite_of_probability {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (h : IsProbabilityMeasure μ) :
    SigmaFinite μ := by
  letI : IsProbabilityMeasure μ := h
  letI : IsFiniteMeasure μ := inferInstance
  exact IsFiniteMeasure.toSigmaFinite μ

private theorem transferSFinite_of_probability {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (h : IsProbabilityMeasure μ) :
    SFinite μ := by
  letI : SigmaFinite μ := transferSigmaFinite_of_probability μ h
  infer_instance

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- The exact Haar product measure is preserved by assembly; no gauge
    quotient or disintegration of the interacting Wilson law is involved. -/
theorem transferAssemble_measurePreserving {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    MeasurePreserving (fun p : TransferLayerPair g s => transferAssemble p.1 p.2)
      (transferLayerPrior C s) (transferRectangularPrior C s) := by
  classical
  letI : IsProbabilityMeasure C.haar := C.probability
  letI hSpatial : IsProbabilityMeasure (transferSpatialPrior C s) := by
    unfold transferSpatialPrior
    infer_instance
  letI hTemporal : IsProbabilityMeasure (transferTemporalPrior C s) := by
    unfold transferTemporalPrior
    infer_instance
  letI : IsProbabilityMeasure (transferAllSpatialPrior C s) := by
    unfold transferAllSpatialPrior
    infer_instance
  letI hAllTemporal : IsProbabilityMeasure (transferAllTemporalPrior C s) := by
    unfold transferAllTemporalPrior
    infer_instance
  -- Supply the exact instances before using the product-measure lemmas.
  letI : SigmaFinite C.haar :=
    transferSigmaFinite_of_probability C.haar C.probability
  letI : SigmaFinite (transferSpatialPrior C s) :=
    transferSigmaFinite_of_probability (transferSpatialPrior C s) hSpatial
  letI : SigmaFinite (transferTemporalPrior C s) :=
    transferSigmaFinite_of_probability (transferTemporalPrior C s) hTemporal
  letI : SFinite (transferAllTemporalPrior C s) :=
    transferSFinite_of_probability (transferAllTemporalPrior C s) hAllTemporal
  have hm : Measurable (fun p : TransferLayerPair g s =>
      transferAssemble p.1 p.2) :=
    (transferLayerMeasurableEquiv g s).symm.measurable
  refine ⟨hm, ?_⟩
  unfold transferRectangularPrior
  symm
  apply Measure.pi_eq
  intro B hB
  have hbox : MeasurableSet (Set.univ.pi B) :=
    MeasurableSet.pi Set.countable_univ (fun i _ => hB i)
  rw [Measure.map_apply hm hbox, transferAssemble_preimage_box]
  rw [transferLayerPrior, Measure.prod_prod]
  simp only [transferAllSpatialPrior, transferAllTemporalPrior, Measure.pi_pi]
  simp only [transferSpatialPrior, transferTemporalPrior, Measure.pi_pi]
  exact transferLinkProduct_factor (fun e => C.haar (B e))

end YangMills

#check @YangMills.transferLinkIndexEquiv
#print axioms YangMills.transferLinkIndexEquiv
#check @YangMills.transferLayerMeasurableEquiv
#print axioms YangMills.transferLayerMeasurableEquiv
#print axioms YangMills.transferAssemble_at_spatial
#print axioms YangMills.transferAssemble_at_temporal
#print axioms YangMills.transferAssemble_preimage_box
#print axioms YangMills.transferLinkProduct_factor
#check @YangMills.transferAssemble_measurePreserving
#print axioms YangMills.transferAssemble_measurePreserving
