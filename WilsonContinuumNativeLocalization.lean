import WilsonContinuumPhaseDecay

/-!
# Stage 9U — Actual native reflection and finite open-block localization

Verified baseline 8630dc2b6ab9d144663fbe382247b1837148ee6d (726 reports).
The native construction's calibrated cylinder insertions obey exact
signed reflection and conjugation at every sufficiently fine cutoff.
Match the native pull to the actual transfer spatial and temporal links.

For a finite product of these insertions, explicitly extend the links
of an open block by harmless identity links outside the block.
If every read edge is covered, native locality proves that the mark
does not depend on the extension. Its measurability and finite bound
follow from the existing actual public moment regularity.

Geometric coverage at all placements and approximation by separated
continuum test functions are not proved here. Neither is the seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization

open MeasureTheory Set
open scoped BigOperators Classical

section NativeReflection
variable {g : GaugeGroup} (C : YM.Family g.core)

/-- The exact actual reflected token insertion, not just a law for
the expectation. The cutoff must fit the token's reference level. -/
theorem reflectedInsertion (h : C.Makes) (N p : ℕ)
    (v : C.book.Token) (hv : C.ref v.1 ≤ N)
    (a : YM.Axis) (x b : YM.Lattice.Site (C.side N p))
    (U : Configuration g (C.side N p)) :
    C.seen (N := N) (p := p) (C.book.reflectedToken a v)
      (YM.Lattice.affine (YM.Signed.mirror a) b x) U =
    star (C.seen (N := N) (p := p) v x
      (YM.Lattice.pull (YM.Signed.mirror a) b U)) := by
  change C.O N p ((C.labels.level v.1).act (YM.Signed.mirror a).ortho (star v.2))
      (YM.Lattice.affine (YM.Signed.mirror a) b x) U =
    star (C.O N p v.2 x (YM.Lattice.pull (YM.Signed.mirror a) b U))
  rw [C.rotated h hv (star v.2) (YM.Signed.mirror a) x b U]
  exact C.reality h hv v.2 x (YM.Lattice.pull (YM.Signed.mirror a) b U)

/-- Products of the actual insertions transform with one common pull.
Complex conjugation of the product is exact at the same N,p. -/
theorem reflectedProduct (h : C.Makes) (N p r : ℕ)
    (v : Fin r → C.book.Token) (hv : ∀ j, C.ref (v j).1 ≤ N)
    (a : YM.Axis) (x : Fin r → YM.Lattice.Site (C.side N p))
    (b : YM.Lattice.Site (C.side N p))
    (U : Configuration g (C.side N p)) :
    (∏ j, C.seen (N := N) (p := p) (C.book.reflectedToken a (v j))
      (YM.Lattice.affine (YM.Signed.mirror a) b (x j)) U) =
    star (∏ j, C.seen (N := N) (p := p) (v j) (x j)
      (YM.Lattice.pull (YM.Signed.mirror a) b U)) := by
  let f : Fin r → ℂ := fun j => C.seen (N := N) (p := p) (v j) (x j)
    (YM.Lattice.pull (YM.Signed.mirror a) b U)
  calc
    _ = ∏ j, star (f j) := Finset.prod_congr rfl (fun j _ =>
      reflectedInsertion C h N p (v j) (hv j) a (x j) b U)
    _ = star (∏ j, f j) := (map_prod (starRingEnd ℂ) f Finset.univ).symm

end NativeReflection

section LinkReflection
-- On a cube, rectangular coordinates are definitionally homogeneous.
-- Make that fact available to typeclass search in this section only.
attribute [local reducible] cubeSides

variable {g : GaugeGroup} {l : ℕ+}

/-- Pure Euclidean time reflection followed by a literal time shift. -/
theorem mirrorAffine_join (b t : TransferTimeIndex (cubeSides l))
    (x : TransferSpatialSite (cubeSides l)) :
    YM.Lattice.affine (R := ZMod l.val) (YM.Signed.mirror YM.timeAxis)
      (transferJoinSite (s := cubeSides l) b 0)
      (transferJoinSite (s := cubeSides l) t x) =
    transferJoinSite (s := cubeSides l) (b-t) x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · change -(transferJoinSite (s := cubeSides l) t x) timeAxis +
      (transferJoinSite (s := cubeSides l) b 0) timeAxis =
      (transferJoinSite (s := cubeSides l) (b-t) x) timeAxis
    simp only [transferJoinSite_time] <;> ring
  · intro j
    have hj : YM.timeAxis ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    have ha : (YM.Signed.mirror YM.timeAxis).act (R := ZMod l.val)
        (transferJoinSite (s := cubeSides l) t x) j.castSucc =
        (transferJoinSite (s := cubeSides l) t x) j.castSucc := by
      simp [YM.Signed.act, YM.Signed.mirror, hj]
    change @HAdd.hAdd (ZMod l.val) (ZMod l.val) (ZMod l.val) inferInstance
        ((YM.Signed.mirror YM.timeAxis).act (R := ZMod l.val)
          (transferJoinSite (s := cubeSides l) t x) j.castSucc)
        ((transferJoinSite (s := cubeSides l) b 0) j.castSucc) =
        (transferJoinSite (s := cubeSides l) (b-t) x) j.castSucc
    simp only [ha, transferJoinSite_space, Pi.zero_apply, add_zero]

/-- Spatial links are merely reordered by native time reflection. -/
theorem mirrorSpatialLayers (b t : TransferTimeIndex (cubeSides l))
    (U : Configuration g l) :
    transferSpatialLayers (s := cubeSides l)
      (YM.Lattice.pull (YM.Signed.mirror YM.timeAxis)
        (transferJoinSite (s := cubeSides l) b 0) U) t =
    transferSpatialLayers (s := cubeSides l) U (b-t) := by
  funext e
  rcases e with ⟨x,i⟩
  have hi : YM.timeAxis ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  have hdir : (YM.Lattice.posDir i.castSucc).rotate
      (YM.Signed.mirror YM.timeAxis) = YM.Lattice.posDir i.castSucc := by
    simp [YM.Lattice.posDir, YM.Lattice.Step.rotate, YM.Signed.mirror, hi]
  unfold transferSpatialLayers YM.Lattice.pull
  rw [hdir, YM.Lattice.Step.pos_read]
  change U (YM.Lattice.affine (R := ZMod l.val) (YM.Signed.mirror YM.timeAxis)
      (transferJoinSite (s := cubeSides l) b 0)
      (transferJoinSite (s := cubeSides l) t x), i.castSucc) =
    U (transferJoinSite (s := cubeSides l) (b-t) x, i.castSucc)
  rw [mirrorAffine_join]

/-- A positive temporal link under reflection starts at b-t-1 and
is inverted. The shift by one is essential for link orientation. -/
theorem mirrorTemporalLayers (b t : TransferTimeIndex (cubeSides l))
    (U : Configuration g l) :
    transferTemporalLayers (s := cubeSides l)
      (YM.Lattice.pull (YM.Signed.mirror YM.timeAxis)
        (transferJoinSite (s := cubeSides l) b 0) U) t =
    (transferTemporalLayers (s := cubeSides l) U (b-t-1))⁻¹ := by
  funext x
  have hdir : (YM.Lattice.posDir YM.timeAxis).rotate
      (YM.Signed.mirror YM.timeAxis) = YM.Lattice.negDir YM.timeAxis := by
    simp [YM.Lattice.posDir, YM.Lattice.negDir, YM.Lattice.Step.rotate,
      YM.Signed.mirror]
  have hsite : @HSub.hSub (YM.Four (ZMod l.val)) (YM.Four (ZMod l.val))
      (YM.Four (ZMod l.val)) inferInstance
      (transferJoinSite (s := cubeSides l) (b-t) x)
      (YM.Lattice.step (S := ZMod l.val) YM.timeAxis) =
      transferJoinSite (s := cubeSides l) (b-t-1) x := by
    have hh := transferJoinSite_timeStep (s := cubeSides l) (b-t-1) x
    rw [show b-t-1+1 = b-t by ring] at hh
    change transferJoinSite (s := cubeSides l) (b-t) x =
      @HAdd.hAdd (YM.Four (ZMod l.val)) (YM.Four (ZMod l.val))
        (YM.Four (ZMod l.val)) inferInstance
        (transferJoinSite (s := cubeSides l) (b-t-1) x)
        (YM.Lattice.step (S := ZMod l.val) YM.timeAxis) at hh
    exact (eq_sub_iff_add_eq.mpr hh.symm).symm
  unfold transferTemporalLayers YM.Lattice.pull
  rw [hdir, YM.Lattice.Step.neg_read]
  change (U (YM.Lattice.affine (R := ZMod l.val) (YM.Signed.mirror YM.timeAxis)
      (transferJoinSite (s := cubeSides l) b 0)
      (transferJoinSite (s := cubeSides l) t x) -
      YM.Lattice.step (S := ZMod l.val) YM.timeAxis, timeAxis))⁻¹ =
    (U (transferJoinSite (s := cubeSides l) (b-t-1) x, timeAxis))⁻¹
  rw [mirrorAffine_join, hsite]

end LinkReflection

section Block
variable {g : GaugeGroup} {s : RectangularSides} {k : ℕ}

/-- Data of a block: k+1 time edges at the given indices, and its
terminal spatial vertex. This uses exactly the existing open-block type. -/
def nativeBlockData (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) (U : RectangularConfiguration g s) :
    WilsonOpenBlockData g s k :=
  ((transferSpatialLayers U (σ 0), transferSpatialLayers U b),
    ((fun j => transferSpatialLayers U (σ j.succ)),
      fun j => transferTemporalLayers U (σ j)))

/-- The existing four-segment periodic cut uses this very data. -/
theorem periodicBlockData_native (lengths : Fin 4 → ℕ)
    (e : TransferBlockIndex lengths ≃ TransferTimeIndex s)
    (i : Fin 4) (U : RectangularConfiguration g s) :
    transferPeriodicBlockData lengths e (transferSpatialLayers U,transferTemporalLayers U) i =
      nativeBlockData (k := lengths i) (fun j => e ⟨i,j⟩) (e ⟨i+1,0⟩) U := rfl

/-- Fill a spatial layer from its stored vertex, with identity only
outside. Choice does not select a configuration or change the model. -/
def fillSpatial (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) (q : WilsonOpenBlockData g s k) :
    TransferTimeIndex s → TransferSpatialLinks g s :=
  fun t => if t = b then q.1.2
    else if h : ∃ j, σ j = t then Fin.cases q.1.1 q.2.1 (Classical.choose h)
    else 1

def fillTemporal (σ : Fin (k+1) → TransferTimeIndex s)
    (q : WilsonOpenBlockData g s k) :
    TransferTimeIndex s → TransferTemporalLinks g s :=
  fun t => if h : ∃ j, σ j = t then q.2.2 (Classical.choose h) else 1

def fillBlock (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) (q : WilsonOpenBlockData g s k) :
    RectangularConfiguration g s :=
  transferAssemble (fillSpatial σ b q) (fillTemporal σ q)

theorem fillSpatial_read (σ : Fin (k+1) → TransferTimeIndex s)
    (b t : TransferTimeIndex s) (U : RectangularConfiguration g s)
    (h : t = b ∨ ∃ j, σ j = t) :
    fillSpatial σ b (nativeBlockData σ b U) t = transferSpatialLayers U t := by
  by_cases hb : t = b
  · simp [fillSpatial, nativeBlockData, hb]
  · have hj := h.resolve_left hb
    simp only [fillSpatial, if_neg hb, dif_pos hj, nativeBlockData]
    have he := Classical.choose_spec hj
    have hcase (j : Fin (k+1)) :
        Fin.cases (transferSpatialLayers U (σ 0))
          (fun l => transferSpatialLayers U (σ l.succ)) j =
          transferSpatialLayers U (σ j) := by
      refine Fin.cases ?_ (fun l => ?_) j <;> rfl
    rw [hcase, he]

theorem fillTemporal_read (σ : Fin (k+1) → TransferTimeIndex s)
    (b t : TransferTimeIndex s) (U : RectangularConfiguration g s)
    (h : ∃ j, σ j = t) :
    fillTemporal σ (nativeBlockData σ b U) t = transferTemporalLayers U t := by
  simp only [fillTemporal, dif_pos h, nativeBlockData]
  rw [Classical.choose_spec h]

theorem fillSpatial_measurable (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) :
    Measurable (fillSpatial (g := g) σ b) := by
  apply measurable_pi_lambda
  intro t
  by_cases hb : t = b
  · simpa only [fillSpatial, if_pos hb, Function.comp_def] using
      (measurable_snd.comp measurable_fst :
        Measurable (fun q : WilsonOpenBlockData g s k => q.1.2))
  · by_cases h : ∃ j, σ j = t
    · simp only [fillSpatial, if_neg hb, dif_pos h]
      generalize Classical.choose h = j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cases_zero, Function.comp_def] using
          (measurable_fst.comp measurable_fst :
            Measurable (fun q : WilsonOpenBlockData g s k => q.1.1))
      · simpa only [Fin.cases_succ, Function.comp_def] using
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd) :
            Measurable (fun q : WilsonOpenBlockData g s k => q.2.1 i))
    · simpa only [fillSpatial, if_neg hb, dif_neg h] using
        (measurable_const : Measurable (fun _ : WilsonOpenBlockData g s k =>
          (1 : TransferSpatialLinks g s)))

theorem fillTemporal_measurable (σ : Fin (k+1) → TransferTimeIndex s) :
    Measurable (fillTemporal (g := g) σ) := by
  apply measurable_pi_lambda
  intro t
  by_cases h : ∃ j, σ j = t
  · simpa only [fillTemporal, dif_pos h, Function.comp_def] using
      ((measurable_pi_apply (Classical.choose h)).comp (measurable_snd.comp measurable_snd) :
        Measurable (fun q : WilsonOpenBlockData g s k => q.2.2 (Classical.choose h)))
  · simpa only [fillTemporal, dif_neg h] using
      (measurable_const : Measurable (fun _ : WilsonOpenBlockData g s k =>
        (1 : TransferTemporalLinks g s)))

theorem fillBlock_measurable (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) :
    Measurable (fillBlock (g := g) σ b) := by
  exact (transferLayerMeasurableEquiv g s).symm.measurable.comp
    ((fillSpatial_measurable (g := g) σ b).prodMk (fillTemporal_measurable (g := g) σ))

/-- Coverage is tested on the actual positive oriented links.
The last spatial vertex contains no outgoing temporal edge. -/
def EdgeCovered (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) (e : RectangularSite s × Axis) : Prop :=
  if e.2 = timeAxis then ∃ j, σ j = e.1 timeAxis
  else e.1 timeAxis = b ∨ ∃ j, σ j = e.1 timeAxis

theorem fillBlock_read (σ : Fin (k+1) → TransferTimeIndex s)
    (b : TransferTimeIndex s) (U : RectangularConfiguration g s)
    (e : RectangularSite s × Axis) (h : EdgeCovered σ b e) :
    fillBlock σ b (nativeBlockData σ b U) e = U e := by
  rcases e with ⟨x,i⟩
  revert h
  refine Fin.lastCases ?_ (fun j => ?_) i
  · intro h
    change EdgeCovered σ b (x,timeAxis) at h
    have ht : ∃ j, σ j = x timeAxis := by
      change (if timeAxis = timeAxis then ∃ j, σ j = x timeAxis
        else x timeAxis = b ∨ ∃ j, σ j = x timeAxis) at h
      rw [if_pos (show timeAxis = timeAxis from rfl)] at h
      exact h
    change fillBlock σ b (nativeBlockData σ b U) (x,Fin.last 3) = U (x,timeAxis)
    simp only [fillBlock, transferAssemble, Fin.lastCases_last]
    rw [fillTemporal_read σ b (x timeAxis) U ht] <;>
      simp only [transferTemporalLayers, transferJoinSite_split]
  · intro h
    have hi : j.castSucc ≠ timeAxis := Fin.castSucc_ne_last j
    have ht : x timeAxis = b ∨ ∃ z, σ z = x timeAxis := by
      simpa [EdgeCovered, hi] using h
    simp only [fillBlock, transferAssemble, Fin.lastCases_castSucc]
    rw [fillSpatial_read σ b (x timeAxis) U ht] <;>
      simp only [transferSpatialLayers, transferJoinSite_split]

end Block

section Localization
variable {g : GaugeGroup} (C : YM.Family g.core)

/-- Actual monomial mark, with the same reference tokens, field stencil,
cutoff and Wilson volume. The only geometric requirement is coverage
of every edge with both endpoints in each token's native footprint. -/
theorem nativeProduct_localizes (hReg : WilsonRegularity (wilsonFamily C))
    (N p k r : ℕ) (v : Fin r → C.book.Token)
    (x : Fin r → YM.Lattice.Site (C.side N p))
    (σ : Fin (k+1) → TransferTimeIndex (cubeSides (C.side N p)))
    (b : TransferTimeIndex (cubeSides (C.side N p)))
    (hCover : ∀ j (e : YM.Lattice.Edge (YM.Lattice.Site (C.side N p))),
      e.1 ∈ (C.localSection (v j).1).footprint (x j) →
      e.1 + YM.Lattice.step e.2 ∈ (C.localSection (v j).1).footprint (x j) →
      EdgeCovered σ b e) :
    ∃ F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ,
      Measurable F ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ q, ‖F q‖ ≤ M) ∧
      ∀ U : Configuration g (C.side N p),
        F (nativeBlockData σ b U) =
          ∏ j, C.seen (N := N) (p := p) (v j) (x j) U := by
  let P : Configuration g (C.side N p) → ℂ :=
    fun U => ∏ j, C.seen (N := N) (p := p) (v j) (x j) U
  obtain ⟨hP,M,hM⟩ := wilsonPublicMoment_mark_regular (wilsonFamily C) hReg N p r v x
  let F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ :=
    fun q => P (fillBlock σ b q)
  have hPm : Measurable P := hP
  refine ⟨F,hPm.comp (fillBlock_measurable (g := g) σ b),
    max M 0,le_max_right _ _,?_,?_⟩
  · intro q
    exact (hM (fillBlock σ b q)).trans (le_max_left _ _)
  · intro U
    change (∏ j, C.seen (N := N) (p := p) (v j) (x j)
      (fillBlock σ b (nativeBlockData σ b U))) = _
    apply Finset.prod_congr rfl
    intro j _
    apply C.localO N p (v j).1 (v j).2 (x j)
    intro e he he'
    exact fillBlock_read σ b U e (hCover j e he he')

end Localization
end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.reflectedInsertion
#print axioms YangMills.WilsonNativeLocalization.reflectedProduct
#print axioms YangMills.WilsonNativeLocalization.mirrorAffine_join
#print axioms YangMills.WilsonNativeLocalization.mirrorSpatialLayers
#print axioms YangMills.WilsonNativeLocalization.mirrorTemporalLayers
#print axioms YangMills.WilsonNativeLocalization.nativeBlockData
#print axioms YangMills.WilsonNativeLocalization.periodicBlockData_native
#print axioms YangMills.WilsonNativeLocalization.fillSpatial_read
#print axioms YangMills.WilsonNativeLocalization.fillTemporal_read
#print axioms YangMills.WilsonNativeLocalization.fillSpatial_measurable
#print axioms YangMills.WilsonNativeLocalization.fillTemporal_measurable
#print axioms YangMills.WilsonNativeLocalization.fillBlock_measurable
#print axioms YangMills.WilsonNativeLocalization.fillBlock_read
#print axioms YangMills.WilsonNativeLocalization.nativeProduct_localizes
