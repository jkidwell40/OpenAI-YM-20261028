import LorentzCovarianceCheckpoint
import LorentzBoostGeometry

/-!
# Stage 7, checkpoint 3: spectral covering and Lorentz energy-to-mass exclusion

STATUS: REVISED CANDIDATE; correction after first CI errors; not yet verified.

This file combines TWO previously kernel-checked checkpoints:
- `YM.Boundary.lorentz_null_preimage`: null spectral projection is
  transported to dual-Lorentz preimages.
- `YM.Mink.lowMassCone_covered`: every nonzero future-cone momentum below
  the invariant-mass threshold belongs to some open boosted energy strip.

The key null-covering step uses the support of EACH finite diagonal spectral
measure. It does NOT infer that an uncountable union of null sets is null.
A support point cannot belong to an open set of zero measure; hence the
entire low-mass cone is outside the measure's support.

The final theorem also uses the forward-cone spectrum hypothesis to exclude
spacelike momenta. No `sorry`, `admit`, custom axiom, or mass-gap premise.

This checkpoint addresses the BOUNDARY Wightman spectral representation,
not yet the constructed `Hierarchy.EnergyGapToMassGapObligation`.
-/

set_option autoImplicit false
noncomputable section

namespace YM.Mink
open Set MeasureTheory

/-- The low-mass forward-cone set is Borel, including its lightlike edge
    and excluding the origin. -/
theorem lowMassCone_measurableSet (delta : ℝ) :
    MeasurableSet (lowMassCone delta) := by
  have hCone : MeasurableSet cone := closed_cone.measurableSet
  have hNZ : MeasurableSet {p : E4 | p ≠ 0} :=
    (isClosed_singleton : IsClosed ({(0 : E4)})).measurableSet.compl
  have hM : MeasurableSet {p : E4 | m p < delta ^ 2} :=
    (isOpen_lt cont_m continuous_const).measurableSet
  unfold lowMassCone
  exact hCone.inter (hNZ.inter hM)

/-- The physical positive-energy low-mass set lies either in the covered
    forward cone or outside that cone, which the spectrum condition excludes. -/
theorem massRegion_subset_lowMassCone_union_coneCompl (delta : ℝ) :
    {p : E4 | 0 < time p ∧ m p < delta ^ 2} ⊆
      lowMassCone delta ∪ coneᶜ := by
  intro p hp
  by_cases hc : p ∈ cone
  · left
    change p ∈ cone ∧ p ≠ 0 ∧ m p < delta ^ 2
    refine ⟨hc, ?_, hp.2⟩
    intro hz
    subst p
    have hh : (0 : ℝ) < 0 := by simpa using hp.1
    exact (lt_irrefl _ hh)
  · exact Or.inr hc

/-- The target invariant-mass region is Borel. -/
theorem massRegion_measurableSet (delta : ℝ) :
    MeasurableSet {p : E4 | 0 < time p ∧ m p < delta ^ 2} :=
  ((isOpen_lt continuous_const clock_cont).inter
    (isOpen_lt cont_m continuous_const)).measurableSet

end YM.Mink

namespace YM.Boundary
open MeasureTheory Set

variable {G : Gauge} {L : Register G} {S : Table L}

/-- Open null dual-boost strips cannot contain a support point. Thus the
    *entire* low-mass forward cone has zero spectral projection, even though
    its open cover is indexed by an uncountable Lorentz group. -/
theorem lowMassCone_null_of_energyStrip_null
    (R : Wightman S)
    (hSpec : R.action.orbit.Spectrum R.momentum)
    {delta : ℝ} (hdelta : 0 < delta)
    (hEnergy : R.momentum.region (Mink.energyStrip delta) = 0) :
    R.momentum.region (Mink.lowMassCone delta) = 0 := by
  have hM : MeasurableSet (Mink.lowMassCone delta) :=
    Mink.lowMassCone_measurableSet delta
  ext1 v
  apply (R.momentum.null_pair hM v).mp
  let μ : Measure E4 := R.momentum.diagonal v
  have hOutside : Mink.lowMassCone delta ⊆ (μ.support)ᶜ := by
    intro p hp hSupp
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp
      (Mink.lowMassCone_covered delta hdelta hp)
    let U : Set E4 :=
      (Mink.Lorentz.act (Mink.Lorentz.dual g)) ⁻¹' Mink.energyStrip delta
    have hU : IsOpen U := Mink.energyStrip_preimage_isOpen delta g
    have hNullP : R.momentum.region U = 0 :=
      lorentz_null_preimage R hSpec g (Mink.energyStrip delta)
        (Mink.energyStrip_isOpen delta).measurableSet hEnergy
    have hNullμ : μ U = 0 := by
      exact (R.momentum.null_pair hU.measurableSet v).mpr (by rw [hNullP]; rfl)
    have hPositive : 0 < μ U :=
      (Measure.mem_support_iff_forall p).mp hSupp U (hU.mem_nhds hg)
    exact (ne_of_gt hPositive) hNullμ
  exact measure_mono_null hOutside Measure.measure_compl_support

/-- In the presence of the forward-cone spectrum condition, excluding one
    positive-energy strip excludes every nonzero momentum of smaller
    invariant mass. This is the actual full-PVM statement, not a pointwise
    assertion about individual momentum eigenvectors. -/
theorem massRegion_null_of_energyStrip_null
    (R : Wightman S)
    (hSpec : R.action.orbit.Spectrum R.momentum)
    (hForward : R.momentum.region Mink.coneᶜ = 0)
    {delta : ℝ} (hdelta : 0 < delta)
    (hEnergy : R.momentum.region (Mink.energyStrip delta) = 0) :
    R.momentum.region
      {p : E4 | 0 < YM.time p ∧ Mink.m p < delta ^ 2} = 0 := by
  have hLow : R.momentum.region (Mink.lowMassCone delta) = 0 :=
    lowMassCone_null_of_energyStrip_null R hSpec hdelta hEnergy
  have hLowμ (v : R.operators.H) :
      (R.momentum.diagonal v) (Mink.lowMassCone delta) = 0 :=
    (R.momentum.null_pair (Mink.lowMassCone_measurableSet delta) v).mpr (by rw [hLow]; rfl)
  have hForwardμ (v : R.operators.H) :
      (R.momentum.diagonal v) Mink.coneᶜ = 0 :=
    (R.momentum.null_pair Mink.closed_cone.isOpen_compl.measurableSet v).mpr (by rw [hForward]; rfl)
  have hBorel :
      MeasurableSet {p : E4 | 0 < YM.time p ∧ Mink.m p < delta ^ 2} :=
    Mink.massRegion_measurableSet delta
  ext1 v
  apply (R.momentum.null_pair hBorel v).mp
  apply le_antisymm _ bot_le
  calc
    (R.momentum.diagonal v)
        {p : E4 | 0 < YM.time p ∧ Mink.m p < delta ^ 2}
        ≤ (R.momentum.diagonal v)
            (Mink.lowMassCone delta ∪ Mink.coneᶜ) :=
          measure_mono (Mink.massRegion_subset_lowMassCone_union_coneCompl delta)
    _ ≤ (R.momentum.diagonal v) (Mink.lowMassCone delta) +
          (R.momentum.diagonal v) Mink.coneᶜ := measure_union_le _ _
    _ = 0 := by rw [hLowμ v, hForwardμ v, zero_add]

end YM.Boundary

#check @YM.Mink.lowMassCone_measurableSet
#check @YM.Mink.massRegion_subset_lowMassCone_union_coneCompl
#check @YM.Mink.massRegion_measurableSet
#check @YM.Boundary.lowMassCone_null_of_energyStrip_null
#check @YM.Boundary.massRegion_null_of_energyStrip_null
#print axioms YM.Mink.lowMassCone_measurableSet
#print axioms YM.Mink.massRegion_subset_lowMassCone_union_coneCompl
#print axioms YM.Mink.massRegion_measurableSet
#print axioms YM.Boundary.lowMassCone_null_of_energyStrip_null
#print axioms YM.Boundary.massRegion_null_of_energyStrip_null
