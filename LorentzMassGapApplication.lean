import LorentzSpectralCovering
import HierarchyBridge

/-!
# Stage 7, checkpoint 4: apply the spectral-covering result to the public view

STATUS: CANDIDATE, NOT YET LEAN-COMPILED.

The upstream Wightman `Realizes`/public `W0` supplies both the spectrum
representation and the forward-cone spectral condition. Thus neither
Lorentz covariance nor positive-energy support is introduced as a new
unproved dynamical hypothesis.

The constructed hierarchy's `Properties` supplies `W0`; hence the
existing `EnergyGapToMassGapObligation` can be discharged once this file
compiles. It remains a conditional theorem: it DOES NOT establish
`UniformMixedClustering` or the physical Yang–Mills mass gap.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary MeasureTheory

variable {G : YM.Gauge} {L : YM.Register G} {S : YM.Table L}

/-- W0 gives spectral representation and support in the forward cone;
    the preceding theorem turns a positive-energy gap into an invariant
    mass gap for the same public Hilbert-space representation. -/
theorem view_hasMassGap_of_hasEnergyGap
    (R : YM.Boundary.Wightman S)
    (hW0 : (view R).W0)
    (hEnergy : (view R).HasEnergyGap) :
    (view R).HasMassGap := by
  have hSpec : R.action.orbit.Spectrum R.momentum := by
    intro v p
    exact hW0.spectralRepresentation v p
  have hForward : R.momentum.region YM.Mink.coneᶜ = 0 :=
    hW0.positiveEnergy
  obtain ⟨delta, hdelta, hStrip⟩ := hEnergy
  have hStrip' : R.momentum.region (YM.Mink.energyStrip delta) = 0 := hStrip
  refine ⟨delta, hdelta, ?_⟩
  exact YM.Boundary.massRegion_null_of_energyStrip_null R hSpec hForward
    hdelta hStrip'

end YangMills

namespace YangMills
open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order}
  {S : Table C.book}
variable (F : Final C p S)
  (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- The existing construction's W0 axioms discharge the last
    *spectral* implication in the conditional bridge. -/
theorem constructed_energyGapToMassGapObligation (order : ℕ → ℕ) :
    (hierarchy F Q).EnergyGapToMassGapObligation order := by
  intro hProps hEnergy
  exact view_hasMassGap_of_hasEnergyGap F.action
    hProps.reconstruction.axioms.w0 hEnergy

end YangMills

#check @YangMills.view_hasMassGap_of_hasEnergyGap
#check @YangMills.constructed_energyGapToMassGapObligation
#print axioms YangMills.view_hasMassGap_of_hasEnergyGap
#print axioms YangMills.constructed_energyGapToMassGapObligation
