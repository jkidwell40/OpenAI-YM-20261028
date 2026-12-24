import SpectralEnergyBridge
import LorentzMassGapApplication

/-!
# Stage 7: integrated conditional phase agreement, energy gap, and mass gap

STATUS: CANDIDATE. This file is not Lean-compiled locally.

This combines previously kernel-checked conditional theorems; it does not
prove `UniformMixedClustering` or the nonperturbative finite-box estimate.

No theorem statements or proofs in the verified dependency files are changed.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Nonperturbative YM.Boundary

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order}
  {S : Table C.book}
variable (F : Final C p S)
  (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- For the constructed hierarchy, `Properties` and uniform mixed clustering
    suffice for phase agreement, a spectral energy gap and a mass gap.
    The clustering hypothesis is not proved here. -/
theorem constructed_phaseEnergyMass_of_uniformMixedClustering
    (order : ℕ → ℕ)
    (hProps : (hierarchy F Q).Properties order)
    (hMix : (hierarchy F Q).UniformMixedClustering) :
    (hierarchy F Q).PhasesAgreeOnSeparated ∧
      (hierarchy F Q).HasEnergyGap ∧
      (hierarchy F Q).HasMassGap := by
  have hPhase : (hierarchy F Q).PhasesAgreeOnSeparated :=
    Hierarchy.phaseCollapseObligation_holds (hierarchy F Q) order hProps
      (phasewiseDiagonal_hierarchy F Q) hMix
  have hEnergy : (hierarchy F Q).HasEnergyGap :=
    constructed_hasEnergyGap_of_uniformMixedClustering F Q order hProps hMix
  have hMass : (hierarchy F Q).HasMassGap :=
    constructed_energyGapToMassGapObligation F Q order hProps hEnergy
  exact ⟨hPhase, hEnergy, hMass⟩

end YangMills

/-- The public existence witnesses from `YangMills.constructed` also
    satisfy conditional phase agreement, energy-gap, and mass-gap conclusions.
    In particular, `Properties` is supplied by the upstream construction;
    `UniformMixedClustering` remains an unproved hypothesis. -/
theorem YangMills.jointExistence_with_conditional_massGap :
    ∀ g : YangMills.GaugeGroup, g.IsSimple →
      ∃ C : YangMills.WilsonFamily g, YangMills.WilsonRegularity C ∧
        ∀ p : ℕ → ℕ, StrictMono p →
          ∃ q : ℕ → ℕ, StrictMono q ∧
            ∃ T : YangMills.Hierarchy C, T.Properties (p ∘ q) ∧
              (T.UniformMixedClustering →
                T.PhasesAgreeOnSeparated ∧ T.HasEnergyGap ∧ T.HasMassGap) := by
  intro g hg
  obtain ⟨C, _, _, reg, orders⟩ := YangMills.constructed.{0,0} g hg 1 zero_lt_one
  refine ⟨YangMills.wilsonFamily C, reg, fun p hp => ?_⟩
  let a : YM.Extraction.Order := ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨q, S, F, L, Q, M, X, core, _⟩ := orders a
  exact ⟨q.per, q.per.monotone, YangMills.hierarchy F Q, core,
    fun hMix =>
      YangMills.constructed_phaseEnergyMass_of_uniformMixedClustering
        F Q _ core hMix⟩

#check @YangMills.constructed_phaseEnergyMass_of_uniformMixedClustering
#check @YangMills.jointExistence_with_conditional_massGap
#print axioms YangMills.constructed_phaseEnergyMass_of_uniformMixedClustering
#print axioms YangMills.jointExistence_with_conditional_massGap
