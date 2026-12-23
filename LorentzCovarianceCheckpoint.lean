import MassGapBridgeSpec_v4
import YM.Fields.Spectrum

/-!
Stage 7, checkpoint 1: lift the upstream covariance of diagonal spectral
measures (YM.Boundary.Action.placed) to null spectral projections.

STATUS: CANDIDATE; not yet compiled against the repository toolchain.
No new physical hypotheses, no `sorry`, no modification of existing files.
This DOES NOT prove HasMassGap. The boost-covering geometry and subsequent
spectral exclusion are separate tasks.
-/

set_option autoImplicit false
noncomputable section

namespace YM.Boundary
open MeasureTheory Set

variable {G : Gauge} {L : Register G} {S : Table L}

/-- The actual field-theory PVM has the same diagonal measures as the
    canonical SNAG PVM attached to the translation representation. -/
private theorem diagonal_eq_action_measure (R : Wightman S)
    (hSpec : R.action.orbit.Spectrum R.momentum)
    (v : R.operators.H) :
    R.momentum.diagonal v = R.action.μ v := by
  apply Measure.ext_of_charFun
  ext1 b
  rw [hSpec, Action.μ, R.action.orbit.total]

/-- Lorentz covariance of the diagonal measure of the *actual* joint PVM.
    Derived from the upstream Action.placed theorem, not postulated. -/
theorem lorentz_diagonal_covariance (R : Wightman S)
    (hSpec : R.action.orbit.Spectrum R.momentum)
    (g : Mink.Lorentz) (v : R.operators.H) :
    R.momentum.diagonal (R.action.V (Mink.Poincare.motion g) v) =
      (R.momentum.diagonal v).map (Mink.Lorentz.act (Mink.Lorentz.dual g)) := by
  calc
    _ = R.action.μ (R.action.V (Mink.Poincare.motion g) v) :=
      diagonal_eq_action_measure R hSpec _
    _ = (R.action.μ v).map (Mink.Lorentz.act (Mink.Lorentz.dual g)) :=
      R.action.placed g v
    _ = _ := by rw [diagonal_eq_action_measure R hSpec v]

/-- If a Borel region has zero projection, its dual-Lorentz preimage
    also has zero projection. Derived at the PVM level via null_pair.
    This is a candidate theorem awaiting its first Lean compilation. -/
theorem lorentz_null_preimage (R : Wightman S)
    (hSpec : R.action.orbit.Spectrum R.momentum)
    (g : Mink.Lorentz) (B : Set E4) (hB : MeasurableSet B)
    (hzero : R.momentum.region B = 0) :
    R.momentum.region
      ((Mink.Lorentz.act (Mink.Lorentz.dual g)) ⁻¹' B) = 0 := by
  have hf : Measurable (Mink.Lorentz.act (Mink.Lorentz.dual g)) :=
    (Mink.Lorentz.act (Mink.Lorentz.dual g)).continuous.measurable
  have hpre : MeasurableSet
      ((Mink.Lorentz.act (Mink.Lorentz.dual g)) ⁻¹' B) := hf hB
  ext1 v
  apply (R.momentum.null_pair hpre v).mp
  have hv : R.momentum.diagonal
      (R.action.V (Mink.Poincare.motion g) v) B = 0 := by
    apply (R.momentum.null_pair hB _).mpr
    simp [hzero]
  rw [lorentz_diagonal_covariance R hSpec g v,
      Measure.map_apply hf hB] at hv
  exact hv

end YM.Boundary

#check @YM.Boundary.lorentz_diagonal_covariance
#check @YM.Boundary.lorentz_null_preimage
#print axioms YM.Boundary.lorentz_diagonal_covariance
#print axioms YM.Boundary.lorentz_null_preimage
