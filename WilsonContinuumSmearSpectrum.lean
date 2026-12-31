import WilsonContinuumDyadicConstruction
import WilsonContinuumSmearDiagonal
import YM.EveryPhase.Extension

/-!
# Stage 9S — Native phase-resolved spectral identification

Source baseline: b5d588f3f80a5761a450b381c746269a462845b0.
Fix 1 for CI commit 02a5281dbbe01985ec639876b8649b9d6be0323e:
explicitly bind the existing Completed witness, commute complex scalars,
and prove the zero-function continuity base cases.
Fix 2 for CI commit 0d316beb8d5ebccd6047502d8a969034a6951d96:
use the RCLike real-part projection explicitly in the integral proof.
The public Wilson limits use the *unselected* Euclidean table; the
public Wightman theory is the selected actor. Rather than identify
these two distinct quantities, establish the barycenter identity for
one common finite OS polynomial in the actual all-character almanac.

This gives the ordinary uncentered spectral Laplace readouts at all
nonnegative times, not only at 1, 1+t, 1+t+u. It uses no spectral gap,
no weak-coupling estimate, and no additional localization hypothesis.
It does NOT prove that point-word readouts are exact fixed public
smears, their finite-lattice block realization, the passage of a
mixed decay estimate to the selected phase, or the seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace YangMills
namespace WilsonSmearSpectrum

open YM YM.Spec YM.OS YM.Word YM.Analysis YM.Boundary YM.Next.BOUNDARY YM.Nonperturbative
open Function Set MeasureTheory
open scoped Topology NNReal InnerProductSpace BigOperators

section Word
variable {G : YM.Gauge} {L : YM.Register G} {T : YM.Table L}

/-- Native OS heat pairing on two strictly future words. -/
def wordHeat (V : Chamber T YM.timeAxis) (s : ℝ≥0)
    (a b : Future L YM.timeAxis) : ℂ :=
  inner ℂ (V.GNS.plant a) (V.flow.E s (V.GNS.plant b))

/-- Reflection and a genuine time translation give precisely the
OS Gram pairing, without identifying it with a selected phase. -/
theorem wordHeat_eq_expect (V : Chamber T YM.timeAxis) (s : ℝ≥0)
    (a b : Future L YM.timeAxis) :
    wordHeat V s a b = T.expect (reflect a.val YM.timeAxis ++ (travel b s).val) := by
  unfold wordHeat
  rw [← V.atBirth, V.GNS.measure] <;> rfl

/-- The same finite word polynomial can be realized in every chamber. -/
def voiceHeat (V : Chamber T YM.timeAxis) (s : ℝ≥0)
    (a b : Voice L YM.timeAxis) : ℂ :=
  inner ℂ (V.GNS.stems a) (V.flow.E s (V.GNS.stems b))

theorem voiceHeat_add_left (V : Chamber T YM.timeAxis) (s : ℝ≥0)
    (a b c : Voice L YM.timeAxis) :
    voiceHeat V s (a+b) c = voiceHeat V s a c + voiceHeat V s b c := by
  simp only [voiceHeat, map_add, inner_add_left]

theorem voiceHeat_add_right (V : Chamber T YM.timeAxis) (s : ℝ≥0)
    (a b c : Voice L YM.timeAxis) :
    voiceHeat V s a (b+c) = voiceHeat V s a b + voiceHeat V s a c := by
  simp only [voiceHeat, map_add, inner_add_right]

theorem voiceHeat_single_single (V : Chamber T YM.timeAxis) (s : ℝ≥0)
    (a b : Future L YM.timeAxis) (c d : ℂ) :
    voiceHeat V s (Finsupp.single a c) (Finsupp.single b d) =
      starRingEnd ℂ c * (d * wordHeat V s a b) := by
  simp only [voiceHeat, wordHeat, Kernel.Gram.stems,
    Finsupp.linearCombination_single, map_smul, inner_smul_left, inner_smul_right]
  ring

end Word

section Phases
variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}
    {f : Extraction.Order} {F : Final C f S}
    (A : EveryPhase.Almanac F)

/-- The phase mixture gives the actual unselected word heat pairing.
Continuity is on the whole character space, not just almost everywhere. -/
theorem wordHeat_barycenter (H : EveryPhase.Completed F A) (s : ℝ≥0) (a b : Future C.book YM.timeAxis) :
    Continuous (fun i => wordHeat (A.chambers i) s a b) ∧
    (∫ i, wordHeat (A.chambers i) s a b ∂F.α.space.μ) =
      wordHeat F.α.room s a b := by
  let w := reflect a.val YM.timeAxis ++ (travel b s).val
  have hw : distinct w := twoSides a.property (travel b s).property
  obtain ⟨z,d,hz⟩ := OS.Spread.Resolution.place_exists hw
  have hphase (i : F.α.space.X) :
      wordHeat (A.chambers i) s a b = (F.α.ensemble i).expect w :=
    wordHeat_eq_expect (A.chambers i) s a b
  have hbase : wordHeat F.α.room s a b = S.expect w :=
    wordHeat_eq_expect F.α.room s a b
  refine ⟨?_, ?_⟩
  · simp_rw [hphase, fun i => F.phase.phase.chosen i w hw z d hz]
    exact F.phase.phase.decomposition.weak _
  · simp_rw [hphase, hbase]
    exact H.at_words w hw

/-- Extend the same barycenter identity to all finite complex OS
polynomials. No choices of polynomial depend on the character. -/
theorem voiceHeat_barycenter (H : EveryPhase.Completed F A) (s : ℝ≥0) (a b : Voice C.book YM.timeAxis) :
    Continuous (fun i => voiceHeat (A.chambers i) s a b) ∧
    (∫ i, voiceHeat (A.chambers i) s a b ∂F.α.space.μ) =
      voiceHeat F.α.room s a b := by
  haveI := F.phase.phase.decomposition.normalized
  induction a using Finsupp.induction_linear with
  | zero => simp [voiceHeat, continuous_const]
  | add a c ha hc =>
    simp only [voiceHeat_add_left]
    refine ⟨ha.1.add hc.1, ?_⟩
    rw [integral_add
      (ha.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
        (HasCompactSupport.of_compactSpace _))
      (hc.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
        (HasCompactSupport.of_compactSpace _)), ha.2, hc.2]
  | single a c =>
    induction b using Finsupp.induction_linear with
    | zero => simp [voiceHeat, continuous_const]
    | add b d hb hd =>
      simp only [voiceHeat_add_right]
      refine ⟨hb.1.add hd.1, ?_⟩
      rw [integral_add
        (hb.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
          (HasCompactSupport.of_compactSpace _))
        (hd.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
          (HasCompactSupport.of_compactSpace _)), hb.2, hd.2]
    | single b d =>
      simp only [voiceHeat_single_single]
      have h := wordHeat_barycenter A H s a b
      refine ⟨continuous_const.mul (continuous_const.mul h.1), ?_⟩
      rw [integral_const_mul, integral_const_mul, h.2]

/-- The native Minkowski state associated to a common OS polynomial.
The inverse attachment is the actual adjoint of the almanac's J. -/
def voiceState (i : F.α.space.X) (a : Voice C.book YM.timeAxis) :
    (A.actors i).operators.H :=
  (A.J i).adjoint ((A.chambers i).GNS.stems a)

/-- Isometry of the native attachment. -/
theorem attachment_left_inverse (i : F.α.space.X) (x : (A.actors i).operators.H) :
    (A.J i).adjoint (A.J i x) = x :=
  DFunLike.congr_fun ((A.J i).norm_map_iff_adjoint_comp_self.mp (A.links i).acts.scale) x

/-- Surjectivity identifies the inverse on the entire OS chamber. -/
theorem voiceState_attached (H : EveryPhase.Completed F A) (i : F.α.space.X) (a : Voice C.book YM.timeAxis) :
    A.J i (voiceState A i a) = (A.chambers i).GNS.stems a := by
  obtain ⟨x,hx⟩ := H.into_onto i ((A.chambers i).GNS.stems a)
  unfold voiceState
  rw [← hx, attachment_left_inverse A]

/-- These actual common-word states form a dense range in EVERY native
actor, including the one that equals F.action by A.baseR. -/
theorem voiceState_dense (i : F.α.space.X) :
    DenseRange (voiceState A i) := by
  have hs : Surjective (A.J i).adjoint := fun x =>
    ⟨A.J i x, attachment_left_inverse A i x⟩
  exact hs.denseRange.comp (A.chambers i).GNS.whole (A.J i).adjoint.continuous

/-- The actual native PVM diagonal, via the all-character attachment. -/
theorem voiceHeat_eq_nativeSpectrum (H : EveryPhase.Completed F A) (i : F.α.space.X) (s : ℝ≥0)
    (a : Voice C.book YM.timeAxis) :
    voiceHeat (A.chambers i) s a a =
      (↑(∫ p, EveryPhase.boltz s p ∂(A.actors i).momentum.diagonal (voiceState A i a)) : ℂ) := by
  have he := EveryPhase.bHeat_pair (A.links i) (A.cores i) s (voiceState A i a)
  simp only [EveryPhase.bHeat, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, voiceState_attached A H] at he
  exact he

end Phases

/-- Stage 9D's existing public Laplace transform is the native heat
integral because the actual spectral measure has nonnegative energy. -/
theorem publicLaplace_eq_nativeIntegral {G : YM.Gauge} {L : YM.Register G}
    {S : YM.Table L} (B : YM.Boundary.Wightman S) (hB : (view B).W0)
    (x : (stateSpace B).carrier) (s : ℝ≥0) :
    continuumUncenteredLaplace ((view B).energyMomentum.diagonal x) YangMills.time (s : ℝ) =
      ∫ p, EveryPhase.boltz s p ∂B.momentum.diagonal x := by
  let P := (view B).energyMomentum
  let μ := P.diagonal x
  haveI := P.finite x
  have hF : MeasurableSet YangMills.forwardCone :=
    (isClosed_le continuumSpatial_continuous.norm continuumTime_continuous).measurableSet
  have hOff : μ YangMills.forwardConeᶜ = 0 :=
    continuumDiagonal_zero_of_projection_zero P _ hF.compl hB.positiveEnergy x
  have hae : ∀ᵐ p ∂μ, 0 ≤ YangMills.time p := by
    rw [ae_iff]
    apply measure_mono_null _ hOff
    intro p hp hf
    exact hp ((norm_nonneg (YangMills.spatial p)).trans hf)
  change continuumUncenteredLaplace μ YangMills.time (s : ℝ) = ∫ p, EveryPhase.boltz s p ∂μ
  rw [continuumUncenteredLaplace_eq_integral μ YangMills.time
    continuumTime_continuous.measurable (s : ℝ) s.property]
  apply integral_congr_ae
  filter_upwards [hae] with p hp
  rw [Set.indicator_of_mem (show p ∈ {p | 0 ≤ YangMills.time p} from hp)] <;> rfl

section Public
variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}
    {f : Extraction.Order} {F : Final C f S}
    (A : EveryPhase.Almanac F)

/-- Exact public Laplace functional of the phase actor, on the associated
native dense state. This is the existing Stage 9D functional. -/
def phaseLaplace (i : F.α.space.X) (s : ℝ≥0) (a : Voice C.book YM.timeAxis) : ℝ :=
  continuumUncenteredLaplace ((view (A.actors i)).energyMomentum.diagonal (voiceState A i a))
    YangMills.time (s : ℝ)

theorem voiceHeat_eq_phaseLaplace (H : EveryPhase.Completed F A) (i : F.α.space.X) (s : ℝ≥0)
    (a : Voice C.book YM.timeAxis) :
    voiceHeat (A.chambers i) s a a = (phaseLaplace A i s a : ℂ) := by
  unfold phaseLaplace
  rw [publicLaplace_eq_nativeIntegral _ (view_axioms _ (H.isTheory i)).w0]
  exact voiceHeat_eq_nativeSpectrum A H i s a

/-- Central Stage 9S result: actual unselected OS polynomial diagonal
equals the average of the actual PUBLIC spectral diagonals.

The same polynomial a determines the same phase state at every time.
No claim is made that the average equals its value at the selected
character. -/
theorem phaseLaplace_barycenter (H : EveryPhase.Completed F A) (s : ℝ≥0) (a : Voice C.book YM.timeAxis) :
    Continuous (fun i => phaseLaplace A i s a) ∧
    (∫ i, phaseLaplace A i s a ∂F.α.space.μ) =
      (voiceHeat F.α.room s a a).re := by
  haveI := F.phase.phase.decomposition.normalized
  have h := voiceHeat_barycenter A H s a a
  have he (i : F.α.space.X) :
      (voiceHeat (A.chambers i) s a a).re = phaseLaplace A i s a := by
    rw [voiceHeat_eq_phaseLaplace A H i s a, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [← show (fun i => (voiceHeat (A.chambers i) s a a).re) =
          (fun i => phaseLaplace A i s a) from funext he]
    exact Complex.continuous_re.comp h.1
  · simp_rw [← he]
    change (∫ i, RCLike.re (voiceHeat (A.chambers i) s a a) ∂F.α.space.μ) =
      RCLike.re (voiceHeat F.α.room s a a)
    calc
      _ = RCLike.re (∫ i, voiceHeat (A.chambers i) s a a ∂F.α.space.μ) :=
        integral_re (h.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
          (HasCompactSupport.of_compactSpace _))
      _ = _ := congrArg (fun z : ℂ => RCLike.re z) h.2

/-- The exact average relation for the difference of two times, the
quantity whose finite-volume bound cancels the vacuum atom. -/
theorem phaseLaplace_difference_barycenter (H : EveryPhase.Completed F A) (s t : ℝ≥0) (a : Voice C.book YM.timeAxis) :
    Continuous (fun i => phaseLaplace A i s a - phaseLaplace A i t a) ∧
    (∫ i, (phaseLaplace A i s a - phaseLaplace A i t a) ∂F.α.space.μ) =
      (voiceHeat F.α.room s a a).re - (voiceHeat F.α.room t a a).re := by
  haveI := F.phase.phase.decomposition.normalized
  have hs := phaseLaplace_barycenter A H s a
  have ht := phaseLaplace_barycenter A H t a
  refine ⟨hs.1.sub ht.1, ?_⟩
  rw [integral_sub
    (hs.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
      (HasCompactSupport.of_compactSpace _))
    (ht.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
      (HasCompactSupport.of_compactSpace _)), hs.2, ht.2]

end Public
end WilsonSmearSpectrum
end YangMills

#print axioms YangMills.WilsonSmearSpectrum.wordHeat_eq_expect
#print axioms YangMills.WilsonSmearSpectrum.voiceHeat_add_left
#print axioms YangMills.WilsonSmearSpectrum.voiceHeat_add_right
#print axioms YangMills.WilsonSmearSpectrum.voiceHeat_single_single
#print axioms YangMills.WilsonSmearSpectrum.wordHeat_barycenter
#print axioms YangMills.WilsonSmearSpectrum.voiceHeat_barycenter
#print axioms YangMills.WilsonSmearSpectrum.attachment_left_inverse
#print axioms YangMills.WilsonSmearSpectrum.voiceState_attached
#print axioms YangMills.WilsonSmearSpectrum.voiceState_dense
#print axioms YangMills.WilsonSmearSpectrum.voiceHeat_eq_nativeSpectrum
#print axioms YangMills.WilsonSmearSpectrum.publicLaplace_eq_nativeIntegral
#print axioms YangMills.WilsonSmearSpectrum.voiceHeat_eq_phaseLaplace
#print axioms YangMills.WilsonSmearSpectrum.phaseLaplace_barycenter
#print axioms YangMills.WilsonSmearSpectrum.phaseLaplace_difference_barycenter
