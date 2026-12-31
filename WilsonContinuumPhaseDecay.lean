import WilsonContinuumSmearSpectrum

/-!
# Stage 9T — Positive spectral decay transfer across all actual phases

Verified baseline: ae73d12480f6a033b3ae2c4e1972f07f85cee26f
(711 standard-only axiom reports, including Stage 9S).

A mixed exponential estimate on ordinary uncentered heat differences
implies an exponential estimate on EVERY phase's corresponding
differences. No equality of the individual phase spectra is assumed.
The proof uses the explicit positive spectral kernels, the already
verified continuous barycenter, and full support of the ORIGINAL
character measure.

This is a conditional transfer result. The mixed decay premise itself
still needs to be obtained from the actual lattice localization and
uniform weak-coupling seed. No unconditional mass gap is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace YangMills
namespace WilsonSmearSpectrum

open YM YM.Spec YM.OS YM.Word YM.Analysis YM.Boundary YM.Next.BOUNDARY YM.Nonperturbative
open Function Set MeasureTheory
open scoped Topology NNReal InnerProductSpace BigOperators

section Spectral
variable {X : Type*} [MeasurableSpace X]

/-- Ordinary uncentered difference with physical anchor 1. -/
def anchoredDifference (μ : Measure X) (E : X → ℝ) (t u : ℝ) : ℝ :=
  continuumUncenteredLaplace μ E (1+t) -
    continuumUncenteredLaplace μ E (1+t+u)

/-- The ground atom cancels: the positive-energy weight is explicit. -/
def anchoredKernel (E : X → ℝ) (t u : ℝ) : X → ℝ :=
  {x | 0 < E x}.indicator (fun x =>
    Real.exp (-t * E x) * (Real.exp (-E x) * (1 - Real.exp (-u * E x))))

theorem anchoredKernel_eq_sub (E : X → ℝ) (t u : ℝ) :
    anchoredKernel E t u =
      fun x => {x | 0 < E x}.indicator (fun x => Real.exp (-(1+t)*E x)) x -
        {x | 0 < E x}.indicator (fun x => Real.exp (-(1+t+u)*E x)) x := by
  funext x
  by_cases hx : x ∈ {x | 0 < E x}
  · simp only [anchoredKernel, Set.indicator_of_mem hx]
    simp only [show -(1+t)*E x = -t*E x + -E x by ring,
      show -(1+t+u)*E x = (-t*E x + -E x) + -u*E x by ring, Real.exp_add]
    ring
  · simp only [anchoredKernel, Set.indicator_of_notMem hx, sub_self]

theorem anchoredKernel_integrable (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → ℝ) (hE : Measurable E) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Integrable (anchoredKernel E t u) μ := by
  rw [anchoredKernel_eq_sub]
  exact (continuumPositiveLaplace_integrable μ E hE (1+t) (by positivity)).sub
    (continuumPositiveLaplace_integrable μ E hE (1+t+u) (by positivity))

theorem anchoredDifference_eq_integral (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → ℝ) (hE : Measurable E) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    anchoredDifference μ E t u = ∫ x, anchoredKernel E t u x ∂μ := by
  rw [anchoredKernel_eq_sub, integral_sub
    (continuumPositiveLaplace_integrable μ E hE (1+t) (by positivity))
    (continuumPositiveLaplace_integrable μ E hE (1+t+u) (by positivity))]
  unfold anchoredDifference continuumUncenteredLaplace continuumPositiveLaplace
  ring

theorem anchoredKernel_nonneg (E : X → ℝ) (t u : ℝ) (hu : 0 ≤ u) (x : X) :
    0 ≤ anchoredKernel E t u x := by
  by_cases hx : x ∈ {x | 0 < E x}
  · have hpos : 0 < E x := hx
    rw [anchoredKernel, Set.indicator_of_mem hx]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hpos.le))))
  · simp [anchoredKernel, Set.indicator_of_notMem hx]

theorem anchoredDifference_nonneg (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → ℝ) (hE : Measurable E) (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 ≤ anchoredDifference μ E t u := by
  rw [anchoredDifference_eq_integral μ E hE t u ht hu]
  exact integral_nonneg (anchoredKernel_nonneg E t u hu)

/-- A slow spectral component, if detected by a positive violation at
time t, persists with the slower exponential rate at all later search
times s. This inequality holds pointwise before either integration. -/
theorem anchoredKernel_slow_lower (E : X → ℝ) (δ t s u : ℝ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) (x : X) :
    Real.exp (-δ*s) *
      (anchoredKernel E t u x - Real.exp (-δ*t) * anchoredKernel E 0 u x) ≤
      anchoredKernel E s u x := by
  by_cases hx : x ∈ {x | 0 < E x}
  · have hp : 0 < E x := hx
    let w := Real.exp (-E x) * (1 - Real.exp (-u * E x))
    have hw : 0 ≤ w := mul_nonneg (Real.exp_pos _).le
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hp.le)))
    have hscalar : Real.exp (-δ*s) *
        (Real.exp (-t*E x) - Real.exp (-δ*t)) ≤ Real.exp (-s*E x) := by
      by_cases hlow : E x ≤ δ
      · have ht1 : Real.exp (-t*E x) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hp.le)
        have hd : Real.exp (-t*E x) - Real.exp (-δ*t) ≤ 1 := by
          linarith only [ht1, (Real.exp_pos (-δ*t)).le]
        calc
          _ ≤ Real.exp (-δ*s)*1 := mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
          _ = Real.exp (-δ*s) := mul_one _
          _ ≤ Real.exp (-s*E x) := Real.exp_le_exp.mpr (by
            have he := mul_le_mul_of_nonneg_right hlow hs
            nlinarith only [he])
      · have hd : Real.exp (-t*E x) ≤ Real.exp (-δ*t) :=
          Real.exp_le_exp.mpr (by
            have he := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hlow)) ht
            nlinarith only [he])
        exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr hd)).trans (Real.exp_pos _).le
    simp only [anchoredKernel, Set.indicator_of_mem hx, neg_zero, zero_mul,
      Real.exp_zero, one_mul]
    change Real.exp (-δ*s) *
      (Real.exp (-t*E x)*w - Real.exp (-δ*t)*w) ≤ Real.exp (-s*E x)*w
    calc
      _ = (Real.exp (-δ*s)*(Real.exp (-t*E x)-Real.exp (-δ*t)))*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hscalar hw
  · simp [anchoredKernel, Set.indicator_of_notMem hx]

theorem anchoredDifference_slow_lower (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → ℝ) (hE : Measurable E) (δ t s u : ℝ)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    Real.exp (-δ*s) *
      (anchoredDifference μ E t u - Real.exp (-δ*t)*anchoredDifference μ E 0 u) ≤
      anchoredDifference μ E s u := by
  have hit := anchoredKernel_integrable μ E hE t u ht hu
  have hi0 := anchoredKernel_integrable μ E hE 0 u (by norm_num) hu
  have his := anchoredKernel_integrable μ E hE s u hs hu
  have hb := integral_mono ((hit.sub (hi0.const_mul (Real.exp (-δ*t)))).const_mul
      (Real.exp (-δ*s))) his (anchoredKernel_slow_lower E δ t s u ht hs hu)
  rw [integral_const_mul] at hb
  change Real.exp (-δ*s) *
      (∫ x, anchoredKernel E t u x - Real.exp (-δ*t)*anchoredKernel E 0 u x ∂μ) ≤
    ∫ x, anchoredKernel E s u x ∂μ at hb
  rw [integral_sub hit (hi0.const_mul (Real.exp (-δ*t))), integral_const_mul] at hb
  rw [anchoredDifference_eq_integral μ E hE t u ht hu,
    anchoredDifference_eq_integral μ E hE 0 u (by norm_num) hu,
    anchoredDifference_eq_integral μ E hE s u hs hu]
  exact hb

end Spectral

section FullSupport
variable {I : Type*} [MetricSpace I] [CompactSpace I]
    [MeasurableSpace I] [BorelSpace I]

/-- The key positive full-support transfer lemma. Continuity is
essential: it prevents an exceptional phase of measure zero from
escaping the average estimate. The nonnegative part of a putative
slower-decaying difference has zero integral, hence is zero everywhere. -/
theorem decay_of_average (μ : Measure I) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (q : ℝ≥0 → I → ℝ) (K m δ : ℝ) (hK : 0 ≤ K) (hδ : δ < m)
    (hc : ∀ t, Continuous (q t)) (hn : ∀ t i, 0 ≤ q t i)
    (hslow : ∀ (t s : ℝ≥0) (i : I),
      Real.exp (-δ*(s:ℝ)) * (q t i - Real.exp (-δ*(t:ℝ))*q 0 i) ≤ q s i)
    (hdec : ∀ s : ℝ≥0, (∫ i, q s i ∂μ) ≤ K*Real.exp (-m*(s:ℝ)))
    (t : ℝ≥0) (i : I) :
    q t i ≤ Real.exp (-δ*(t:ℝ))*q 0 i := by
  let g : I → ℝ := fun j => max (q t j - Real.exp (-δ*(t:ℝ))*q 0 j) 0
  have hg : Continuous g :=
    ((hc t).sub (continuous_const.mul (hc 0))).max continuous_const
  have hg0 : 0 ≤ g := fun j => le_max_right _ _
  have hgi := hg.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hB (s : ℝ) (_ : 0 ≤ s) (hs : 0 ≤ s) :
      (∫ j, g j ∂μ)*Real.exp (-δ*s) ≤ K*Real.exp (-m*s) := by
    let sn : ℝ≥0 := ⟨s,hs⟩
    have hpoint (j : I) : Real.exp (-δ*s)*g j ≤ q sn j := by
      dsimp only [g]
      by_cases hd : 0 ≤ q t j - Real.exp (-δ*(t:ℝ))*q 0 j
      · rw [max_eq_left hd]
        exact hslow t sn j
      · rw [max_eq_right (le_of_not_ge hd), mul_zero]
        exact hn sn j
    have hint := (hc sn).integrable_of_hasCompactSupport (μ := μ)
      (HasCompactSupport.of_compactSpace _)
    have hb := integral_mono (hgi.const_mul (Real.exp (-δ*s))) hint hpoint
    rw [integral_const_mul] at hb
    have hz := hb.trans (hdec sn)
    change Real.exp (-δ*s)*(∫ j, g j ∂μ) ≤ K*Real.exp (-m*s) at hz
    calc
      _ = Real.exp (-δ*s)*(∫ j, g j ∂μ) := mul_comm _ _
      _ ≤ _ := hz
  have hz := continuumExpDominance_zero (∫ j, g j ∂μ) K m δ 0
    (integral_nonneg hg0) hK hδ hB
  have hae := (integral_eq_zero_iff_of_nonneg hg0 hgi).mp hz
  have hall : g = 0 := μ.eq_of_ae_eq hae hg continuous_const
  have hi := congrArg (fun f : I → ℝ => f i) hall
  change max (q t i - Real.exp (-δ*(t:ℝ))*q 0 i) 0 = 0 at hi
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hi)

end FullSupport

section Actual
variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}
    {f : Extraction.Order} {F : Final C f S}
    (A : EveryPhase.Almanac F)

/-- The actual unselected continuum OS difference at anchor 1. -/
def mixedDifference (a : Voice C.book YM.timeAxis) (t u : ℝ≥0) : ℝ :=
  (voiceHeat F.α.room (1+t) a a).re -
    (voiceHeat F.α.room (1+t+u) a a).re

/-- The same polynomial and times inside one of the actual native actors. -/
def phaseDifference (a : Voice C.book YM.timeAxis) (t u : ℝ≥0)
    (i : F.α.space.X) : ℝ :=
  phaseLaplace A i (1+t) a - phaseLaplace A i (1+t+u) a

/-- Quantitative premise still to be supplied by Wilson lattice estimates.
The exponent is uniform over words and extra time u; the prefactor can
depend on a and u. This only concerns the mixed OS limit, NOT a selected
spectral realization or an assumed phase mass gap. -/
def MixedVoiceDecay (m : ℝ) : Prop :=
  ∀ (a : Voice C.book YM.timeAxis) (u : ℝ≥0),
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ≥0,
      mixedDifference (F := F) a t u ≤ K*Real.exp (-m*(t:ℝ))

theorem phaseDifference_eq_anchored (a : Voice C.book YM.timeAxis)
    (t u : ℝ≥0) (i : F.α.space.X) :
    phaseDifference A a t u i =
      anchoredDifference ((view (A.actors i)).energyMomentum.diagonal (voiceState A i a))
        YangMills.time (t:ℝ) (u:ℝ) := by
  simp [phaseDifference, phaseLaplace, anchoredDifference]

theorem phaseDifference_barycenter (H : EveryPhase.Completed F A)
    (a : Voice C.book YM.timeAxis) (t u : ℝ≥0) :
    Continuous (phaseDifference A a t u) ∧
    (∫ i, phaseDifference A a t u i ∂F.α.space.μ) = mixedDifference (F := F) a t u :=
  phaseLaplace_difference_barycenter A H (1+t) (1+t+u) a

/-- A mixed exponential rate m transfers to any slower rate δ in EVERY
actor, using the actual full-support character measure. -/
theorem phaseDifference_decay (H : EveryPhase.Completed F A) (m δ : ℝ)
    (hδ : δ < m) (hMix : MixedVoiceDecay (F := F) m)
    (a : Voice C.book YM.timeAxis) (t u : ℝ≥0) (i : F.α.space.X) :
    phaseDifference A a t u i ≤ Real.exp (-δ*(t:ℝ))*phaseDifference A a 0 u i := by
  haveI := F.phase.phase.decomposition.normalized
  haveI := F.phase.phase.decomposition.support
  obtain ⟨K,hK,hKbound⟩ := hMix a u
  have hc (s : ℝ≥0) : Continuous (phaseDifference A a s u) :=
    (phaseDifference_barycenter A H a s u).1
  have hn (s : ℝ≥0) (j : F.α.space.X) : 0 ≤ phaseDifference A a s u j := by
    haveI := (view (A.actors j)).energyMomentum.finite (voiceState A j a)
    rw [phaseDifference_eq_anchored]
    exact anchoredDifference_nonneg _ _ continuumTime_continuous.measurable _ _
      s.property u.property
  have hslow (r s : ℝ≥0) (j : F.α.space.X) :
      Real.exp (-δ*(s:ℝ)) *
        (phaseDifference A a r u j - Real.exp (-δ*(r:ℝ))*phaseDifference A a 0 u j) ≤
        phaseDifference A a s u j := by
    haveI := (view (A.actors j)).energyMomentum.finite (voiceState A j a)
    simp only [phaseDifference_eq_anchored, NNReal.coe_zero]
    exact anchoredDifference_slow_lower _ _ continuumTime_continuous.measurable δ _ _ _
      r.property s.property u.property
  have hdec (s : ℝ≥0) :
      (∫ j, phaseDifference A a s u j ∂F.α.space.μ) ≤ K*Real.exp (-m*(s:ℝ)) := by
    rw [(phaseDifference_barycenter A H a s u).2]
    exact hKbound s
  exact decay_of_average F.α.space.μ (fun s => phaseDifference A a s u)
    K m δ hK hδ hc hn hslow hdec t i

/-- Positive decay on the mixed table implies an energy gap on every
actual phase actor. The original public continuum energy-gap theorem
is reused with its dense domain supplied by Stage 9S. -/
theorem phaseEnergyGap_of_mixedDecay (H : EveryPhase.Completed F A)
    (m : ℝ) (hm : 0 < m) (hMix : MixedVoiceDecay (F := F) m)
    (i : F.α.space.X) : (view (A.actors i)).HasEnergyGap := by
  apply continuumEnergyGap_of_dense_uncentered (view (A.actors i)) (m/2)
    (by linarith) (Set.range (voiceState A i)) (voiceState_dense A i)
  intro v hv t u ht hu
  obtain ⟨a,rfl⟩ := hv
  let tt : ℝ≥0 := ⟨t,ht⟩
  let uu : ℝ≥0 := ⟨u,hu⟩
  haveI := (view (A.actors i)).energyMomentum.finite (voiceState A i a)
  have hb := phaseDifference_decay A H m (m/2) (by linarith) hMix a tt uu i
  have hanchor : phaseDifference A a 0 uu i ≤ phaseLaplace A i 1 a := by
    unfold phaseDifference
    simp only [add_zero]
    apply sub_le_self
    unfold phaseLaplace
    exact continuumUncenteredLaplace_nonneg _ _ _
  have hbound := hb.trans (mul_le_mul_of_nonneg_left hanchor (Real.exp_pos _).le)
  have hbound' : phaseDifference A a tt uu i ≤
      phaseLaplace A i 1 a * Real.exp (-(m/2)*(tt:ℝ)) :=
    hbound.trans_eq (mul_comm _ _)
  have htcast : (tt : ℝ) = t := rfl
  have hucast : (uu : ℝ) = u := rfl
  simpa only [phaseDifference_eq_anchored, anchoredDifference, phaseLaplace,
    NNReal.coe_one, htcast, hucast] using hbound'

/-- The original Lorentz bridge now gives the invariant mass gap of
every actual phase actor, conditional ONLY on mixed exponential decay
at uniformly positive rate. -/
theorem phaseMassGap_of_mixedDecay (H : EveryPhase.Completed F A)
    (m : ℝ) (hm : 0 < m) (hMix : MixedVoiceDecay (F := F) m)
    (i : F.α.space.X) : (view (A.actors i)).HasMassGap := by
  have hW := (view_axioms _ (H.isTheory i)).w0
  exact continuumMassGap_of_energyGap _ hW
    (phaseEnergyGap_of_mixedDecay A H m hm hMix i)
    (continuumJointNullCovariance_of_W0 _ hW) continuumLowMassBoostCover_holds

/-- In particular, the selected actor of the actual Final is exactly
F.action. No substitution of another reconstructed theory. -/
theorem selectedMassGap_of_mixedDecay (H : EveryPhase.Completed F A)
    (m : ℝ) (hm : 0 < m) (hMix : MixedVoiceDecay (F := F) m) :
    (view F.action).HasMassGap := by
  have h := phaseMassGap_of_mixedDecay A H m hm hMix F.α.atPoint
  have he : (view (A.actors F.α.atPoint)).HasMassGap = (view F.action).HasMassGap :=
    congrArg (fun W : YM.Boundary.Wightman S => (view W).HasMassGap) A.baseR
  exact Eq.mp he h

/-- Discharge the all-character reconstruction certificate using the
original construction theorem. This endpoint concerns the actual
Final and needs only its positive uniform mixed decay estimate. -/
theorem finalMassGap_of_mixedDecay (m : ℝ) (hm : 0 < m)
    (hMix : MixedVoiceDecay (F := F) m) : (view F.action).HasMassGap := by
  obtain ⟨B,hB⟩ := EveryPhase.all_characters F
  exact selectedMassGap_of_mixedDecay B hB m hm hMix

end Actual
end WilsonSmearSpectrum
end YangMills

#print axioms YangMills.WilsonSmearSpectrum.anchoredKernel_eq_sub
#print axioms YangMills.WilsonSmearSpectrum.anchoredKernel_integrable
#print axioms YangMills.WilsonSmearSpectrum.anchoredDifference_eq_integral
#print axioms YangMills.WilsonSmearSpectrum.anchoredKernel_nonneg
#print axioms YangMills.WilsonSmearSpectrum.anchoredDifference_nonneg
#print axioms YangMills.WilsonSmearSpectrum.anchoredKernel_slow_lower
#print axioms YangMills.WilsonSmearSpectrum.anchoredDifference_slow_lower
#print axioms YangMills.WilsonSmearSpectrum.decay_of_average
#print axioms YangMills.WilsonSmearSpectrum.phaseDifference_eq_anchored
#print axioms YangMills.WilsonSmearSpectrum.phaseDifference_barycenter
#print axioms YangMills.WilsonSmearSpectrum.phaseDifference_decay
#print axioms YangMills.WilsonSmearSpectrum.phaseEnergyGap_of_mixedDecay
#print axioms YangMills.WilsonSmearSpectrum.phaseMassGap_of_mixedDecay
#print axioms YangMills.WilsonSmearSpectrum.selectedMassGap_of_mixedDecay

#print axioms YangMills.WilsonSmearSpectrum.finalMassGap_of_mixedDecay
