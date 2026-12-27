import WilsonContinuumFourMarkMoment

/-!
# Stage 9P — Public anchored moment limit and conditional mass gap

Verified baseline: 9df3ae61ce1a5540cde129a339da41f230ff914e (660 reports).

Package the actual Stage 9O two- and four-mark Wilson expectations at
one common cutoff, coupling and period. Uniform control of the THREE
public four-mark expectations suffices to remove the thermal errors
as the physical period tends to infinity. The cutoff-dependent
supremum norm of the block mark need NOT be uniformly bounded.

Combine this with the already verified anchored continuum spectral
and Lorentz-boost bridge. The dense public realization (including
localization, moment control and convergence) and the uniform seed
are explicit unproved analytic premises of the final theorem.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 12000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace ComplexConjugate

/-- All six public expectations use the original Wilson measure at
exactly the same cutoff and target volume. The three two-mark
correlations share the same bounded measurable open-block mark. -/
structure WilsonPublicAnchoredSample {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) where
  k : ℕ
  n0 : ℕ
  n : ℕ
  extra : ℕ
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  c : ℕ
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ
  hF : Measurable F
  M : ℝ
  hM0 : 0 ≤ M
  hM : ∀ q, ‖F q‖ ≤ M
  hL0 : (k+1)+(n0+1)+(k+1)+(a0+1) =
    ((cubeSides (C.period p*C.denominator N)) timeAxis).val
  hL1 : (k+1)+(n0+n+1)+(k+1)+(a1+1) =
    ((cubeSides (C.period p*C.denominator N)) timeAxis).val
  hL2 : (k+1)+(n0+n+extra+1)+(k+1)+(a2+1) =
    ((cubeSides (C.period p*C.denominator N)) timeAxis).val
  hfour0 : 2*((k+1)+(n0+1)+(k+1))+(c+1)+(d0+1) =
    ((cubeSides (C.period p*C.denominator N)) timeAxis).val
  hfour1 : 2*((k+1)+(n0+n+1)+(k+1))+(c+1)+(d1+1) =
    ((cubeSides (C.period p*C.denominator N)) timeAxis).val
  hfour2 : 2*((k+1)+(n0+n+extra+1)+(k+1))+(c+1)+(d2+1) =
    ((cubeSides (C.period p*C.denominator N)) timeAxis).val

namespace WilsonPublicAnchoredSample

variable {g : GaugeGroup} {C : WilsonFamily g} {N p : ℕ}

def E0 (S : WilsonPublicAnchoredSample C N p) : ℝ :=
  wilsonPublicReflectedPairReal C N p S.k S.a0 S.n0 S.F S.hL0

def E1 (S : WilsonPublicAnchoredSample C N p) : ℝ :=
  wilsonPublicReflectedPairReal C N p S.k S.a1 (S.n0+S.n) S.F S.hL1

def E2 (S : WilsonPublicAnchoredSample C N p) : ℝ :=
  wilsonPublicReflectedPairReal C N p S.k S.a2 (S.n0+S.n+S.extra) S.F S.hL2

def Q0 (S : WilsonPublicAnchoredSample C N p) : ℝ :=
  wilsonPublicFourthMomentReal C N p S.k S.n0 S.c S.d0 S.F S.hfour0

def Q1 (S : WilsonPublicAnchoredSample C N p) : ℝ :=
  wilsonPublicFourthMomentReal C N p S.k (S.n0+S.n) S.c S.d1 S.F S.hfour1

def Q2 (S : WilsonPublicAnchoredSample C N p) : ℝ :=
  wilsonPublicFourthMomentReal C N p S.k (S.n0+S.n+S.extra) S.c S.d2 S.F S.hfour2

/-- Stage 9O applied to a common-cutoff sample. A single upper bound K
on the three public four-mark moments gives a common thermal envelope.
K need not bound the cutoff-dependent supremum norm of the mark. -/
theorem anchored_le_of_seed (S : WilsonPublicAnchoredSample C N p)
    (base : ℕ+) (j : ℕ) (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (K : ℝ) (h0 : S.Q0 ≤ K) (h1 : S.Q1 ≤ K) (h2 : S.Q2 ≤ K) :
    let m := wilsonTransferSeedRate base
    let e := Real.exp (-m * ((C.period p).val : ℝ) / 2) * (1+K)
    S.E1-S.E2 ≤ (S.E0+e)*Real.exp (-m*((S.n : ℝ)*C.mesh N)) + e+e := by
  let m := wilsonTransferSeedRate base
  let eta := Real.exp (-m * ((C.period p).val : ℝ) / 2)
  let e := eta * (1+K)
  let r := Real.exp (-m*((S.n : ℝ)*C.mesh N))
  have h := wilsonPublicReflectedPair_anchoredSub_publicMoment_of_seed
    C N p base j hβ hperiod hseed S.k S.n0 S.n S.extra
    S.a0 S.a1 S.a2 S.c S.d0 S.d1 S.d2 S.F S.hF S.M S.hM0 S.hM
    S.hL0 S.hL1 S.hL2 S.hfour0 S.hfour1 S.hfour2
  change S.E1-S.E2 ≤
    (S.E0+eta*(1+S.Q0))*r + eta*(1+S.Q1)+eta*(1+S.Q2) at h
  have heta : 0 ≤ eta := (Real.exp_pos _).le
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have he0 : eta*(1+S.Q0) ≤ e :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) h0) heta
  have he1 : eta*(1+S.Q1) ≤ e :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) h1) heta
  have he2 : eta*(1+S.Q2) ≤ e :=
    mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) h2) heta
  change S.E1-S.E2 ≤ (S.E0+e)*r+e+e
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (add_le_add (le_refl S.E0) he0) hr) he1) he2)

end WilsonPublicAnchoredSample

/-- The thermal prefactor goes to zero at any fixed positive rate
along physical periods tending to infinity. -/
theorem wilsonPublicThermalPrefactor_tendsto_zero
    (m : ℝ) (hm : 0 < m) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun i => Real.exp (-m * L i / 2)) atTop (𝓝 0) := by
  have hm2 : 0 < m/2 := by positivity
  have hlin : Tendsto (fun i => -m * L i / 2) atTop atBot := by
    apply tendsto_atBot.2
    intro b
    filter_upwards [hL.eventually (eventually_ge_atTop (-b/(m/2)))] with i hi
    have hmul := (div_le_iff₀ hm2).mp hi
    nlinarith only [hmul]
  have he : Tendsto (Real.exp ∘ fun i : ℕ => -m * L i / 2)
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
  simpa only [Function.comp_def] using he

/-- With the uniform moment upper bound K, the common thermal
envelope vanishes. -/
theorem wilsonPublicThermalEnvelope_tendsto_zero
    (m : ℝ) (hm : 0 < m) (L : ℕ → ℝ)
    (hL : Tendsto L atTop atTop) (K : ℝ) :
    Tendsto (fun i => Real.exp (-m * L i / 2) * (1+K)) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => 1+K) atTop (𝓝 (1+K)) :=
    tendsto_const_nhds
  simpa only [zero_mul] using
    (wilsonPublicThermalPrefactor_tendsto_zero m hm L hL).mul hc

/-- Pass a three-time anchored difference inequality to the limit
when its common finite-volume error vanishes. This does not use a
uniform bound on the unpropagated lattice vector or mark. -/
theorem wilsonPublicAnchored_limit
    (m t A X Y : ℝ) (Aseq Xseq Yseq elapsed error : ℕ → ℝ)
    (hA : Tendsto Aseq atTop (𝓝 A))
    (hX : Tendsto Xseq atTop (𝓝 X))
    (hY : Tendsto Yseq atTop (𝓝 Y))
    (ht : Tendsto elapsed atTop (𝓝 t))
    (he : Tendsto error atTop (𝓝 0))
    (hb : ∀ i, Xseq i - Yseq i ≤
      (Aseq i+error i)*Real.exp (-m*elapsed i)+error i+error i) :
    X-Y ≤ A*Real.exp (-m*t) := by
  have hc : Continuous (fun x : ℝ => Real.exp (-m*x)) := by fun_prop
  have hct : Tendsto (fun x : ℝ => Real.exp (-m*x)) (𝓝 t)
      (𝓝 (Real.exp (-m*t))) := hc.continuousAt
  have hExp := hct.comp ht
  have hRight : Tendsto
      (fun i => (Aseq i+error i)*Real.exp (-m*elapsed i)+error i+error i)
      atTop (𝓝 (A*Real.exp (-m*t))) := by
    simpa only [add_zero, Function.comp_def] using (((hA.add he).mul hExp).add he).add he
  exact le_of_tendsto_of_tendsto' (hX.sub hY) hRight hb

/-- Analytic realization target on the SAME selected hierarchy.
For each dense vector and fixed elapsed/extra times, there is one
sequence of actual paired and four-mark Wilson expectations, at
cutoffs and public periods going to infinity. The moment bound
may depend on the vector and times. It must be uniform in the
chosen sequence and covers all three placements. This is a
hypothesis, not a proven localization or convergence theorem. -/
def ContinuumPublicMomentRealization {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) : Prop :=
  ∃ D : Set T.H.carrier, Dense D ∧
    ∀ v ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → ∀ N₀ : ℕ,
      ∃ (cutoff target : ℕ → ℕ)
        (S : (i : ℕ) → WilsonPublicAnchoredSample C (cutoff i) (order (target i)))
        (K : ℝ),
        (∀ i, N₀ ≤ cutoff i) ∧
        Tendsto cutoff atTop atTop ∧ Tendsto target atTop atTop ∧
        Tendsto (fun i => ((C.period (order (target i))).val : ℝ)) atTop atTop ∧
        Tendsto (fun i => (((S i).n0+1 : ℕ) : ℝ) * C.mesh (cutoff i)) atTop (𝓝 1) ∧
        Tendsto (fun i => ((S i).n : ℝ) * C.mesh (cutoff i)) atTop (𝓝 t) ∧
        Tendsto (fun i => ((S i).extra : ℝ) * C.mesh (cutoff i)) atTop (𝓝 u) ∧
        Tendsto (fun i => (S i).E0) atTop (𝓝 (continuumUncenteredLaplace
          (T.theory.energyMomentum.diagonal v) time 1)) ∧
        Tendsto (fun i => (S i).E1) atTop (𝓝 (continuumUncenteredLaplace
          (T.theory.energyMomentum.diagonal v) time (1+t))) ∧
        Tendsto (fun i => (S i).E2) atTop (𝓝 (continuumUncenteredLaplace
          (T.theory.energyMomentum.diagonal v) time (1+t+u))) ∧
        ∀ i, (S i).Q0 ≤ K ∧ (S i).Q1 ≤ K ∧ (S i).Q2 ≤ K

/-- Discharge the vanishing finite-volume error in the anchored
continuum comparison from moment control and the numerical seed.
Coupling positivity follows from the original Wilson regularity. -/
theorem continuumUncentered_sub_decay_of_publicMoments {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (hReg : WilsonRegularity C) (hSeed : WilsonDyadicSmallDefect C order)
    (hR : ContinuumPublicMomentRealization T order) :
    ∃ m : ℝ, 0 < m ∧ ∃ D : Set T.H.carrier, Dense D ∧
      ∀ v ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
        continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time (1+t) -
        continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time (1+t+u) ≤
        continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time 1 *
          Real.exp (-m*t) := by
  obtain ⟨base,hperiod,Ns,hseed⟩ := hSeed
  obtain ⟨Nb,hβ⟩ := wilsonBeta_eventualNonneg_of_regularity C order hReg
  obtain ⟨D,hDense,hR⟩ := hR
  let m := wilsonTransferSeedRate base
  have hm : 0 < m := wilsonTransferSeedRate_pos base
  refine ⟨m,hm,D,hDense,?_⟩
  intro v hv t u ht hu
  obtain ⟨cutoff,target,S,K,hN,_,_,hL,_,htime,_,hA,hX,hY,hQ⟩ :=
    hR v hv t u ht hu (max Ns Nb)
  let L : ℕ → ℝ := fun i => ((C.period (order (target i))).val : ℝ)
  let error : ℕ → ℝ := fun i => Real.exp (-m*L i/2)*(1+K)
  have herror : Tendsto error atTop (𝓝 0) :=
    wilsonPublicThermalEnvelope_tendsto_zero m hm L hL K
  have hb (i : ℕ) : (S i).E1-(S i).E2 ≤
      ((S i).E0+error i)*Real.exp (-m*(((S i).n : ℝ)*C.mesh (cutoff i)))+
        error i+error i := by
    obtain ⟨j,hj⟩ := hperiod (target i)
    obtain ⟨h0,h1,h2⟩ := hQ i
    have hn := hN i
    exact (S i).anchored_le_of_seed base j
      (hβ (cutoff i) ((le_max_right Ns Nb).trans hn) (target i)) hj
      (hseed (cutoff i) ((le_max_left Ns Nb).trans hn) (target i)) K h0 h1 h2
  exact wilsonPublicAnchored_limit m t _ _ _
    (fun i => (S i).E0) (fun i => (S i).E1) (fun i => (S i).E2)
    (fun i => ((S i).n : ℝ)*C.mesh (cutoff i)) error
    hA hX hY htime herror hb

/-- Conditional endpoint for the original invariant mass-gap
predicate. Stage 9P needs NO assumed transfer-diagonal realization
or uniform operator norm in addition to the public moment premise.
The quantitative seed and public moment realization remain open. -/
theorem continuumMassGap_of_regular_seed_publicMoments {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (hReg : WilsonRegularity C) (hP : T.Properties order)
    (hSeed : WilsonDyadicSmallDefect C order)
    (hR : ContinuumPublicMomentRealization T order) : T.HasMassGap := by
  obtain ⟨m,hm,D,hDense,h⟩ :=
    continuumUncentered_sub_decay_of_publicMoments T order hReg hSeed hR
  exact continuumMassGap_of_energyGap T.theory hP.reconstruction.axioms.w0
    (continuumEnergyGap_of_dense_uncentered T.theory m hm D hDense h)
    (continuumJointNullCovariance_of_W0 T.theory hP.reconstruction.axioms.w0)
    continuumLowMassBoostCover_holds

end YangMills

#print axioms YangMills.WilsonPublicAnchoredSample
#print axioms YangMills.WilsonPublicAnchoredSample.E0
#print axioms YangMills.WilsonPublicAnchoredSample.E1
#print axioms YangMills.WilsonPublicAnchoredSample.E2
#print axioms YangMills.WilsonPublicAnchoredSample.Q0
#print axioms YangMills.WilsonPublicAnchoredSample.Q1
#print axioms YangMills.WilsonPublicAnchoredSample.Q2
#print axioms YangMills.WilsonPublicAnchoredSample.anchored_le_of_seed
#print axioms YangMills.wilsonPublicThermalPrefactor_tendsto_zero
#print axioms YangMills.wilsonPublicThermalEnvelope_tendsto_zero
#print axioms YangMills.wilsonPublicAnchored_limit
#print axioms YangMills.ContinuumPublicMomentRealization
#print axioms YangMills.continuumUncentered_sub_decay_of_publicMoments
#print axioms YangMills.continuumMassGap_of_regular_seed_publicMoments
