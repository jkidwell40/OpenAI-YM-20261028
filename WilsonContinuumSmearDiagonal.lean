import WilsonContinuumPublicLimit

/-!
# Stage 9Q — Simultaneous diagonal extraction from actual public smears

Verified baseline: 0c8a49f04b6eca6581a5d7876afb1ba925f22731 (674 reports).

The public WilsonFamily.Converges has the mesh limit first, separately
at every suitable fixed physical volume, then the volume limit.
Construct ONE cutoff sequence for any finite collection of original
separated tests (even of different arities), beyond arbitrary
cutoff/volume thresholds. No interchange of limits is assumed.

If geometrically localized Stage 9P samples admit asymptotic fixed
finite linear combinations of those smears, the existing convergence
provides all six limits and the uniform bound on the three four-mark
expectations. No coincident-point fourth-moment estimate is assumed.

The finite-block realization of separated smears, identification of
the three mixed public limits with the SELECTED theory's Laplace
diagonals, and the uniform weak-coupling seed remain open.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 12000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators

/-- An original public separated test of arbitrary finite arity. -/
structure WilsonFixedPublicSmear {g : GaugeGroup} (C : WilsonFamily g) where
  arity : ℕ
  labels : Fin arity → C.Token
  test : WilsonFamily.SeparatedTest arity

namespace WilsonFixedPublicSmear

variable {g : GaugeGroup} {C : WilsonFamily g}

def eval (S : WilsonFixedPublicSmear C) (N p : ℕ) : ℂ :=
  C.smear N p S.labels S.test

/-- The public unselected (mixed) limit, exactly as in Hierarchy.Properties. -/
def mixedLimit (S : WilsonFixedPublicSmear C) (T : Hierarchy C) : ℂ :=
  ∫ x, S.test x * T.correlation none (T.project ∘ S.labels) x

end WilsonFixedPublicSmear

/-- Explicit shrinking tolerances for diagonal extraction. -/
theorem wilsonReciprocalTolerance_tendsto_zero :
    Tendsto (fun i : ℕ => 1 / ((i : ℝ)+1)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop b] with i hi
  have hcast : (b : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hpos : 0 < (i : ℝ)+1 := by positivity
  have hlt : 1/ε < (i : ℝ)+1 := hb.trans_le (by linarith only [hcast])
  have hp := (div_lt_iff₀ hε).mp hlt
  have hnonneg : 0 ≤ 1/((i : ℝ)+1) := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  apply (div_lt_iff₀ hpos).2
  rw [mul_comm]
  exact hp

/-- Replacing a convergent sequence by a sequence at vanishing distance
does not change its limit. The error rate can depend on the volume. -/
theorem wilsonTendsto_of_dist_le_vanishing {X : Type*} [MetricSpace X]
    (f q : ℕ → X) (a : X) (ρ : ℕ → ℝ)
    (hq : Tendsto q atTop (𝓝 a)) (hρ : Tendsto ρ atTop (𝓝 0))
    (hf : ∀ i, dist (f i) (q i) ≤ ρ i) :
    Tendsto f atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hq (ε/2) hhalf,
    Metric.tendsto_nhds.1 hρ (ε/2) hhalf] with i hqi hri
  have hri' : ρ i < ε/2 := by
    rw [Real.dist_eq, sub_zero] at hri
    exact (le_abs_self _).trans_lt hri
  have ht := dist_triangle (f i) (q i) a
  linarith only [ht,hf i,hqi,hri']

/-- The actual ordered Wilson convergence provides a common cutoff
for finitely many tests with arbitrary index-dependent lower bounds.
The selected volumes form a tail of the original order. The limit is
the ORIGINAL public mixed correlation, not an assumed selected one. -/
theorem wilsonPublicSmear_simultaneous_diagonal {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (hP : T.Properties order) (r : ℕ) (tests : Fin r → WilsonFixedPublicSmear C)
    (start N₀ : ℕ) (floor : ℕ → ℕ) :
    ∃ cutoff target : ℕ → ℕ,
      (∀ i, start ≤ target i) ∧ (∀ i, i ≤ target i) ∧
      (∀ i, N₀ ≤ cutoff i) ∧ (∀ i, floor (target i) ≤ cutoff i) ∧
      Tendsto cutoff atTop atTop ∧ Tendsto target atTop atTop ∧
      ∀ j, Tendsto (fun i => (tests j).eval (cutoff i) (order (target i)))
        atTop (𝓝 ((tests j).mixedLimit T)) := by
  classical
  have hEach (j : Fin r) :
      (∀ᶠ k : ℕ in atTop, C.suitable (order k) (tests j).test) ∧
      ∃ row : ℕ → ℂ,
        (∀ p, C.suitable p (tests j).test →
          Tendsto (fun N => (tests j).eval N p) atTop (𝓝 (row p))) ∧
        Tendsto (fun k => row (order k)) atTop (𝓝 ((tests j).mixedLimit T)) :=
    hP.wilson (tests j).arity (tests j).labels (tests j).test
  have hstarts (j : Fin r) := eventually_atTop.1 (hEach j).1
  choose b hb using hstarts
  have hrows (j : Fin r) := (hEach j).2
  choose row hRow hOuter using hrows
  let target : ℕ → ℕ := fun i => i+(start+∑ j : Fin r, b j)
  have hstart (i : ℕ) : start ≤ target i := by dsimp [target]; omega
  have hindex (i : ℕ) : i ≤ target i := by dsimp [target]; omega
  have hsuitable (j : Fin r) (i : ℕ) :
      C.suitable (order (target i)) (tests j).test := by
    have hsum : b j ≤ ∑ l : Fin r, b l :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (b l)) (Finset.mem_univ j)
    apply hb j (target i)
    dsimp [target]
    omega
  have hTarget : Tendsto target atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    exact hi.trans (hindex i)
  have hthreshold (i : ℕ) (j : Fin r) : ∃ B : ℕ, ∀ N : ℕ, B ≤ N →
      dist ((tests j).eval N (order (target i))) (row j (order (target i))) <
        1/((i : ℝ)+1) := by
    have ht := hRow j (order (target i)) (hsuitable j i)
    exact eventually_atTop.1 (Metric.tendsto_nhds.1 ht _ (by positivity))
  choose B hB using hthreshold
  let cutoff : ℕ → ℕ := fun i =>
    max (max N₀ i) (max (floor (target i)) (∑ j : Fin r, B i j))
  have hN (i : ℕ) : N₀ ≤ cutoff i := by
    exact (le_max_left N₀ i).trans (le_max_left _ _)
  have hFloor (i : ℕ) : floor (target i) ≤ cutoff i := by
    exact (le_max_left (floor (target i)) (∑ j : Fin r, B i j)).trans (le_max_right _ _)
  have hCut : Tendsto cutoff atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k] with i hi
    exact hi.trans ((le_max_right N₀ i).trans (le_max_left _ _))
  refine ⟨cutoff,target,hstart,hindex,hN,hFloor,hCut,hTarget,?_⟩
  intro j
  have hclose (i : ℕ) : dist ((tests j).eval (cutoff i) (order (target i)))
      (row j (order (target i))) ≤ 1/((i : ℝ)+1) := by
    have hsum : B i j ≤ ∑ l : Fin r, B i l :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (B i l)) (Finset.mem_univ j)
    have hlarge : B i j ≤ cutoff i :=
      hsum.trans ((le_max_right (floor (target i)) (∑ l : Fin r, B i l)).trans (le_max_right _ _))
    exact (hB i j (cutoff i) hlarge).le
  exact wilsonTendsto_of_dist_le_vanishing _ _ _
    (fun i => 1/((i : ℝ)+1)) ((hOuter j).comp hTarget)
    wilsonReciprocalTolerance_tendsto_zero hclose

/-- A strictly increasing natural index dominates the natural index. -/
theorem wilsonStrictNat_ge_index (f : ℕ → ℕ) (hf : StrictMono f)
    (n : ℕ) : n ≤ f n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h : f n < f (n+1) := hf (Nat.lt_succ_self n)
    change n+1 ≤ f (n+1)
    exact (Nat.succ_le_succ ih).trans (Nat.succ_le_of_lt h)

/-- Actual public physical periods diverge on an increasing extraction,
without an independent period-divergence premise. -/
theorem wilsonPublicPeriod_tendsto_atTop {g : GaugeGroup}
    (C : WilsonFamily g) (order target : ℕ → ℕ) (horder : StrictMono order)
    (hTarget : Tendsto target atTop atTop) :
    Tendsto (fun i => ((C.period (order (target i))).val : ℝ))
      atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := exists_nat_ge b
  filter_upwards [hTarget.eventually (eventually_ge_atTop k)] with i hi
  have h := hi.trans ((wilsonStrictNat_ge_index order horder (target i)).trans
    (wilsonStrictNat_ge_index (fun j => (C.period j).val) C.periodStrict
      (order (target i))))
  exact hk.trans (by exact_mod_cast h)

/-- Real readout from a fixed finite linear combination of public tests. -/
def wilsonPublicSmearReadout {r : ℕ} (coeff : Fin r → ℂ)
    (z : Fin r → ℂ) : ℝ := (∑ j : Fin r, coeff j * z j).re

theorem wilsonPublicSmearReadout_continuous {r : ℕ} (coeff : Fin r → ℂ) :
    Continuous (wilsonPublicSmearReadout coeff) := by
  unfold wilsonPublicSmearReadout
  apply Complex.continuous_re.comp
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))

/-- A convergent real sequence has one uniform upper bound, including
its finite initial segment. No sign or monotonicity is required. -/
theorem wilsonRealSequence_upperBound (f : ℕ → ℝ) (a : ℝ)
    (hf : Tendsto f atTop (𝓝 a)) : ∃ K : ℝ, ∀ i, f i ≤ K := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hf 1 (by norm_num))
  let L := ∑ i ∈ Finset.range b, |f i|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨|a|+1+L,?_⟩
  intro i
  by_cases hi : b ≤ i
  · have h := hb i hi
    rw [Real.dist_eq] at h
    have hd := le_abs_self (f i-a)
    have ha := le_abs_self a
    linarith only [h,hd,ha,hL]
  · have him : i ∈ Finset.range b := Finset.mem_range.mpr (by omega)
    have hsmall : |f i| ≤ L :=
      Finset.single_le_sum (fun j _ => abs_nonneg (f j)) him
    have hfi := le_abs_self (f i)
    have ha : 0 ≤ |a| := abs_nonneg a
    linarith only [hsmall,hfi,ha]

/-! ## Local realization target, without an assumed moment bound -/

/-- The remaining bridge to separated public tests, for each dense
vector and two elapsed times. The same finite marks approximate six
FIXED finite linear combinations of separated smears; errors may
vanish along the physical volumes. Cutoff floors can depend on volume.
The first three MIXED correlation readouts must be identified with
the selected theory's spectral Laplace values. This is a genuine
localization and spectral-identification hypothesis; not a consequence
of convergence alone. In particular, no moment bound or assumed
continuum convergence appears on the left-hand side of this hypothesis. -/
def ContinuumFixedSmearLocalization {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) : Prop :=
  ∃ D : Set T.H.carrier, Dense D ∧
    ∀ v ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      ∃ (start : ℕ) (floor : ℕ → ℕ) (r : ℕ)
        (tests : Fin r → WilsonFixedPublicSmear C) (coeff : Fin 6 → Fin r → ℂ),
        wilsonPublicSmearReadout (coeff 0) (fun j => (tests j).mixedLimit T) =
          continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time 1 ∧
        wilsonPublicSmearReadout (coeff 1) (fun j => (tests j).mixedLimit T) =
          continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time (1+t) ∧
        wilsonPublicSmearReadout (coeff 2) (fun j => (tests j).mixedLimit T) =
          continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time (1+t+u) ∧
        ∀ k N : ℕ, start ≤ k → floor k ≤ N →
          ∃ S : WilsonPublicAnchoredSample C N (order k),
            let tol := 1/((k : ℝ)+1)
            let z := fun j => (tests j).eval N (order k)
            dist (((S.n0+1 : ℕ) : ℝ)*C.mesh N) (1 : ℝ) ≤ tol ∧
            dist ((S.n : ℝ)*C.mesh N) t ≤ tol ∧
            dist ((S.extra : ℝ)*C.mesh N) u ≤ tol ∧
            dist S.E0 (wilsonPublicSmearReadout (coeff 0) z) ≤ tol ∧
            dist S.E1 (wilsonPublicSmearReadout (coeff 1) z) ≤ tol ∧
            dist S.E2 (wilsonPublicSmearReadout (coeff 2) z) ≤ tol ∧
            dist S.Q0 (wilsonPublicSmearReadout (coeff 3) z) ≤ tol ∧
            dist S.Q1 (wilsonPublicSmearReadout (coeff 4) z) ≤ tol ∧
            dist S.Q2 (wilsonPublicSmearReadout (coeff 5) z) ≤ tol

/-- Derive Stage 9P's full approximation and moment-control hypothesis
from the original ordered convergence and local fixed-smear realization.
In particular the THREE four-mark limits are finite automatically;
their uniform bounds are deduced, not independent hypotheses. -/
theorem continuumPublicMomentRealization_of_fixedSmears {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (horder : StrictMono order) (hP : T.Properties order)
    (hLocal : ContinuumFixedSmearLocalization T order) :
    ContinuumPublicMomentRealization T order := by
  obtain ⟨D,hDense,hLocal⟩ := hLocal
  refine ⟨D,hDense,?_⟩
  intro v hv t u ht hu N₀
  obtain ⟨start,floor,r,tests,coeff,hA,hX,hY,hSamples⟩ := hLocal v hv t u ht hu
  obtain ⟨cutoff,target,hstart,_,hN,hFloor,hCut,hTarget,hDiag⟩ :=
    wilsonPublicSmear_simultaneous_diagonal T order hP r tests start N₀ floor
  let z : ℕ → (Fin r → ℂ) :=
    fun i j => (tests j).eval (cutoff i) (order (target i))
  let lim : Fin r → ℂ := fun j => (tests j).mixedLimit T
  let tol : ℕ → ℝ := fun i => 1/((target i : ℝ)+1)
  let R (a : Fin 6) (i : ℕ) := wilsonPublicSmearReadout (coeff a) (z i)
  let Rlim (a : Fin 6) := wilsonPublicSmearReadout (coeff a) lim
  have htol : Tendsto tol atTop (𝓝 0) :=
    wilsonReciprocalTolerance_tendsto_zero.comp hTarget
  have hz : Tendsto z atTop (𝓝 lim) := by
    apply tendsto_pi_nhds.2
    exact hDiag
  have hR (a : Fin 6) : Tendsto (R a) atTop (𝓝 (Rlim a)) := by
    have hc : ContinuousAt (wilsonPublicSmearReadout (coeff a)) lim :=
      (wilsonPublicSmearReadout_continuous (coeff a)).continuousAt
    exact hc.tendsto.comp hz
  have hs (i : ℕ) :
      ∃ S : WilsonPublicAnchoredSample C (cutoff i) (order (target i)),
        dist (((S.n0+1 : ℕ) : ℝ)*C.mesh (cutoff i)) (1 : ℝ) ≤ tol i ∧
        dist ((S.n : ℝ)*C.mesh (cutoff i)) t ≤ tol i ∧
        dist ((S.extra : ℝ)*C.mesh (cutoff i)) u ≤ tol i ∧
        dist S.E0 (R 0 i) ≤ tol i ∧ dist S.E1 (R 1 i) ≤ tol i ∧
        dist S.E2 (R 2 i) ≤ tol i ∧ dist S.Q0 (R 3 i) ≤ tol i ∧
        dist S.Q1 (R 4 i) ≤ tol i ∧ dist S.Q2 (R 5 i) ≤ tol i :=
    hSamples (target i) (cutoff i) (hstart i) (hFloor i)
  choose S hs0 hs1 hs2 he0 he1 he2 hq0 hq1 hq2 using hs
  have hanchor : Tendsto (fun i => (((S i).n0+1 : ℕ) : ℝ)*C.mesh (cutoff i))
      atTop (𝓝 1) :=
    wilsonTendsto_of_dist_le_vanishing _ (fun _ => 1) 1 tol tendsto_const_nhds htol hs0
  have helapsed : Tendsto (fun i => ((S i).n : ℝ)*C.mesh (cutoff i))
      atTop (𝓝 t) :=
    wilsonTendsto_of_dist_le_vanishing _ (fun _ => t) t tol tendsto_const_nhds htol hs1
  have hextra : Tendsto (fun i => ((S i).extra : ℝ)*C.mesh (cutoff i))
      atTop (𝓝 u) :=
    wilsonTendsto_of_dist_le_vanishing _ (fun _ => u) u tol tendsto_const_nhds htol hs2
  have he0lim := wilsonTendsto_of_dist_le_vanishing _ (R 0) (Rlim 0) tol (hR 0) htol he0
  have he1lim := wilsonTendsto_of_dist_le_vanishing _ (R 1) (Rlim 1) tol (hR 1) htol he1
  have he2lim := wilsonTendsto_of_dist_le_vanishing _ (R 2) (Rlim 2) tol (hR 2) htol he2
  change Tendsto (fun i => (S i).E0) atTop
    (𝓝 (wilsonPublicSmearReadout (coeff 0) (fun j => (tests j).mixedLimit T))) at he0lim
  change Tendsto (fun i => (S i).E1) atTop
    (𝓝 (wilsonPublicSmearReadout (coeff 1) (fun j => (tests j).mixedLimit T))) at he1lim
  change Tendsto (fun i => (S i).E2) atTop
    (𝓝 (wilsonPublicSmearReadout (coeff 2) (fun j => (tests j).mixedLimit T))) at he2lim
  rw [hA] at he0lim
  rw [hX] at he1lim
  rw [hY] at he2lim
  have hq0lim := wilsonTendsto_of_dist_le_vanishing _ (R 3) (Rlim 3) tol (hR 3) htol hq0
  have hq1lim := wilsonTendsto_of_dist_le_vanishing _ (R 4) (Rlim 4) tol (hR 4) htol hq1
  have hq2lim := wilsonTendsto_of_dist_le_vanishing _ (R 5) (Rlim 5) tol (hR 5) htol hq2
  obtain ⟨K0,hK0⟩ := wilsonRealSequence_upperBound _ _ hq0lim
  obtain ⟨K1,hK1⟩ := wilsonRealSequence_upperBound _ _ hq1lim
  obtain ⟨K2,hK2⟩ := wilsonRealSequence_upperBound _ _ hq2lim
  refine ⟨cutoff,target,S,max K0 (max K1 K2),hN,hCut,hTarget,
    wilsonPublicPeriod_tendsto_atTop C order target horder hTarget,
    hanchor,helapsed,hextra,he0lim,he1lim,he2lim,?_⟩
  intro i
  exact ⟨(hK0 i).trans (le_max_left _ _),
    (hK1 i).trans ((le_max_left K1 K2).trans (le_max_right _ _)),
    (hK2 i).trans ((le_max_right K1 K2).trans (le_max_right _ _))⟩

/-- Same mass-gap predicate. The original convergence eliminates the
separate simultaneous moment-limit and moment-bound requirements
provided the fixed-smear localization and spectral identification hold.
No assertion of either the seed or localization is made here. -/
theorem continuumMassGap_of_regular_seed_fixedSmears {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (horder : StrictMono order) (hReg : WilsonRegularity C)
    (hP : T.Properties order) (hSeed : WilsonDyadicSmallDefect C order)
    (hLocal : ContinuumFixedSmearLocalization T order) : T.HasMassGap :=
  continuumMassGap_of_regular_seed_publicMoments T order hReg hP hSeed
    (continuumPublicMomentRealization_of_fixedSmears T order horder hP hLocal)

end YangMills

#print axioms YangMills.WilsonFixedPublicSmear
#print axioms YangMills.WilsonFixedPublicSmear.eval
#print axioms YangMills.WilsonFixedPublicSmear.mixedLimit
#print axioms YangMills.wilsonReciprocalTolerance_tendsto_zero
#print axioms YangMills.wilsonTendsto_of_dist_le_vanishing
#print axioms YangMills.wilsonPublicSmear_simultaneous_diagonal
#print axioms YangMills.wilsonStrictNat_ge_index
#print axioms YangMills.wilsonPublicPeriod_tendsto_atTop
#print axioms YangMills.wilsonPublicSmearReadout
#print axioms YangMills.wilsonPublicSmearReadout_continuous
#print axioms YangMills.wilsonRealSequence_upperBound
#print axioms YangMills.ContinuumFixedSmearLocalization
#print axioms YangMills.continuumPublicMomentRealization_of_fixedSmears
#print axioms YangMills.continuumMassGap_of_regular_seed_fixedSmears
