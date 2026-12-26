import WilsonContinuumRegularity

/-!
# Stage 9D — Anchored uncentered Wilson transfer pairings

Compilation candidate, based on verified Stage 9C commit
8821b68e82e523fc1a255d134e28743db1372803 (471 axiom reports).

A single finite Wilson L2 vector gives three actual normalized
transfer pairings at anchor, anchor + elapsed, and anchor + elapsed
+ extra steps. Subtracting the last two cancels the leading mode
exactly. The earlier UNcentered diagonal controls the coefficient
mass after the anchor; no uniform norm of the unpropagated vectors
or explicit approximation of a vacuum projection is required.

The continuum result uses the same selected-theory PVM as Stage 9.
It does not prove that the public lattice smeared correlators are
these uncentered pairings. That identification, including the phase
and the ordered limits, is still to be made. The one-scale quantitative
seed remains unproved.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace ComplexConjugate

/-! ## Direct operator diagonals and their spectral sums -/

/-- Diagonal of a genuine continuous linear operator power. -/
def transferUncenteredDiagonal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (P : H →L[ℂ] H) (v : H) (n : ℕ) : ℝ :=
  (inner ℂ v ((P^n) v)).re

/-- Parseval for the full diagonal, including the leading mode.
Unlike a stipulated spectral sum, its value is the actual inner
product of the operator power on the specified vector. -/
theorem transferUncenteredDiagonal_hasSum {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (r : ι → ℝ)
    (he : ∀ j, P (b j) = (r j : ℂ) • b j) (v : H) (n : ℕ) :
    HasSum (fun j => ‖inner ℂ (b j) v‖^2 * (r j)^n)
      (transferUncenteredDiagonal P v n) := by
  let F : H →L[ℂ] ℂ := (innerSL ℂ v).comp (P^n)
  have h := Complex.hasSum_re ((b.hasSum_repr v).mapL F)
  have hterm (j : ι) :
      (F (b.repr v j • b j)).re = ‖inner ℂ (b j) v‖^2 * (r j)^n := by
    rw [b.repr_apply_apply]
    change (inner ℂ v ((P^n) (inner ℂ (b j) v • b j))).re = _
    rw [map_smul, transferEigenvector_pow P (b j) (r j : ℂ) (he j) n,
      smul_smul, inner_smul_right, ← Complex.ofReal_pow]
    have hc : inner ℂ v (b j) = conj (inner ℂ (b j) v) :=
      (inner_conj_symm v (b j)).symm
    rw [hc]
    rw [show inner ℂ (b j) v * ((r j ^ n : ℝ) : ℂ) *
        conj (inner ℂ (b j) v) =
        (conj (inner ℂ (b j) v) * inner ℂ (b j) v) * ((r j ^ n : ℝ) : ℂ) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      transferComplex_conj_mul_re_norm_sq]
  change HasSum (fun j => (F (b.repr v j • b j)).re)
    (transferUncenteredDiagonal P v n) at h
  simpa only [hterm] using h

/-- Anchored difference estimate for any actual operator diagonal
with a complete nonnegative eigenbasis, one designated leading
mode at ratio 1, and bounds on all other modes. -/
theorem transferUncenteredDiagonal_anchoredSub_le {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (b : HilbertBasis ι ℂ H) (r : ι → ℝ)
    (he : ∀ j, P (b j) = (r j : ℂ) • b j) (hr : ∀ j, 0 ≤ r j)
    (i : ι) (hi : r i = 1) (v : H) (a n d : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdec : ∀ j, j ≠ i → (r j)^n ≤ B) :
    transferUncenteredDiagonal P v (a+n) -
      transferUncenteredDiagonal P v (a+n+d) ≤
      transferUncenteredDiagonal P v a * B := by
  classical
  have ha := transferUncenteredDiagonal_hasSum P b r he v a
  have hn := transferUncenteredDiagonal_hasSum P b r he v (a+n)
  have hd := transferUncenteredDiagonal_hasSum P b r he v (a+n+d)
  apply hasSum_le _ (hn.sub hd) (ha.mul_right B)
  intro j
  change ‖inner ℂ (b j) v‖^2 * (r j)^(a+n) -
      ‖inner ℂ (b j) v‖^2 * (r j)^(a+n+d) ≤
      (‖inner ℂ (b j) v‖^2 * (r j)^a) * B
  by_cases hj : j = i
  · subst j
    rw [hi]
    simp only [one_pow, mul_one, sub_self]
    positivity
  · calc
      _ ≤ ‖inner ℂ (b j) v‖^2 * (r j)^(a+n) :=
        sub_le_self _ (mul_nonneg (sq_nonneg _) (pow_nonneg (hr j) _))
      _ = (‖inner ℂ (b j) v‖^2 * (r j)^a) * (r j)^n := by
        rw [pow_add, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hdec j hj)
        (mul_nonneg (sq_nonneg _) (pow_nonneg (hr j) _))

/-- The normalized operator really is the Wilson L2 transfer
operator divided by the largest eigenvalue. -/
def wilsonNormalizedTransfer {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (leading : ℝ) :
    WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)) →L[ℂ]
      WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)) :=
  ((leading⁻¹ : ℝ) : ℂ) •
    wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))

theorem wilsonNormalizedTransfer_eigen {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (leading ev : ℝ)
    (v : WilsonTransferL2 C (cubeSides (C.period p * C.denominator N)))
    (h : wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      v = (ev : ℂ) • v) :
    wilsonNormalizedTransfer C N p leading v = ((ev/leading : ℝ) : ℂ) • v := by
  have hscalar : leading⁻¹ * ev = ev / leading := by
    rw [div_eq_mul_inv, mul_comm]
  unfold wilsonNormalizedTransfer
  rw [ContinuousLinearMap.smul_apply, h, smul_smul, ← Complex.ofReal_mul, hscalar]

/-- The three samples must use the SAME vector and the SAME actual
normalized transfer operator at a given cutoff and volume. -/
def WilsonUncenteredTriple {g : GaugeGroup} (C : WilsonFamily g)
    (N p a n d : ℕ) (A X Y : ℝ) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ
      (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : ι → ℝ) (i : ι)
    (v : WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))),
    (∀ j, 0 ≤ ev j) ∧
    (∀ j, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b j) = (ev j : ℂ) • b j) ∧
    0 < ev i ∧ (∀ j, ev j ≤ ev i) ∧
    A = transferUncenteredDiagonal (wilsonNormalizedTransfer C N p (ev i)) v a ∧
    X = transferUncenteredDiagonal (wilsonNormalizedTransfer C N p (ev i)) v (a+n) ∧
    Y = transferUncenteredDiagonal (wilsonNormalizedTransfer C N p (ev i)) v (a+n+d)

/-- Such a triple always exists for a specified actual lattice vector
when the coupling is nonnegative. The approximation problem, not
the existence of the spectral basis, is the remaining issue. -/
theorem wilsonUncenteredTriple_exists {g : GaugeGroup} (C : WilsonFamily g)
    (N p a n d : ℕ) (hβ : 0 ≤ C.beta N p)
    (v : WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))) :
    ∃ leading : ℝ, 0 < leading ∧ WilsonUncenteredTriple C N p a n d
      (transferUncenteredDiagonal (wilsonNormalizedTransfer C N p leading) v a)
      (transferUncenteredDiagonal (wilsonNormalizedTransfer C N p leading) v (a+n))
      (transferUncenteredDiagonal (wilsonNormalizedTransfer C N p leading) v (a+n+d)) := by
  obtain ⟨ι,b,ev,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p
      (cubeSides (C.period p * C.denominator N)) hβ
  exact ⟨ev i,hi,ι,b,ev,i,v,hn,he,hi,hmax,rfl,rfl,rfl⟩

/-- The verified Wilson defect estimate supplies the decay for the
anchored uncentered differences, at the actual public mesh. -/
theorem wilsonUncenteredTriple_sub_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p a n d : ℕ) (A X Y m : ℝ)
    (hβ : 0 ≤ C.beta N p)
    (hD : wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m ((C.period p).val : ℝ))
    (hSample : WilsonUncenteredTriple C N p a n d A X Y) :
    X - Y ≤ A * Real.exp (-m * ((n : ℝ) * C.mesh N)) := by
  obtain ⟨ι,b,ev,i,v,hn,he,hi,hmax,hA,hX,hY⟩ := hSample
  let l : ℕ+ := C.period p * C.denominator N
  have hD' : wilsonDefect C N p l ≤
      transferPhysicalDefectThreshold m ((l.val : ℝ) * C.mesh N) := by
    change wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m (((C.period p * C.denominator N).val : ℝ) * C.mesh N)
    rw [wilsonTransferPublicSide_mul_mesh C N p]
    exact hD
  have hpow := wilsonTransferOperator_logDefect_bound C N p (cubeSides l) hβ
    b ev hn he i hi hmax l.val l.pos (wilsonDefect C N p l)
    (wilsonDefect_ge_traceLog_of_beta_nonneg C N p l hβ)
  let r : ι → ℝ := fun j => ev j / ev i
  have hdec (j : ι) (hj : j ≠ i) : (r j)^n ≤
      Real.exp (-m * ((n : ℝ) * C.mesh N)) :=
    transferRatio_pow_le_physical_exp (r j) m (C.mesh N)
      (div_nonneg (hn j) hi.le)
      (transferRatio_le_exp_of_physicalDefect l (r j) (wilsonDefect C N p l)
        m (C.mesh N) (hpow j hj) hD') n
  have hnorm (j : ι) : wilsonNormalizedTransfer C N p (ev i) (b j) =
      (r j : ℂ) • b j :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev j) (b j) (he j)
  have hri : r i = 1 := div_self hi.ne'
  rw [hA,hX,hY]
  exact transferUncenteredDiagonal_anchoredSub_le _ b r hnorm
    (fun j => div_nonneg (hn j) hi.le) i hri v a n d _
    (Real.exp_pos _).le hdec

/-! ## Uncentered continuum Laplace pairings -/

/-- The full nonnegative-energy Laplace pairing, including the
zero-energy weight. On forward-cone-supported spectral measures
this is the ordinary Euclidean-time semigroup diagonal. -/
def continuumUncenteredLaplace {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : X → ℝ) (t : ℝ) : ℝ :=
  μ.real {x | E x = 0} + continuumPositiveLaplace μ E t

theorem continuumUncenteredLaplace_eq_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (hE : Measurable E)
    (t : ℝ) (ht : 0 ≤ t) :
    continuumUncenteredLaplace μ E t =
      ∫ x, {x | 0 ≤ E x}.indicator (fun x => Real.exp (-t * E x)) x ∂μ := by
  let Z : Set X := {x | E x = 0}
  let S : Set X := {x | 0 < E x}
  have hZ : MeasurableSet Z := by
    change MeasurableSet (E ⁻¹' ({0} : Set ℝ))
    exact hE (measurableSet_singleton 0)
  have hI : Integrable (Z.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (μ := μ) (1 : ℝ)).indicator hZ
  have hF := continuumPositiveLaplace_integrable μ E hE t ht
  have hsplit : {x | 0 ≤ E x}.indicator (fun x => Real.exp (-t * E x)) =
      fun x => Z.indicator (fun _ => (1 : ℝ)) x +
        S.indicator (fun x => Real.exp (-t * E x)) x := by
    funext x
    rcases lt_trichotomy (E x) 0 with h | h | h
    · have h1 : x ∉ {x | 0 ≤ E x} := not_le.mpr h
      have h2 : x ∉ Z := h.ne
      have h3 : x ∉ S := not_lt.mpr h.le
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem h3, add_zero]
    · have h1 : x ∈ {x | 0 ≤ E x} := h.symm.le
      have h2 : x ∈ Z := h
      have h3 : x ∉ S := not_lt.mpr h.le
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
        Set.indicator_of_notMem h3, h, mul_zero, Real.exp_zero, add_zero]
    · have h1 : x ∈ {x | 0 ≤ E x} := h.le
      have h2 : x ∉ Z := h.ne'
      have h3 : x ∈ S := h
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_mem h3, zero_add]
  unfold continuumUncenteredLaplace continuumPositiveLaplace
  change μ.real Z + (∫ x, S.indicator (fun x => Real.exp (-t * E x)) x ∂μ) = _
  rw [hsplit, integral_add hI hF, integral_indicator_const _ hZ, smul_eq_mul, mul_one]

theorem continuumUncenteredLaplace_nonneg {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (t : ℝ) :
    0 ≤ continuumUncenteredLaplace μ E t := by
  unfold continuumUncenteredLaplace continuumPositiveLaplace
  refine add_nonneg measureReal_nonneg (integral_nonneg ?_)
  intro x
  by_cases hx : x ∈ {x | 0 < E x}
  · rw [Set.indicator_of_mem hx]
    exact (Real.exp_pos _).le
  · simp only [Set.indicator_of_notMem hx, Pi.zero_apply, le_refl]

/-- Positive-energy diagonals tend to zero along any nonnegative
sequence of times tending to infinity. This is dominated convergence,
not an assumed gap or vacuum uniqueness statement. -/
theorem continuumPositiveLaplace_tendsto_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (hE : Measurable E)
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k) (hlim : Tendsto τ atTop atTop) :
    Tendsto (fun k => continuumPositiveLaplace μ E (τ k)) atTop (𝓝 0) := by
  let S : Set X := {x | 0 < E x}
  let f : ℕ → X → ℝ := fun k =>
    S.indicator (fun x => Real.exp (-(τ k) * E x))
  have hD : Tendsto (fun k => ∫ x, f k x ∂μ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (continuumPositiveLaplace_integrable μ E hE (τ k) (hτ k)).aestronglyMeasurable)
      (integrable_const 1) (fun k => Filter.Eventually.of_forall ?_)
      (Filter.Eventually.of_forall ?_)
    · intro x
      by_cases hx : x ∈ S
      · have hp : 0 < E x := hx
        change ‖S.indicator (fun x => Real.exp (-(τ k) * E x)) x‖ ≤ 1
        rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        calc
          _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hτ k)) hp.le)
          _ = 1 := Real.exp_zero
      · simp [f, Set.indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ S
      · have hp : 0 < E x := hx
        have hlin : Tendsto (fun k => -(τ k) * E x) atTop atBot := by
          apply tendsto_atBot.2
          intro b
          filter_upwards [hlim.eventually (eventually_ge_atTop (-b / E x))] with k hk
          have hmul := (div_le_iff₀ hp).mp hk
          linarith only [hmul]
        have hExp : Tendsto (Real.exp ∘ fun k : ℕ => -(τ k) * E x)
            atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
        rw [Function.comp_def] at hExp
        simpa only [f, Set.indicator_of_mem hx] using hExp
      · simp only [f, Set.indicator_of_notMem hx]
        exact tendsto_const_nhds
  simpa [f, S, continuumPositiveLaplace] using hD

/-! ## A more direct actual approximation target -/

/-- Uncentered realization at a fixed physical anchor 1.
For each vector in a dense subset and each elapsed time and extra
time, approximate THREE ordinary transfer pairings simultaneously.
There is no subtraction of a vacuum state in this hypothesis and no
uniform bound on the underlying lattice vector norms. The first
pairing converges to the finite, fixed continuum anchor value.

This remains a genuine analytic hypothesis on the selected theory,
not a theorem of smeared Wilson convergence. -/
def ContinuumUncenteredRealization {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) : Prop :=
  ∃ D : Set T.H.carrier, Dense D ∧
    ∀ v ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → ∀ N₀ : ℕ,
      ∃ (cutoff target anchor elapsed extra : ℕ → ℕ)
        (A X Y : ℕ → ℝ),
        (∀ k, N₀ ≤ cutoff k) ∧
        Tendsto cutoff atTop atTop ∧ Tendsto target atTop atTop ∧
        Tendsto (fun k => (anchor k : ℝ) * C.mesh (cutoff k)) atTop (𝓝 1) ∧
        Tendsto (fun k => (elapsed k : ℝ) * C.mesh (cutoff k)) atTop (𝓝 t) ∧
        Tendsto (fun k => (extra k : ℝ) * C.mesh (cutoff k)) atTop (𝓝 u) ∧
        Tendsto A atTop (𝓝 (continuumUncenteredLaplace
          (T.theory.energyMomentum.diagonal v) time 1)) ∧
        Tendsto X atTop (𝓝 (continuumUncenteredLaplace
          (T.theory.energyMomentum.diagonal v) time (1+t))) ∧
        Tendsto Y atTop (𝓝 (continuumUncenteredLaplace
          (T.theory.energyMomentum.diagonal v) time (1+t+u))) ∧
        ∀ k, WilsonUncenteredTriple C (cutoff k) (order (target k))
          (anchor k) (elapsed k) (extra k) (A k) (X k) (Y k)

/-- Pass the uniform finite anchored difference estimate to the
selected continuum spectral measure, without identifying the lattice
vacuum vectors or bounding cutoff-dependent vector norms. -/
theorem continuumUncentered_sub_decay_of_oneScale {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k))
    (hR : ContinuumUncenteredRealization T order) :
    ∃ m : ℝ, 0 < m ∧ ∃ D : Set T.H.carrier, Dense D ∧
      ∀ v ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
        continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time (1+t) -
        continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time (1+t+u) ≤
        continuumUncenteredLaplace (T.theory.energyMomentum.diagonal v) time 1 *
          Real.exp (-m*t) := by
  obtain ⟨m,hm,N₀,hD⟩ := wilsonDefect_uniformPhysicalThreshold_of_oneScale C order hH hβ
  obtain ⟨D,hDense,hR⟩ := hR
  refine ⟨m,hm,D,hDense,?_⟩
  intro v hv t u ht hu
  obtain ⟨cutoff,target,anchor,elapsed,extra,A,X,Y,hN,_,_,_,htime,_,hA,hX,hY,hsample⟩ :=
    hR v hv t u ht hu N₀
  have hBound (k : ℕ) : X k - Y k ≤
      A k * Real.exp (-m * ((elapsed k : ℝ) * C.mesh (cutoff k))) := by
    obtain ⟨hb,hd⟩ := hD (cutoff k) (hN k) (target k)
    exact wilsonUncenteredTriple_sub_le C (cutoff k) (order (target k))
      (anchor k) (elapsed k) (extra k) (A k) (X k) (Y k) m hb hd (hsample k)
  have hc : Continuous (fun x : ℝ => Real.exp (-m*x)) := by fun_prop
  have hct : Tendsto (fun x : ℝ => Real.exp (-m*x)) (𝓝 t)
      (𝓝 (Real.exp (-m*t))) := hc.continuousAt
  have hExp := hct.comp htime
  exact le_of_tendsto_of_tendsto' (hX.sub hY) (hA.mul hExp) hBound

/-- The ordinary uncentered difference cancels the zero-energy atom.
Then let the extra time grow without bound, using dominated
convergence, to recover the excited continuum Laplace decay. -/
theorem continuumPositiveLaplace_decay_of_uncentered {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (hE : Measurable E)
    (m : ℝ)
    (h : ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      continuumUncenteredLaplace μ E (1+t) -
        continuumUncenteredLaplace μ E (1+t+u) ≤
        continuumUncenteredLaplace μ E 1 * Real.exp (-m*t)) :
    ∀ t : ℝ, 0 ≤ t →
      continuumPositiveLaplace μ E (1+t) ≤
        continuumUncenteredLaplace μ E 1 * Real.exp (-m*t) := by
  intro t ht
  let τ : ℕ → ℝ := fun k => 1+t+(k : ℝ)
  have hτ : ∀ k, 0 ≤ τ k := by intro k; dsimp [τ]; positivity
  have hlim : Tendsto τ atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge (b-(1+t))
    filter_upwards [eventually_ge_atTop n] with k hk
    have hk' : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [τ]
    linarith only [hn,hk']
  have hZero := continuumPositiveLaplace_tendsto_zero μ E hE τ hτ hlim
  have hSub : Tendsto (fun k => continuumPositiveLaplace μ E (1+t) -
      continuumPositiveLaplace μ E (τ k)) atTop
      (𝓝 (continuumPositiveLaplace μ E (1+t))) := by
    have hc : Tendsto (fun _ : ℕ => continuumPositiveLaplace μ E (1+t))
        atTop (𝓝 (continuumPositiveLaplace μ E (1+t))) := tendsto_const_nhds
    simpa only [sub_zero] using hc.sub hZero
  have hb (k : ℕ) : continuumPositiveLaplace μ E (1+t) -
      continuumPositiveLaplace μ E (τ k) ≤
      continuumUncenteredLaplace μ E 1 * Real.exp (-m*t) := by
    have h' := h t (k : ℝ) ht (by positivity)
    unfold continuumUncenteredLaplace at h' ⊢
    dsimp only [τ]
    linarith only [h']
  exact le_of_tendsto_of_tendsto' hSub tendsto_const_nhds hb

/-- Exclude the positive-energy strip from ordinary uncentered
approximations, using a fixed earlier anchor rather than t=0. -/
theorem continuumEnergyGap_of_dense_uncentered {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (m : ℝ) (hm : 0 < m)
    (D : Set H.carrier) (hD : Dense D)
    (h : ∀ v ∈ D, ∀ t u : ℝ, 0 ≤ t → 0 ≤ u →
      continuumUncenteredLaplace (W.energyMomentum.diagonal v) time (1+t) -
      continuumUncenteredLaplace (W.energyMomentum.diagonal v) time (1+t+u) ≤
      continuumUncenteredLaplace (W.energyMomentum.diagonal v) time 1 *
        Real.exp (-m*t)) : W.HasEnergyGap := by
  refine ⟨m/2, by linarith, ?_⟩
  have htime := continuumTime_continuous.measurable
  have hs : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < m/2} :=
    (measurableSet_lt measurable_const htime).inter
      (measurableSet_lt htime measurable_const)
  apply continuumProjection_zero_of_dense_diagonal_zero W.energyMomentum _ hs D hD
  intro v hv
  let μ := W.energyMomentum.diagonal v
  let K := continuumUncenteredLaplace μ time 1
  have hK : 0 ≤ K := continuumUncenteredLaplace_nonneg μ time 1
  have hdec := continuumPositiveLaplace_decay_of_uncentered μ time htime m (h v hv)
  apply continuumPositiveLaplace_strip_zero μ time htime
    (K * Real.exp m) m (m/2) 1 (mul_nonneg hK (Real.exp_pos _).le) (by linarith)
  intro q hq _
  have hb := hdec (q-1) (sub_nonneg.mpr hq)
  have htime' : 1+(q-1) = q := by ring
  rw [htime'] at hb
  have he : K * Real.exp (-m*(q-1)) =
      (K * Real.exp m) * Real.exp (-m*q) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  exact hb.trans_eq he

/-- New conditional endpoint: the SAME mass-gap predicate from the
original regularity and reconstruction, the numerical seed, and
uncentered three-time realization. No excited-state subtraction
or lattice vacuum identification is required in the approximation
premise. This does NOT prove that premise or the seed. -/
theorem continuumMassGap_of_regular_seed_uncentered {g : GaugeGroup}
    {C : WilsonFamily g} (T : Hierarchy C) (order : ℕ → ℕ)
    (hReg : WilsonRegularity C) (hP : T.Properties order)
    (hSeed : WilsonDyadicSmallDefect C order)
    (hR : ContinuumUncenteredRealization T order) : T.HasMassGap := by
  obtain ⟨m,hm,D,hDense,h⟩ := continuumUncentered_sub_decay_of_oneScale T order
    ((wilsonOneScale_iff_smallDefect_of_regularity C order hReg).mpr hSeed)
    (wilsonBeta_eventualNonneg_of_regularity C order hReg) hR
  exact continuumMassGap_of_energyGap T.theory hP.reconstruction.axioms.w0
    (continuumEnergyGap_of_dense_uncentered T.theory m hm D hDense h)
    (continuumJointNullCovariance_of_W0 T.theory hP.reconstruction.axioms.w0)
    continuumLowMassBoostCover_holds

end YangMills

#print axioms YangMills.transferUncenteredDiagonal
#print axioms YangMills.transferUncenteredDiagonal_hasSum
#print axioms YangMills.transferUncenteredDiagonal_anchoredSub_le
#print axioms YangMills.wilsonNormalizedTransfer
#print axioms YangMills.wilsonNormalizedTransfer_eigen
#print axioms YangMills.WilsonUncenteredTriple
#print axioms YangMills.wilsonUncenteredTriple_exists
#print axioms YangMills.wilsonUncenteredTriple_sub_le
#print axioms YangMills.continuumUncenteredLaplace
#print axioms YangMills.continuumUncenteredLaplace_eq_integral
#print axioms YangMills.continuumUncenteredLaplace_nonneg
#print axioms YangMills.continuumPositiveLaplace_tendsto_zero
#print axioms YangMills.ContinuumUncenteredRealization
#print axioms YangMills.continuumUncentered_sub_decay_of_oneScale
#print axioms YangMills.continuumPositiveLaplace_decay_of_uncentered
#print axioms YangMills.continuumEnergyGap_of_dense_uncentered
#print axioms YangMills.continuumMassGap_of_regular_seed_uncentered
