import WilsonTransferDyadicScale

/-!
# Stage 9 — Conditional continuum spectral bridge

CANDIDATE after verified Stage 8.8D, commit
1516988768bd809ffc2b9e9acdb15e3908d58e1b (385 audits).

The finite-lattice operator and its uniform rate are the actual Wilson
operator of the public family. The new analytic hypothesis identifies
positive-energy diagonals of the SELECTED reconstructed theory with
limits of bounded excited Wilson transfer diagonals. It does not assert
that the public smeared-correlation convergence alone gives this.

We then pass the exponential bound to the limit, exclude the low-energy
spectral strip by positivity, and use density to annihilate its PVM.
The invariant-mass statement additionally requires joint PVM null-set
covariance and a countable proper-Lorentz low-mass cover. Those two
hypotheses, spectral realization, and the weak-coupling seed are not
proved here. No new axiom is introduced.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 7000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators

/-! ## Actual finite Wilson spectral diagonals -/

/-- A diagonal of the normalized transfer powers with the leading
eigenmode removed. The vector, basis, and eigenvalues belong to the
concrete Wilson L2 space; K bounds its total spectral coefficient mass. -/
def WilsonExcitedDiagonalSample {g : GaugeGroup} (C : WilsonFamily g)
    (N p n : ℕ) (K z : ℝ) : Prop := by
  classical
  exact
    let l := C.period p * C.denominator N
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C (cubeSides l)))
      (a : ι → ℝ) (i : ι) (v : WilsonTransferL2 C (cubeSides l)) (M : ℝ),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, wilsonTransferOperator C N p (cubeSides l) (b j) = (a j : ℂ) • b j) ∧
      0 < a i ∧ (∀ j, a j ≤ a i) ∧
      HasSum (fun j => ‖inner ℂ (b j) v‖ ^ 2) M ∧ M ≤ K ∧
      HasSum (fun j => if j = i then 0 else
        ‖inner ℂ (b j) v‖ ^ 2 * (a j / a i)^n) z

theorem wilsonExcitedDiagonalSample_le {g : GaugeGroup}
    (C : WilsonFamily g) (N p n : ℕ) (K z m : ℝ)
    (hβ : 0 ≤ C.beta N p)
    (hD : wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m ((C.period p).val : ℝ))
    (hSample : WilsonExcitedDiagonalSample C N p n K z) :
    z ≤ K * Real.exp (-m * ((n : ℝ) * C.mesh N)) := by
  classical
  obtain ⟨ι,b,a,i,v,M,hn,he,hi,hmax,hw,hM,hz⟩ := hSample
  let l : ℕ+ := C.period p * C.denominator N
  have hD' : wilsonDefect C N p l ≤
      transferPhysicalDefectThreshold m ((l.val : ℝ) * C.mesh N) := by
    change wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m (((C.period p * C.denominator N).val : ℝ) * C.mesh N)
    rw [wilsonTransferPublicSide_mul_mesh C N p]
    exact hD
  have hpow := wilsonTransferOperator_logDefect_bound C N p (cubeSides l) hβ
    b a hn he i hi hmax l.val l.pos (wilsonDefect C N p l)
    (wilsonDefect_ge_traceLog_of_beta_nonneg C N p l hβ)
  have hDecay (j : ι) (hj : j ≠ i) :
      (a j / a i)^n ≤ Real.exp (-m * ((n : ℝ) * C.mesh N)) :=
    transferRatio_pow_le_physical_exp (a j / a i) m (C.mesh N)
      (div_nonneg (hn j) hi.le)
      (transferRatio_le_exp_of_physicalDefect l (a j / a i)
        (wilsonDefect C N p l) m (C.mesh N) (hpow j hj) hD') n
  have hle : z ≤ Real.exp (-m * ((n : ℝ) * C.mesh N)) * M := by
    apply hasSum_le _ hz (hw.mul_left _)
    intro j
    by_cases hj : j = i
    · rw [if_pos hj]
      positivity
    · rw [if_neg hj, mul_comm (Real.exp _) _]
      exact mul_le_mul_of_nonneg_left (hDecay j hj) (sq_nonneg _)
  calc
    z ≤ Real.exp (-m * ((n : ℝ) * C.mesh N)) * M := hle
    _ ≤ Real.exp (-m * ((n : ℝ) * C.mesh N)) * K :=
      mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-! ## Positive scalar spectral Laplace transforms -/

def continuumPositiveLaplace {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (E : X → ℝ) (t : ℝ) : ℝ :=
  ∫ x, {x | 0 < E x}.indicator (fun x => Real.exp (-t * E x)) x ∂μ

theorem continuumPositiveLaplace_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (hE : Measurable E)
    (t : ℝ) (ht : 0 ≤ t) :
    Integrable ({x | 0 < E x}.indicator (fun x => Real.exp (-t * E x))) μ := by
  have hs : MeasurableSet {x | 0 < E x} := measurableSet_lt measurable_const hE
  have hf : Measurable (fun x => Real.exp (-t * E x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hE)
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (hf.indicator hs).aestronglyMeasurable ?_
  filter_upwards [] with x
  by_cases hx : x ∈ {x | 0 < E x}
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-t * E x) ≤ Real.exp 0 :=
        Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_of_lt hx))
      _ = 1 := Real.exp_zero
  · rw [Set.indicator_of_notMem hx]
    norm_num

/-- The contribution of any strictly positive low-energy strip is bounded
below by its measure multiplied by the exponential at the upper endpoint. -/
theorem continuumPositiveLaplace_strip_lower {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (hE : Measurable E)
    (δ t : ℝ) (ht : 0 ≤ t) :
    μ.real {x | 0 < E x ∧ E x < δ} * Real.exp (-δ * t) ≤
      continuumPositiveLaplace μ E t := by
  let B : Set X := {x | 0 < E x ∧ E x < δ}
  let S : Set X := {x | 0 < E x}
  let f : X → ℝ := S.indicator (fun x => Real.exp (-t * E x))
  let q : X → ℝ := B.indicator (fun _ => Real.exp (-δ * t))
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const hE).inter (measurableSet_lt hE measurable_const)
  have hq : Integrable q μ :=
    (integrable_const (μ := μ) (Real.exp (-δ * t))).indicator hB
  have hf : Integrable f μ := continuumPositiveLaplace_integrable μ E hE t ht
  have hqf : q ≤ f := by
    intro x
    by_cases hx : x ∈ B
    · have hp : x ∈ S := hx.1
      simp only [q, f, Set.indicator_of_mem hx, Set.indicator_of_mem hp]
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hx.2.le ht
      nlinarith only [h]
    · simp only [q, Set.indicator_of_notMem hx]
      by_cases hp : x ∈ S
      · simp only [f, Set.indicator_of_mem hp]
        exact (Real.exp_pos _).le
      · simp only [f, Set.indicator_of_notMem hp, le_refl]
  have hle := integral_mono hq hf hqf
  have hqeq : ∫ x, q x ∂μ = μ.real B * Real.exp (-δ * t) := by
    dsimp only [q]
    rw [integral_indicator_const _ hB, smul_eq_mul]
  rw [hqeq] at hle
  exact hle

/-- A strictly slower exponential cannot be dominated at every large time
by a fixed faster exponential unless its nonnegative coefficient is zero. -/
theorem continuumExpDominance_zero (a K m δ t₀ : ℝ)
    (ha : 0 ≤ a) (hK : 0 ≤ K) (hδ : δ < m)
    (h : ∀ t : ℝ, t₀ ≤ t → 0 ≤ t →
      a * Real.exp (-δ*t) ≤ K * Real.exp (-m*t)) : a = 0 := by
  by_contra hn
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hn)
  let c := a * (m - δ)
  have hc : 0 < c := mul_pos ha' (sub_pos.mpr hδ)
  let t := max t₀ 0 + K / c + 1
  have hd := div_nonneg hK hc.le
  have ht₀ : t₀ ≤ t := by
    dsimp only [t]
    linarith only [le_max_left t₀ 0, hd]
  have ht : 0 ≤ t := by
    dsimp only [t]
    linarith only [le_max_right t₀ 0, hd]
  have htc : K < c * t := by
    have heq : c * (K/c) = K := by
      field_simp [hc.ne'] <;> ring
    calc
      K = c * (K/c) := heq.symm
      _ < c*t := mul_lt_mul_of_pos_left (by
        dsimp only [t]
        linarith only [le_max_right t₀ 0]) hc
  have hxy : Real.exp (-δ*t) * Real.exp (m*t) =
      Real.exp ((m-δ)*t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hyz : Real.exp (-m*t) * Real.exp (m*t) = 1 := by
    rw [← Real.exp_add, show -m*t+m*t=0 by ring, Real.exp_zero]
  have hB := mul_le_mul_of_nonneg_right (h t ht₀ ht) (Real.exp_pos (m*t)).le
  simp only [mul_assoc, hxy, hyz, mul_one] at hB
  have hL := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((m-δ)*t)) ha
  change K < a*(m-δ)*t at htc
  nlinarith only [hB, hL, htc, ha]

theorem continuumPositiveLaplace_strip_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : X → ℝ) (hE : Measurable E)
    (K m δ t₀ : ℝ) (hK : 0 ≤ K) (hδ : δ < m)
    (h : ∀ t : ℝ, t₀ ≤ t → 0 ≤ t →
      continuumPositiveLaplace μ E t ≤ K * Real.exp (-m*t)) :
    μ {x | 0 < E x ∧ E x < δ} = 0 := by
  have hz : μ.real {x | 0 < E x ∧ E x < δ} = 0 :=
    continuumExpDominance_zero _ K m δ t₀ measureReal_nonneg hK hδ
      (fun t ht₀ ht => (continuumPositiveLaplace_strip_lower μ E hE δ t ht).trans (h t ht₀ ht))
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hz

/-! ## From the actual public diagonal measures to the PVM -/

theorem continuumTime_continuous : Continuous time := by
  unfold time
  exact PiLp.continuous_apply _ _

theorem continuumProjection_apply_zero_of_measure_zero {H : HilbertSpace} (P : EnergyMomentumMeasure H)
    (s : Set Spacetime) (hs : MeasurableSet s) (v : H.carrier)
    (hμ : P.diagonal v s = 0) : P.projection s v = 0 := by
  have hinner : inner ℂ v (P.projection s v) = 0 := by
    rw [← P.diagonalIdentity hs v, measureReal_def, hμ]
    simp
  have hidem : P.projection s (P.projection s v) = P.projection s v := by
    have h := congrArg (fun A : H.Operator => A v) (P.intersection hs hs)
    simpa only [ContinuousLinearMap.comp_apply, Set.inter_self] using h
  have h := (P.projection s).adjoint_inner_right v (P.projection s v)
  rw [P.selfAdjoint hs, hidem] at h
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (h.symm.trans hinner)

theorem continuumDiagonal_zero_of_projection_zero {H : HilbertSpace}
    (P : EnergyMomentumMeasure H) (s : Set Spacetime) (hs : MeasurableSet s)
    (hp : P.projection s = 0) (v : H.carrier) : P.diagonal v s = 0 := by
  have h := P.diagonalIdentity hs v
  rw [hp, ContinuousLinearMap.zero_apply, inner_zero] at h
  have hreal : (P.diagonal v).real s = 0 := by exact_mod_cast h
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal

theorem continuumProjection_zero_of_dense_diagonal_zero {H : HilbertSpace}
    (P : EnergyMomentumMeasure H) (s : Set Spacetime) (hs : MeasurableSet s)
    (D : Set H.carrier) (hD : Dense D) (h : ∀ v ∈ D, P.diagonal v s = 0) :
    P.projection s = 0 := by
  have hclosed : IsClosed {v : H.carrier | P.projection s v = 0} :=
    isClosed_eq (P.projection s).continuous continuous_const
  have hsub : D ⊆ {v : H.carrier | P.projection s v = 0} :=
    fun v hv => continuumProjection_apply_zero_of_measure_zero P s hs v (h v hv)
  have hall := closure_minimal hsub hclosed
  rw [hD.closure_eq] at hall
  apply ContinuousLinearMap.ext
  intro v
  have hz : P.projection s v = 0 := hall (Set.mem_univ v)
  simpa only [ContinuousLinearMap.zero_apply] using hz

/-! ## Explicit lattice-to-continuum analytic identification -/

/-- This is the missing analytic realization, not a consequence assumed
of the Wightman axioms. For each vector in a dense set, a single bound K
controls all its positive-time approximants. At every physical time, the
sequence follows the same public extraction order and has cutoff and
target index tending to infinity; its ACTUAL excited transfer diagonals
converge to the positive-energy diagonal Laplace transform of that vector.
No gap or exponential rate occurs in this hypothesis. -/
def ContinuumSpectralRealization {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) : Prop :=
  ∃ D : Set T.H.carrier, Dense D ∧
    ∀ v ∈ D, ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, 0 ≤ t → ∀ N₀ : ℕ,
        ∃ (cutoff target steps : ℕ → ℕ) (sample : ℕ → ℝ),
          (∀ k, N₀ ≤ cutoff k) ∧
          Tendsto cutoff atTop atTop ∧ Tendsto target atTop atTop ∧
          Tendsto (fun k => (steps k : ℝ) * C.mesh (cutoff k)) atTop (𝓝 t) ∧
          Tendsto sample atTop (𝓝 (continuumPositiveLaplace
            (T.theory.energyMomentum.diagonal v) time t)) ∧
          ∀ k, WilsonExcitedDiagonalSample C (cutoff k) (order (target k))
            (steps k) K (sample k)

/-- Pass the already verified uniform physical spectral bound through the
assumed actual diagonal realization. The rate is independent of the
continuum vector, time, and approximating sequences. -/
theorem continuumLaplace_decay_of_oneScale {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k))
    (hR : ContinuumSpectralRealization T order) :
    ∃ m : ℝ, 0 < m ∧ ∃ D : Set T.H.carrier, Dense D ∧
      ∀ v ∈ D, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
        continuumPositiveLaplace (T.theory.energyMomentum.diagonal v) time t ≤
          K * Real.exp (-m*t) := by
  obtain ⟨m,hm,N₀,hD⟩ := wilsonDefect_uniformPhysicalThreshold_of_oneScale C order hH hβ
  obtain ⟨D,hDense,hR⟩ := hR
  refine ⟨m,hm,D,hDense,?_⟩
  intro v hv
  obtain ⟨K,hK,hv⟩ := hR v hv
  refine ⟨K,hK,?_⟩
  intro t ht
  obtain ⟨cutoff,target,steps,S,hN,_,_,htime,hS,hsample⟩ := hv t ht N₀
  have hBound (k : ℕ) :
      S k ≤ K * Real.exp (-m * ((steps k : ℝ) * C.mesh (cutoff k))) := by
    obtain ⟨hb,hd⟩ := hD (cutoff k) (hN k) (target k)
    exact wilsonExcitedDiagonalSample_le C (cutoff k) (order (target k))
      (steps k) K (S k) m hb hd (hsample k)
  have hc : Continuous (fun u : ℝ => K * Real.exp (-m*u)) := by fun_prop
  have hct : Tendsto (fun u : ℝ => K * Real.exp (-m*u))
      (𝓝 t) (𝓝 (K * Real.exp (-m*t))) := hc.continuousAt
  have hlim : Tendsto (fun k => K * Real.exp (-m * ((steps k : ℝ) * C.mesh (cutoff k))))
      atTop (𝓝 (K * Real.exp (-m*t))) := hct.comp htime
  exact le_of_tendsto_of_tendsto' hS hlim hBound

/-- A common positive rate on a dense set implies the exact public
energy-gap predicate, with threshold m/2. -/
theorem continuumEnergyGap_of_denseLaplace {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (m : ℝ) (hm : 0 < m)
    (D : Set H.carrier) (hD : Dense D)
    (hdecay : ∀ v ∈ D, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      continuumPositiveLaplace (W.energyMomentum.diagonal v) time t ≤
        K * Real.exp (-m*t)) : W.HasEnergyGap := by
  refine ⟨m/2, by linarith, ?_⟩
  have htime := continuumTime_continuous.measurable
  have hs : MeasurableSet {p : Spacetime | 0 < time p ∧ time p < m/2} :=
    (measurableSet_lt measurable_const htime).inter (measurableSet_lt htime measurable_const)
  apply continuumProjection_zero_of_dense_diagonal_zero W.energyMomentum _ hs D hD
  intro v hv
  obtain ⟨K,hK,h⟩ := hdecay v hv
  exact continuumPositiveLaplace_strip_zero (W.energyMomentum.diagonal v)
    time htime K m (m/2) 0 hK (by linarith) (fun t _ ht => h t ht)

/-- Main energy-gap conclusion for the public reconstructed hierarchy. -/
theorem continuumEnergyGap_of_oneScale_realization {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k))
    (hR : ContinuumSpectralRealization T order) : T.HasEnergyGap := by
  obtain ⟨m,hm,D,hD,hdecay⟩ := continuumLaplace_decay_of_oneScale T order hH hβ hR
  exact continuumEnergyGap_of_denseLaplace T.theory m hm D hD hdecay

/-! ## Invariant mass: explicit joint covariance and geometric cover -/

def ContinuumJointNullCovariance {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) : Prop :=
  ∀ (Λ : ProperLorentz) (s : Set Spacetime), MeasurableSet s →
    W.energyMomentum.projection s = 0 →
    W.energyMomentum.projection ((fun p : Spacetime => Λ.val.val p) ⁻¹' s) = 0

/-- Countably many proper Lorentz transformations suffice to bring each
nonzero future momentum of invariant square less than δ² into the
positive-energy strip (0,δ). Includes lightlike momenta. -/
def ContinuumLowMassBoostCover (δ : ℝ) : Prop :=
  ∃ Λ : ℕ → ProperLorentz, ∀ p : Spacetime, p ∈ forwardCone →
    0 < time p → minkowskiSquare p < δ^2 →
      ∃ n : ℕ, 0 < time ((Λ n).val.val p) ∧ time ((Λ n).val.val p) < δ

theorem continuumSpatial_continuous : Continuous spatial := by
  unfold spatial
  first
  | fun_prop
  | exact (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
      (continuous_pi fun i => PiLp.continuous_apply 2 i.castSucc)

theorem continuumMassGap_of_energyGap {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hW : W.W0) (hEnergy : W.HasEnergyGap)
    (hCov : ContinuumJointNullCovariance W)
    (hCover : ∀ δ : ℝ, 0 < δ → ContinuumLowMassBoostCover δ) : W.HasMassGap := by
  obtain ⟨δ,hδ,hstrip⟩ := hEnergy
  obtain ⟨Λ,hΛ⟩ := hCover δ hδ
  let S : Set Spacetime := {p | 0 < time p ∧ time p < δ}
  let B : Set Spacetime := {p | 0 < time p ∧ minkowskiSquare p < δ^2}
  let U : ℕ → Set Spacetime := fun n => (fun p : Spacetime => (Λ n).val.val p) ⁻¹' S
  have ht := continuumTime_continuous
  have hs := continuumSpatial_continuous
  have hSq : Continuous minkowskiSquare := (ht.pow 2).sub (hs.norm.pow 2)
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt hSq.measurable measurable_const)
  have hF : MeasurableSet forwardCone := (isClosed_le hs.norm ht).measurableSet
  have hU (n : ℕ) : MeasurableSet (U n) :=
    hS.preimage (Λ n).val.val.continuous.measurable
  have hNull (n : ℕ) : W.energyMomentum.projection (U n) = 0 :=
    hCov (Λ n) S hS hstrip
  have hIncl : B ⊆ forwardConeᶜ ∪ ⋃ n, U n := by
    intro p hp
    by_cases hf : p ∈ forwardCone
    · apply Or.inr
      obtain ⟨n,hn⟩ := hΛ p hf hp.1 hp.2
      exact Set.mem_iUnion.mpr ⟨n,hn⟩
    · exact Or.inl hf
  refine ⟨δ,hδ,?_⟩
  apply continuumProjection_zero_of_dense_diagonal_zero W.energyMomentum B hB Set.univ dense_univ
  intro v _
  let μ := W.energyMomentum.diagonal v
  have hOff : μ forwardConeᶜ = 0 :=
    continuumDiagonal_zero_of_projection_zero W.energyMomentum _ hF.compl hW.positiveEnergy v
  have hEach (n : ℕ) : μ (U n) = 0 :=
    continuumDiagonal_zero_of_projection_zero W.energyMomentum _ (hU n) (hNull n) v
  have hAll : μ (⋃ n, U n) = 0 := by
    apply measure_iUnion_null
    exact hEach
  have hZero : μ (forwardConeᶜ ∪ ⋃ n, U n) = 0 :=
    measure_union_null hOff hAll
  exact le_antisymm ((measure_mono hIncl).trans_eq hZero) (zero_le _)

/-- Conditional continuum invariant mass gap for the SAME public theory.
The seed, realization, covariance and cover remain explicit hypotheses. -/
theorem continuumMassGap_of_oneScale_realization {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) (hP : T.Properties order)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k))
    (hR : ContinuumSpectralRealization T order)
    (hCov : ContinuumJointNullCovariance T.theory)
    (hCover : ∀ δ : ℝ, 0 < δ → ContinuumLowMassBoostCover δ) : T.HasMassGap :=
  continuumMassGap_of_energyGap T.theory hP.reconstruction.axioms.w0
    (continuumEnergyGap_of_oneScale_realization T order hH hβ hR) hCov hCover

end YangMills

#print axioms YangMills.WilsonExcitedDiagonalSample
#print axioms YangMills.wilsonExcitedDiagonalSample_le
#print axioms YangMills.continuumPositiveLaplace
#print axioms YangMills.continuumPositiveLaplace_integrable
#print axioms YangMills.continuumPositiveLaplace_strip_lower
#print axioms YangMills.continuumExpDominance_zero
#print axioms YangMills.continuumPositiveLaplace_strip_zero
#print axioms YangMills.continuumTime_continuous
#print axioms YangMills.continuumProjection_apply_zero_of_measure_zero
#print axioms YangMills.continuumDiagonal_zero_of_projection_zero
#print axioms YangMills.continuumProjection_zero_of_dense_diagonal_zero
#print axioms YangMills.ContinuumSpectralRealization
#print axioms YangMills.continuumLaplace_decay_of_oneScale
#print axioms YangMills.continuumEnergyGap_of_denseLaplace
#print axioms YangMills.continuumEnergyGap_of_oneScale_realization
#print axioms YangMills.ContinuumJointNullCovariance
#print axioms YangMills.ContinuumLowMassBoostCover
#print axioms YangMills.continuumSpatial_continuous
#print axioms YangMills.continuumMassGap_of_energyGap
#print axioms YangMills.continuumMassGap_of_oneScale_realization
