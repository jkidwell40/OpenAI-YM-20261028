import WilsonContinuumIntegerLimit
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Stage 9AG — Remove smearing from the integer-time mixed inequality

Verified baseline: 8f17564b3df3b7ad7a559498d5fd216a2af3bd0b
(845 standard-only axiom reports).

Use positive normalized bumps in the ORIGINAL separated test space.
The exact joint placement preserves Euclidean volume, including reflection,
regrouping and time translation. The product weights therefore integrate
to one. Off-diagonal smoothness is already part of Hierarchy.Properties.
Take the shrinking-support limit for the same finite palette at all
three integer delays in Stage 9AF.

The endpoint is the integer-time inequality for arbitrary positive-time
point palettes, conditional on the SAME seed. It does not assume a new
localization, spectral identification, or UV estimate. It does not yet
identify those palettes with every native OS Voice, or prove the seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization

open Filter Set MeasureTheory Function
open scoped Topology BigOperators Classical ComplexConjugate InnerProductSpace ContDiff
variable {g : GaugeGroup}

/-- Exact preservation of the Euclidean inner product by time reflection. -/
theorem jointTimeMirror_inner (x y : Spacetime) :
    inner ℝ (jointTimeMirror x) (jointTimeMirror y) = inner ℝ x y := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = timeAxis
  · simp [jointTimeMirror_coord, hi]
  · simp [jointTimeMirror_coord, hi]

/-- Reflect and concatenate, with the L2 norm on the input product. -/
def jointPushLinear (a b : ℕ) :
    WithLp 2 (Points a × Points b) ≃ₗ[ℝ] Points (a+b) where
  toFun z := jointPush 0 z.ofLp.1 z.ofLp.2
  invFun z := WithLp.toLp 2 (jointLeft a b z, jointRight a b 0 z)
  left_inv z := by
    change WithLp.toLp 2 (jointLeft a b (jointPush 0 z.ofLp.1 z.ofLp.2),
      jointRight a b 0 (jointPush 0 z.ofLp.1 z.ofLp.2)) = z
    rw [jointPush_left, jointPush_right]
  right_inv z := jointPush_inverse 0 z
  map_add' x y := by
    apply PiLp.ext
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [jointPush, YM.points, map_add]
    · intro j
      simp [jointPush, jointTimeShift, YM.points]
  map_smul' c x := by
    apply PiLp.ext
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [jointPush, YM.points, map_smul]
    · intro j
      simp [jointPush, jointTimeShift, YM.points]

def jointPushIsometry (a b : ℕ) :
    WithLp 2 (Points a × Points b) ≃ₗᵢ[ℝ] Points (a+b) :=
  (jointPushLinear a b).isometryOfInner (by
    intro x y
    change inner ℝ (jointPush 0 x.ofLp.1 x.ofLp.2)
      (jointPush 0 y.ofLp.1 y.ofLp.2) = inner ℝ x y
    rw [PiLp.inner_apply (jointPush 0 x.ofLp.1 x.ofLp.2) (jointPush 0 y.ofLp.1 y.ofLp.2),
      WithLp.prod_inner_apply, PiLp.inner_apply x.ofLp.1 y.ofLp.1,
      PiLp.inner_apply x.ofLp.2 y.ofLp.2, Fin.sum_univ_add]
    simp [jointPush, YM.points, jointTimeShift, jointTimeMirror_inner])

/-- The precise measure on the joined configuration is ordinary volume,
not a multiple of it. This is needed even for arity zero. -/
theorem jointPush_volume (a b : ℕ) (q : ℝ) :
    MeasurePreserving (fun z : Points a × Points b => jointPush q z.1 z.2)
      volume volume := by
  let J := jointPushIsometry a b
  let d : Points (a+b) := jointPush q (0 : Points a) (0 : Points b)
  have h0 : MeasurePreserving (fun z : Points a × Points b =>
      J (WithLp.toLp 2 z)) volume volume :=
    J.measurePreserving.comp (WithLp.volume_preserving_toLp (Points a) (Points b))
  have hshift : MeasurePreserving (fun z : Points (a+b) => z + d)
      volume volume := measurePreserving_add_right volume d
  have h := hshift.comp h0
  have he : (fun z : Points a × Points b => jointPush q z.1 z.2) =
      (fun z : Points a × Points b => J (WithLp.toLp 2 z) + d) := by
    funext z
    apply PiLp.ext
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change (jointPush q z.1 z.2) (Fin.castAdd b j) =
        (jointPush 0 z.1 z.2 + d) (Fin.castAdd b j)
      simp [d, jointPush, YM.points]
    · intro j
      change (jointPush q z.1 z.2) (Fin.natAdd a j) =
        (jointPush 0 z.1 z.2 + d) (Fin.natAdd a j)
      simp [d, jointPush, jointTimeShift, YM.points]
  rw [he]
  exact h

/-- A future separated point configuration admits real nonnegative,
unit-mass smooth tests with topological support in every desired
neighborhood. No restriction to generic coordinates is necessary. -/
theorem nativeFutureBump_exists {n : ℕ} (x : Points n)
    (hx : Function.Injective x.ofLp) (hp : ∀ i, 0 < x i YM.timeAxis)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : WilsonFamily.SeparatedTest n,
      (∀ z, f z = ((f z).re : ℂ)) ∧ (∀ z, 0 ≤ (f z).re) ∧
      (∫ z, (f z).re) = 1 ∧
      (∀ z, z ∈ tsupport f → dist z x < ε) ∧
      (∀ z, z ∈ tsupport f → ∀ i, 0 < z i YM.timeAxis) := by
  let P : Set (Points n) := {z | ∀ i, 0 < z i YM.timeAxis}
  have hP : IsOpen P := by
    have he : P = ⋂ i : Fin n, {z : Points n | 0 < z i YM.timeAxis} := by
      ext z
      simp [P]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ YM.timeAxis).comp
      (PiLp.continuous_apply 2 _ i))
  let U : Set (Points n) := (WilsonFamily.separated n : Set (Points n)) ∩ P ∩ Metric.ball x ε
  have hU : IsOpen U := ((WilsonFamily.separated n).isOpen.inter hP).inter Metric.isOpen_ball
  have hxU : x ∈ U := ⟨⟨hx,hp⟩,Metric.mem_ball_self hε⟩
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  let B : ContDiffBump x :=
    { rIn := δ/4
      rOut := δ/2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let w : Points n → ℂ := fun z => (B.normed volume z : ℂ)
  have hw : Function.support w = Function.support (B.normed volume) := by
    ext z
    simp [w, Function.mem_support]
  have hs : tsupport w = tsupport (B.normed volume) := by
    change closure (Function.support w) = closure (Function.support (B.normed volume))
    rw [hw]
  have hBU : tsupport w ⊆ U := by
    rw [hs, B.tsupport_normed_eq]
    intro z hz
    apply hsub
    have hz' := Metric.mem_closedBall.mp hz
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hz' (by change δ/2 < δ; linarith))
  have hc : ContDiff ℝ ∞ w := by
    have h : ContDiff ℝ ∞ (fun z : ℝ => (z : ℂ)) := by
      first | fun_prop | exact Complex.ofRealCLM.contDiff
    exact h.comp B.contDiff_normed
  have hk : HasCompactSupport w := by
    change IsCompact (tsupport w)
    rw [hs]
    exact B.hasCompactSupport_normed
  let f : WilsonFamily.SeparatedTest n := ⟨w,hc,hk,fun z hz => (hBU hz).1.1⟩
  refine ⟨f,?_,?_,?_,?_,?_⟩
  · intro z
    change (B.normed volume z : ℂ) = ((B.normed volume z : ℂ).re : ℂ)
    rw [Complex.ofReal_re]
  · intro z
    change 0 ≤ (B.normed volume z : ℂ).re
    simpa using B.nonneg_normed (μ := volume) z
  · change (∫ z, (B.normed volume z : ℂ).re) = 1
    simpa only [Complex.ofReal_re] using B.integral_normed (μ := volume)
  · intro z hz
    exact Metric.mem_ball.mp (hBU hz).2
  · intro z hz
    exact (hBU hz).1.2

/-- Joint test weight is real, nonnegative, and normalized exactly.
This is the normalization of the two independent bumps, not a
normalization involving the correlation function. -/
theorem jointSeparatedTest_unitMass {a b : ℕ}
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (fr : ∀ z, f z = ((f z).re : ℂ)) (hr : ∀ z, h z = ((h z).re : ℂ))
    (fn : ∀ z, 0 ≤ (f z).re) (hn : ∀ z, 0 ≤ (h z).re)
    (fi : (∫ z, (f z).re) = 1) (hi : (∫ z, (h z).re) = 1) :
    let j := jointSeparatedTest f h q hq hf hh
    (∀ z, j z = ((j z).re : ℂ)) ∧ (∀ z, 0 ≤ (j z).re) ∧
      (∫ z, (j z).re) = 1 := by
  let j := jointSeparatedTest f h q hq hf hh
  have he (z : Points (a+b)) : j z =
      (((f (jointLeft a b z)).re * (h (jointRight a b q z)).re : ℝ) : ℂ) := by
    simp only [j, jointSeparatedTest_apply]
    conv_lhs =>
      rw [fr (jointLeft a b z), hr (jointRight a b q z)]
    simp
  have hj (z : Points (a+b)) : (j z).re =
      (f (jointLeft a b z)).re * (h (jointRight a b q z)).re := by
    rw [he, Complex.ofReal_re]
  refine ⟨fun z => by rw [hj,he], fun z => by rw [hj]; exact mul_nonneg (fn _) (hn _), ?_⟩
  have hc : Continuous (fun z : Points (a+b) => (j z).re) :=
    Complex.continuous_re.comp j.contDiff.continuous
  have hp := jointPush_volume a b q
  have hmap :
      (∫ z : Points a × Points b, (j (jointPush q z.1 z.2)).re) =
        ∫ z : Points (a+b), (j z).re := by
    calc
      _ = ∫ z, (j z).re ∂Measure.map (fun z : Points a × Points b =>
          jointPush q z.1 z.2) volume :=
        (integral_map hp.measurable.aemeasurable hc.aestronglyMeasurable).symm
      _ = _ := by rw [hp.map_eq]
  rw [← hmap]
  have hprod : (fun z : Points a × Points b => (j (jointPush q z.1 z.2)).re) =
      (fun z : Points a × Points b => (f z.1).re * (h z.2).re) := by
    funext z
    rw [hj, jointPush_left, jointPush_right]
  rw [hprod]
  change (∫ z : Points a × Points b, (f z.1).re * (h z.2).re
    ∂((volume : Measure (Points a)).prod (volume : Measure (Points b)))) = 1
  calc
    _ = (∫ x : Points a, (f x).re) * (∫ y : Points b, (h y).re) :=
      integral_prod_mul (μ := (volume : Measure (Points a)))
        (ν := (volume : Measure (Points b)))
        (fun x : Points a => (f x).re) (fun y : Points b => (h y).re)
    _ = 1 := by rw [fi,hi,mul_one]

/-- Integrating a continuous-at-the-support correlation against a
positive unit-mass compactly supported test differs from the point
value by at most its oscillation on the support. -/
theorem normalizedTest_error {n : ℕ} (f : WilsonFamily.SeparatedTest n)
    (R : Points n → ℂ) (z₀ : Points n) (ε : ℝ)
    (hc : ContinuousOn R (WilsonFamily.separated n))
    (hr : ∀ z, f z = ((f z).re : ℂ)) (hn : ∀ z, 0 ≤ (f z).re)
    (hi : (∫ z, (f z).re) = 1)
    (hnear : ∀ z, f z ≠ 0 → ‖R z - R z₀‖ ≤ ε) :
    ‖(∫ z, f z * R z) - R z₀‖ ≤ ε := by
  let W : Points n → ℂ := fun z => f z * R z
  let H : Points n → ℂ := fun z => f z * R z₀
  have hW : Continuous W := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ WilsonFamily.separated n
    · exact f.contDiff.continuous.continuousAt.mul
        ((hc z hz).continuousAt ((WilsonFamily.separated n).isOpen.mem_nhds hz))
    · have hnot : z ∉ tsupport f := fun h => hz (f.tsupport_subset h)
      have hzero : ∀ᶠ y in 𝓝 z, f y = 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
        exact notMem_support.mp (fun h => hy (subset_closure h))
      have hw : W =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hzero] with y hy
        simp [W,hy]
      exact continuousAt_const.congr hw.symm
  have hK : HasCompactSupport W := f.hasCompactSupport.mono (by
    intro z hz
    change f z * R z ≠ 0 at hz
    exact fun he => hz (by simp [he]))
  have hWi : Integrable W (volume : Measure (Points n)) :=
    hW.integrable_of_hasCompactSupport (μ := volume) hK
  have hfi : Integrable (fun z : Points n => f z) (volume : Measure (Points n)) :=
    f.contDiff.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport
  have hHi : Integrable H := hfi.mul_const _
  have hfint : (∫ z, f z) = (1 : ℂ) := by
    calc
      _ = ∫ z, ((f z).re : ℂ) := congrArg (fun k : Points n → ℂ => ∫ z, k z) (funext hr)
      _ = Complex.ofReal (∫ z : Points n, (f z).re) := by
        first
        | exact integral_complex_ofReal (μ := volume) (f := fun z : Points n => (f z).re)
        | exact integral_ofReal (μ := volume) (f := fun z : Points n => (f z).re)
      _ = 1 := by rw [hi] <;> norm_num
  have hHint : (∫ z, H z) = R z₀ := by
    unfold H
    rw [integral_mul_const,hfint,one_mul]
  have hRei : Integrable (fun z => (f z).re) :=
    (Complex.continuous_re.comp f.contDiff.continuous).integrable_of_hasCompactSupport
      (μ := volume) (f.hasCompactSupport.mono (by
        intro z hz
        exact fun he => hz (by simp [he])))
  change ‖(∫ z, W z) - R z₀‖ ≤ ε
  rw [← hHint, ← integral_sub hWi hHi]
  calc
    _ ≤ ∫ z, ‖W z - H z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (f z).re * ε := by
      apply integral_mono (hWi.sub hHi).norm (hRei.mul_const ε)
      intro z
      by_cases hzero : f z = 0
      · simp [W,H,hzero]
      · change ‖f z * R z - f z * R z₀‖ ≤ _
        have hnorm : ‖f z‖ = (f z).re := by
          calc
            _ = ‖((f z).re : ℂ)‖ := congrArg norm (hr z)
            _ = _ := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hn z)]
        rw [← mul_sub, norm_mul, hnorm]
        exact mul_le_mul_of_nonneg_left (hnear z hzero) (hn z)
    _ = ε := by rw [integral_mul_const,hi,one_mul]

/-- The exact point readout for the ORIGINAL hierarchy, with the
same reflection of native labels as in the verified lattice marks. -/
def nativeIntegerPointLimit (C : YM.Family g.core)
    (T : Hierarchy (wilsonFamily C)) {m : ℕ} (r : Fin m → ℕ)
    (v : ∀ j, Fin (r j) → C.book.Token) (x : ∀ j, Points (r j))
    (c : Fin m → ℂ) (q : ℕ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, (conj (c i)*c j) *
    T.correlation none (T.project ∘ Fin.addCases
      (fun k => C.book.reflectedToken YM.timeAxis (v i k)) (v j))
      (jointPush (q:ℝ) (x i) (x j))).re

/-- Choose one common shrinking sequence of palettes, valid for every
fixed integer delay. The same tests occur in all three limits. -/
theorem nativeIntegerSmear_tendsto_points (C : YM.Family g.core)
    (T : Hierarchy (wilsonFamily C)) (hT : T.Reconstructed)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (x : ∀ j, Points (r j)) (c : Fin m → ℂ)
    (hx : ∀ j, Function.Injective (x j).ofLp)
    (hp : ∀ j i, 0 < x j i YM.timeAxis) :
    ∃ (test : ℕ → ∀ j, WilsonFamily.SeparatedTest (r j))
      (hpos : ∀ l j (z : Points (r j)), z ∈ tsupport (test l j) →
        ∀ i, 0 < z i YM.timeAxis),
      ∀ q : ℕ, Tendsto (fun l => nativeIntegerSmearLimit C T r v (test l) c (hpos l) q)
        atTop (𝓝 (nativeIntegerPointLimit C T r v x c q)) := by
  choose test hr hn hi hs hpos using fun (l : ℕ) (j : Fin m) =>
    nativeFutureBump_exists (x j) (hx j) (hp j) (1/((l:ℝ)+1)) (by positivity)
  refine ⟨test,hpos,?_⟩
  intro q
  have hpair (i j : Fin m) :
      Tendsto (fun l => (nativeIntegerJointSmear C (v i) (v j) (test l i) (test l j)
        (hpos l i) (hpos l j) q).mixedLimit T) atTop
        (𝓝 (T.correlation none (T.project ∘ Fin.addCases
          (fun k => C.book.reflectedToken YM.timeAxis (v i k)) (v j))
          (jointPush (q:ℝ) (x i) (x j)))) := by
    let R := T.correlation none (T.project ∘ Fin.addCases
      (fun k => C.book.reflectedToken YM.timeAxis (v i k)) (v j))
    let z₀ := jointPush (q:ℝ) (x i) (x j)
    have hz₀ : z₀ ∈ WilsonFamily.separated (r i+r j) :=
      jointPush_separated (q:ℝ) (by positivity) (x i) (x j) (hx i) (hx j) (hp i) (hp j)
    have hc : ContinuousOn R (WilsonFamily.separated (r i+r j)) :=
      (hT.smooth none _).continuousOn
    have hc₀ : ContinuousAt R z₀ :=
      (hc z₀ hz₀).continuousAt ((WilsonFamily.separated (r i+r j)).isOpen.mem_nhds hz₀)
    have hcJ : ContinuousAt (fun p : Points (r i) × Points (r j) =>
        R (jointPush (q:ℝ) p.1 p.2)) (x i,x j) :=
      by
        let J : Points (r i) × Points (r j) → Points (r i+r j) :=
          fun p => jointPush (q:ℝ) p.1 p.2
        have hJ : ContinuousAt J (x i,x j) :=
          (jointPush_continuous (r i) (r j) (q:ℝ)).continuousAt
        have hR : ContinuousAt R (J (x i,x j)) := hc₀
        change ContinuousAt (R ∘ J) (x i,x j)
        exact hR.tendsto.comp hJ.tendsto
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hcJ (ε/2) (by positivity)
    have hsmall : ∀ᶠ l : ℕ in atTop, 1/((l:ℝ)+1) < δ := by
      filter_upwards [Metric.tendsto_nhds.1 wilsonReciprocalTolerance_tendsto_zero δ hδ] with l hl
      change dist (1 / ((l:ℝ)+1)) 0 < δ at hl
      have hlo : 0 ≤ 1 / ((l:ℝ)+1) := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hlo] at hl
      exact hl
    filter_upwards [hsmall] with l hl
    let f := jointSeparatedTest (test l i) (test l j) (q:ℝ) (by positivity)
      (hpos l i) (hpos l j)
    obtain ⟨hfr,hfn,hfi⟩ := jointSeparatedTest_unitMass (test l i) (test l j) (q:ℝ)
      (by positivity) (hpos l i) (hpos l j) (hr l i) (hr l j)
      (hn l i) (hn l j) (hi l i) (hi l j)
    have hnear (z : Points (r i+r j)) (hz : f z ≠ 0) : ‖R z - R z₀‖ ≤ ε/2 := by
      have hleft : test l i (jointLeft (r i) (r j) z) ≠ 0 := by
        intro he
        apply hz
        simp [f,jointSeparatedTest_apply,he]
      have hright : test l j (jointRight (r i) (r j) (q:ℝ) z) ≠ 0 := by
        intro he
        apply hz
        simp [f,jointSeparatedTest_apply,he]
      let p := (jointLeft (r i) (r j) z, jointRight (r i) (r j) (q:ℝ) z)
      have hdist : dist p (x i,x j) < δ := by
        rw [Prod.dist_eq]
        have h1 := lt_trans (hs l i _ (subset_closure hleft)) hl
        have h2 := lt_trans (hs l j _ (subset_closure hright)) hl
        first | exact max_lt h1 h2 | exact max_lt_iff.mpr ⟨h1,h2⟩
      have h := hclose hdist
      change dist (R (jointPush (q:ℝ) (jointLeft (r i) (r j) z)
        (jointRight (r i) (r j) (q:ℝ) z))) (R z₀) < ε/2 at h
      rw [jointPush_inverse] at h
      exact le_of_lt (by simpa only [dist_eq_norm] using h)
    have hbound := normalizedTest_error f R z₀ (ε/2) hc hfr hfn hfi hnear
    change dist (∫ z, f z * R z) (R z₀) < ε
    rw [dist_eq_norm]
    exact hbound.trans_lt (by linarith)
  let B (l : ℕ) (i j : Fin m) :=
    (nativeIntegerJointSmear C (v i) (v j) (test l i) (test l j)
      (hpos l i) (hpos l j) q).mixedLimit T
  let A (i j : Fin m) :=
    T.correlation none (T.project ∘ Fin.addCases
      (fun k => C.book.reflectedToken YM.timeAxis (v i k)) (v j))
      (jointPush (q:ℝ) (x i) (x j))
  have hmat : Tendsto B atTop (𝓝 A) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    exact hpair i j
  let read : (Fin m → Fin m → ℂ) → ℝ := fun Z =>
    (∑ i : Fin m, ∑ j : Fin m, (conj (c i)*c j)*Z i j).re
  have hc : Continuous read := by
    unfold read
    apply Complex.continuous_re.comp
    have hh (i j : Fin m) : Continuous (fun Z : Fin m → Fin m → ℂ => Z i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (hh i j)))
  exact hc.continuousAt.tendsto.comp hmat

/-- Stage 9AF now implies the same estimate for all finite future point
palettes on the same original hierarchy. There is no residual smearing
or bump premise; the rate is independent of the chosen palette. -/
theorem nativeIntegerPoint_decay_of_seed (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C)
    (T : Hierarchy (wilsonFamily C)) (order : ℕ → ℕ)
    (hOrder : StrictMono order) (hP : T.Properties order)
    (hSeed : WilsonDyadicSmallDefect (wilsonFamily C) order) :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ (m : ℕ) (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
        (x : ∀ j, Points (r j)) (c : Fin m → ℂ),
      (∀ j, Function.Injective (x j).ofLp) →
      (∀ j i, 0 < x j i YM.timeAxis) → ∀ t u : ℕ,
      nativeIntegerPointLimit C T r v x c (1+t) -
        nativeIntegerPointLimit C T r v x c (1+t+u) ≤
        nativeIntegerPointLimit C T r v x c 1 * Real.exp (-rate*(t:ℝ)) := by
  obtain ⟨rate,hr,hdec⟩ :=
    nativeIntegerSmear_decay_of_seed C hMade hReg hBounds T order hOrder hP hSeed
  refine ⟨rate,hr,?_⟩
  intro m r v x c hx hp t u
  obtain ⟨test,hpos,hlim⟩ :=
    nativeIntegerSmear_tendsto_points C T hP.reconstruction r v x c hx hp
  exact le_of_tendsto_of_tendsto' ((hlim (1+t)).sub (hlim (1+t+u)))
    ((hlim 1).mul tendsto_const_nhds)
    (fun l => hdec m r v (test l) c (hpos l) t u)

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.jointTimeMirror_inner
#print axioms YangMills.WilsonNativeLocalization.jointPushLinear
#print axioms YangMills.WilsonNativeLocalization.jointPushIsometry
#print axioms YangMills.WilsonNativeLocalization.jointPush_volume
#print axioms YangMills.WilsonNativeLocalization.nativeFutureBump_exists
#print axioms YangMills.WilsonNativeLocalization.jointSeparatedTest_unitMass
#print axioms YangMills.WilsonNativeLocalization.normalizedTest_error
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerPointLimit
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerSmear_tendsto_points
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerPoint_decay_of_seed
