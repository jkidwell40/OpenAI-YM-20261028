import WilsonContinuumPointLimit
import YM.Euclid.Pairing
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Stage 9AH — Native dense spectral identification and conditional closure

Baseline: e411eb48f975b47b978e05c27387139b87b2790d (855 audit reports).

Identify the Stage 9AG integer-time point palettes with the original
native OS Voice. Use the actual symmetric table pairing, which includes
the reversal of reflected words, rather than assuming a new pairing.
Extend the integer estimate by positivity of the phase spectral
difference kernels (floor the delay, ceil the increment). Finally
apply the verified Stage 9T phase-to-mass-gap theorem.

The last statement repeats the actual Stage 9R funded extraction to
retain its Final witness, so the quantitative defect is for precisely
the same family, base and extracted order. No new continuum-realization
premise is introduced. The uniform weak-coupling seed itself is NOT
proved. All declarations in this candidate require CI verification.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization

open YM YM.Spec YM.OS YM.Word YM.Analysis YM.Boundary YM.Next.BOUNDARY
open YM.Nonperturbative YM.OPE.Orbits WilsonSmearSpectrum
open Function Set MeasureTheory Filter
open scoped Topology NNReal BigOperators Classical ComplexConjugate InnerProductSpace

variable {g : GaugeGroup}

/-- The joint test uses exactly the native signed time reflection. -/
theorem jointTimeMirror_eq_ride (x : Spacetime) :
    jointTimeMirror x = YM.Table.Pairing.ride YM.timeAxis x := by
  apply PiLp.ext
  intro i
  have haxis : YangMills.timeAxis = YM.timeAxis := rfl
  by_cases hi : i = YM.timeAxis
  · simp [jointTimeMirror_coord, haxis, YM.Table.Pairing.ride, hi]
  · simp [jointTimeMirror_coord, haxis, YM.Table.Pairing.ride, hi]

/-- Translation at the original point-word coordinates is literal. -/
theorem realize_translate {G : YM.Gauge} {L : YM.Register G} {n : ℕ}
    (v : Fin n → L.Token) (x : Points n) (d : Spacetime) :
    Word.carry (Word.realize v x) d =
      Word.realize v (YM.points (fun i => x i + d)) := by
  unfold Word.carry Word.realize
  rw [List.map_ofFn] <;> rfl

/-- Exact coordination of the reflected and translated point tuple. -/
theorem jointPush_eq_closedUp {n m : ℕ} (x : Points n) (y : Points m) (q : ℝ) :
    jointPush q x y = YM.Table.Pairing.closedUp YM.timeAxis x
      (YM.points (fun i => y i + jointTimeShift q)) := by
  apply PiLp.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [YM.Table.Pairing.enter]
    simpa [jointPush, YM.points] using jointTimeMirror_eq_ride (x j)
  · intro j
    rw [YM.Table.Pairing.leave] <;> simp [jointPush, YM.points]

/-- The two encodings of the reflected label list agree, also for empty words. -/
theorem nativeJointTokens_eq_tied {G : YM.Gauge} {L : YM.Register G} {n m : ℕ}
    (v : Fin n → L.Token) (w : Fin m → L.Token) :
    Fin.addCases (fun i => L.reflectedToken YM.timeAxis (v i)) w =
      YM.Table.Pairing.tied v w YM.timeAxis := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [YM.Table.Pairing.tied, Function.comp_apply]
  · intro j
    simp [YM.Table.Pairing.tied]

section Native
variable {C : YM.Family g.core} {p : Extraction.Order} {S : YM.Table C.book}
    (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- The actual public mixed correlation of a joined point pair is
the original native OS word heat pairing. The existing displacement
theorem justifies permuting the reflected word, not dropping reversal. -/
theorem nativeWordPair_eq_heat (a b : Future C.book YM.timeAxis) (q : ℕ) :
    (hierarchy F Q).correlation none ((hierarchy F Q).project ∘
      Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (Word.tokens a.val i))
        (Word.tokens b.val))
      (jointPush (q:ℝ) (Word.positions a.val) (Word.positions b.val)) =
      wordHeat F.α.room (q:ℝ≥0) a b := by
  let x := Word.positions a.val
  let y := Word.positions b.val
  let v := Word.tokens a.val
  let w := Word.tokens b.val
  let yy : Points b.val.length := YM.points (fun i => y i + jointTimeShift (q:ℝ))
  have hx : YM.Table.Pairing.single x YM.timeAxis :=
    ⟨a.property.1, fun i => a.property.2 _ (List.get_mem ..)⟩
  have htravel : (travel b (q:ℝ≥0)).val = Word.realize w yy := by
    change Word.carry b.val ((↑(q:ℝ≥0):ℝ) • YM.basis YM.timeAxis) = _
    have hcast : (↑(q:ℝ≥0):ℝ) = (q:ℝ) := by simp
    rw [hcast]
    calc
      _ = Word.carry (Word.realize w y) (jointTimeShift (q:ℝ)) :=
        congrArg (fun z : C.book.Word => Word.carry z (jointTimeShift (q:ℝ)))
          (Word.rebuilt b.val).symm
      _ = _ := realize_translate w y (jointTimeShift (q:ℝ))
  have hyy : YM.Table.Pairing.single yy YM.timeAxis := by
    refine ⟨(Word.realized w yy).mp ?_, ?_⟩
    · rw [← htravel]
      exact (travel b (q:ℝ≥0)).property.1
    · intro i
      have hi : (yy i, w i) ∈ (travel b (q:ℝ≥0)).val := by
        rw [htravel, Word.realize]
        exact List.mem_ofFn.mpr ⟨i,rfl⟩
      exact (travel b (q:ℝ≥0)).property.2 _ hi
  have hjoin : jointPush (q:ℝ) x y =
      YM.Table.Pairing.closedUp YM.timeAxis x yy :=
    jointPush_eq_closedUp x y (q:ℝ)
  have hz : jointPush (q:ℝ) x y ∈ YM.conf (a.val.length+b.val.length) := by
    rw [hjoin]
    exact YM.Table.Pairing.spans hx hyy
  change S.useAt S (jointPush (q:ℝ) x y)
    (S.classTokens ∘ Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i)) w) = _
  rw [S.at_project S F.room.kernel.laws.toSymmetric (fun _ => le_rfl) hz]
  rw [hjoin, nativeJointTokens_eq_tied, wordHeat_eq_expect]
  change S.read (YM.Table.Pairing.closedUp YM.timeAxis x yy)
    (YM.Table.Pairing.tied v w YM.timeAxis) = S.gram YM.timeAxis a.val (travel b (q:ℝ≥0)).val
  calc
    _ = S.gram YM.timeAxis (Word.realize v x) (Word.realize w yy) :=
      (YM.Table.Pairing.displacement S F.room.kernel.laws.toSymmetric v w hx hyy).symm
    _ = _ := by rw [show Word.realize v x = a.val from Word.rebuilt a.val, ← htravel]

end Native

section Voice
variable {G : YM.Gauge} {L : YM.Register G} {S : YM.Table L}

theorem voiceHeat_sum_left {ι : Type*} (V : Chamber S YM.timeAxis) (q : ℝ≥0)
    (I : Finset ι) (a : ι → Voice L YM.timeAxis) (b : Voice L YM.timeAxis) :
    voiceHeat V q (∑ i ∈ I, a i) b = ∑ i ∈ I, voiceHeat V q (a i) b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [voiceHeat]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi, voiceHeat_add_left, ih]

theorem voiceHeat_sum_right {ι : Type*} (V : Chamber S YM.timeAxis) (q : ℝ≥0)
    (I : Finset ι) (b : Voice L YM.timeAxis) (a : ι → Voice L YM.timeAxis) :
    voiceHeat V q b (∑ i ∈ I, a i) = ∑ i ∈ I, voiceHeat V q b (a i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [voiceHeat]
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi, voiceHeat_add_right, ih]

/-- The heat pairing of the same finite polynomial has the exact
conjugate-linear coefficients of Stage 9AG. -/
theorem voiceHeat_palette (V : Chamber S YM.timeAxis) (q : ℝ≥0) {m : ℕ}
    (w : Fin m → Future L YM.timeAxis) (c : Fin m → ℂ) :
    voiceHeat V q (∑ i, Finsupp.single (w i) (c i)) (∑ i, Finsupp.single (w i) (c i)) =
      ∑ i, ∑ j, (conj (c i)*c j) * wordHeat V q (w i) (w j) := by
  rw [voiceHeat_sum_left]
  simp_rw [voiceHeat_sum_right, voiceHeat_single_single]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change conj (c i) * (c j * wordHeat V q (w i) (w j)) = _
  ring

/-- Every native Voice, not only a chosen class of smeared states,
is one finite palette. This is just enumeration of its finite support. -/
theorem voice_palette_exists (a : Voice L YM.timeAxis) :
    ∃ (m : ℕ) (w : Fin m → Future L YM.timeAxis) (c : Fin m → ℂ),
      (∑ i, Finsupp.single (w i) (c i)) = a := by
  classical
  let e := (Fintype.equivFin (↥a.support)).symm
  let w : Fin (Fintype.card (↥a.support)) → Future L YM.timeAxis := fun i => (e i).val
  refine ⟨_,w,fun i => a (w i),?_⟩
  apply Finsupp.ext
  intro z
  first
  | simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  | simp only [Finsupp.finset_sum_apply, Finsupp.single_apply]
  by_cases hz : z ∈ a.support
  · let i := e.symm ⟨z,hz⟩
    have hi : w i = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      have hne : w j ≠ z := fun h => hji (e.injective (Subtype.ext (h.trans hi.symm)))
      simp [hne, Ne.symm hne]
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  · have hz0 : a z = 0 := by
      by_contra h
      exact hz (Finsupp.mem_support_iff.mpr h)
    rw [hz0]
    apply Finset.sum_eq_zero
    intro i _
    have hne : w i ≠ z := fun h => hz (h ▸ (e i).property)
    simp [hne, Ne.symm hne]

end Voice

section Integer
variable {C : YM.Family g.core} {p : Extraction.Order} {S : YM.Table C.book}
    (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- Identification of the public point-limit polynomial with its
actual native mixed heat pairing, without a continuum-link assumption. -/
theorem nativePalette_eq_voiceHeat {m : ℕ}
    (w : Fin m → Future C.book YM.timeAxis) (c : Fin m → ℂ) (q : ℕ) :
    nativeIntegerPointLimit C (hierarchy F Q) (fun i => (w i).val.length)
      (fun i => Word.tokens (w i).val) (fun i => Word.positions (w i).val) c q =
      (voiceHeat F.α.room (q:ℝ≥0)
        (∑ i, Finsupp.single (w i) (c i)) (∑ i, Finsupp.single (w i) (c i))).re := by
  rw [voiceHeat_palette]
  unfold nativeIntegerPointLimit
  simp_rw [nativeWordPair_eq_heat F Q]

/-- A uniform rate for ALL actual native Voice polynomials at integer
times now follows from the original Wilson seed and regularity. -/
theorem nativeVoice_integerDecay_of_seed
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C) (order : ℕ → ℕ)
    (hOrder : StrictMono order) (hP : (hierarchy F Q).Properties order)
    (hSeed : WilsonDyadicSmallDefect (wilsonFamily C) order) :
    ∃ rate : ℝ, 0 < rate ∧ ∀ (a : Voice C.book YM.timeAxis) (t u : ℕ),
      mixedDifference (F := F) a (t:ℝ≥0) (u:ℝ≥0) ≤
        (voiceHeat F.α.room 1 a a).re * Real.exp (-rate*(t:ℝ)) := by
  obtain ⟨rate,hr,hdec⟩ :=
    nativeIntegerPoint_decay_of_seed C hMade hReg hBounds (hierarchy F Q) order hOrder hP hSeed
  refine ⟨rate,hr,?_⟩
  intro a t u
  obtain ⟨m,w,c,ha⟩ := voice_palette_exists a
  have hx (j : Fin m) : Function.Injective (Word.positions (w j).val).ofLp :=
    (w j).property.1
  have hp (j : Fin m) (i : Fin (w j).val.length) :
      0 < Word.positions (w j).val i YM.timeAxis :=
    (w j).property.2 _ (List.get_mem ..)
  have h := hdec m (fun j => (w j).val.length) (fun j => Word.tokens (w j).val)
    (fun j => Word.positions (w j).val) c hx hp t u
  simp only [nativePalette_eq_voiceHeat F Q, ha, Nat.cast_add, Nat.cast_one] at h
  simpa only [mixedDifference] using h

end Integer

section Spectral
variable {X : Type*} [MeasurableSpace X]

/-- Floor the first delay and ceil the second. Positivity of the actual
spectral difference kernel proves the dominating comparison. -/
theorem anchoredKernel_compare (E : X → ℝ) (s t u v : ℝ)
    (hst : s ≤ t) (hu : 0 ≤ u) (huv : u ≤ v) (x : X) :
    anchoredKernel E t u x ≤ anchoredKernel E s v x := by
  by_cases hx : x ∈ {x | 0 < E x}
  · have he : 0 < E x := hx
    have ht : Real.exp (-t*E x) ≤ Real.exp (-s*E x) :=
      Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_right hst he.le
        nlinarith only [h])
    have hv : Real.exp (-v*E x) ≤ Real.exp (-u*E x) :=
      Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_right huv he.le
        nlinarith only [h])
    have hn : 0 ≤ 1 - Real.exp (-u*E x) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) he.le))
    simp only [anchoredKernel, Set.indicator_of_mem hx]
    exact mul_le_mul ht (mul_le_mul_of_nonneg_left (sub_le_sub_left hv 1)
      (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le hn) (Real.exp_pos _).le
  · simp [anchoredKernel, Set.indicator_of_notMem hx]

theorem anchoredDifference_compare (μ : Measure X) [IsFiniteMeasure μ]
    (E : X → ℝ) (hE : Measurable E) (s t u v : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) (hu : 0 ≤ u) (huv : u ≤ v) :
    anchoredDifference μ E t u ≤ anchoredDifference μ E s v := by
  rw [anchoredDifference_eq_integral μ E hE t u (hs.trans hst) hu,
    anchoredDifference_eq_integral μ E hE s v hs (hu.trans huv)]
  exact integral_mono
    (anchoredKernel_integrable μ E hE t u (hs.trans hst) hu)
    (anchoredKernel_integrable μ E hE s v hs (hu.trans huv))
    (anchoredKernel_compare E s t u v hst hu huv)

end Spectral

section Closure
variable {C : YM.Family g.core} {p : Extraction.Order} {S : YM.Table C.book}
    (F : Final C p S)

/-- Apply the comparison phase by phase, then use the exact barycenter. -/
theorem mixedDifference_compare (a : Voice C.book YM.timeAxis) (s t u v : ℝ≥0)
    (hst : (s:ℝ) ≤ (t:ℝ)) (huv : (u:ℝ) ≤ (v:ℝ)) :
    mixedDifference (F := F) a t u ≤ mixedDifference (F := F) a s v := by
  obtain ⟨A,H⟩ := EveryPhase.all_characters F
  haveI := F.phase.phase.decomposition.normalized
  have ht := phaseDifference_barycenter A H a t u
  have hs := phaseDifference_barycenter A H a s v
  rw [← ht.2, ← hs.2]
  apply integral_mono
    (ht.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
      (HasCompactSupport.of_compactSpace _))
    (hs.1.integrable_of_hasCompactSupport (μ := F.α.space.μ)
      (HasCompactSupport.of_compactSpace _))
  intro i
  haveI := (view (A.actors i)).energyMomentum.finite (voiceState A i a)
  rw [phaseDifference_eq_anchored, phaseDifference_eq_anchored]
  exact anchoredDifference_compare _ _ continuumTime_continuous.measurable
    (s:ℝ) (t:ℝ) (u:ℝ) (v:ℝ) s.property hst u.property huv

/-- The integer estimate implies the exact all-real-time premise of
Stage 9T, at the SAME rate, with only a fixed prefactor exp(rate). -/
theorem mixedVoiceDecay_of_integer (rate : ℝ) (hr : 0 < rate)
    (h : ∀ (a : Voice C.book YM.timeAxis) (t u : ℕ),
      mixedDifference (F := F) a (t:ℝ≥0) (u:ℝ≥0) ≤
        (voiceHeat F.α.room 1 a a).re * Real.exp (-rate*(t:ℝ))) :
    MixedVoiceDecay (F := F) rate := by
  intro a u
  let B : ℝ := max (voiceHeat F.α.room 1 a a).re 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨B * Real.exp rate, mul_nonneg hB (Real.exp_pos _).le, ?_⟩
  intro t
  let n : ℕ := ⌊(t:ℝ)⌋₊
  let m : ℕ := ⌈(u:ℝ)⌉₊
  have hn : (n:ℝ) ≤ (t:ℝ) := Nat.floor_le t.property
  have hm : (u:ℝ) ≤ (m:ℝ) := Nat.le_ceil _
  have hnear : (t:ℝ) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hc := mixedDifference_compare F a (n:ℝ≥0) t u (m:ℝ≥0)
    (by simpa using hn) (by simpa using hm)
  have hexp : Real.exp (-rate*(n:ℝ)) ≤ Real.exp (rate + -rate*(t:ℝ)) :=
    Real.exp_le_exp.mpr (by
      have ht := mul_le_mul_of_nonneg_left hnear.le hr.le
      nlinarith only [ht])
  calc
    _ ≤ mixedDifference (F := F) a (n:ℝ≥0) (m:ℝ≥0) := hc
    _ ≤ (voiceHeat F.α.room 1 a a).re * Real.exp (-rate*(n:ℝ)) := h a n m
    _ ≤ B * Real.exp (-rate*(n:ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ B * Real.exp (rate + -rate*(t:ℝ)) := mul_le_mul_of_nonneg_left hexp hB
    _ = _ := by rw [Real.exp_add, mul_assoc]

/-- The native continuum spectral-realization premise is discharged
for this Final from actual public hierarchy properties and the seed. -/
theorem nativeFinalMassGap_of_seed
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C) (order : ℕ → ℕ)
    (hOrder : StrictMono order) (hP : (hierarchy F Q).Properties order)
    (hSeed : WilsonDyadicSmallDefect (wilsonFamily C) order) :
    (view F.action).HasMassGap := by
  obtain ⟨rate,hr,h⟩ := nativeVoice_integerDecay_of_seed F Q
    hMade hReg hBounds order hOrder hP hSeed
  exact finalMassGap_of_mixedDecay rate hr (mixedVoiceDecay_of_integer F rate hr h)

end Closure

/-- Compose with the ORIGINAL funded construction and its dyadic
extraction. The public theory has all the original hierarchy properties.
For each anchor, the ONLY additional premise of the implication is the
original bound 1/4096 at that physical base, uniformly over the fine
cutoffs and the extracted order. This does NOT supply that bound. -/
theorem actualFunded_hierarchy_massGap_of_seed
    (g : GaugeGroup) (hg : g.IsSimple) (b : ℝ) (hb : 0 < b) :
    let C := (Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family
    ∀ a : ℕ, ∃ (order exponent : ℕ → ℕ) (T : Hierarchy (wilsonFamily (g := g) C)),
      StrictMono order ∧ StrictMono exponent ∧
      (∀ k : ℕ, (wilsonFamily C).period (order k) =
        (wilsonFamily C).period a * (2 : ℕ+)^(exponent k)) ∧
      T.Properties order ∧
      ((∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ,
        wilsonDefect (wilsonFamily C) N (order k)
          ((wilsonFamily C).period a * (wilsonFamily C).denominator N) ≤ (1/4096 : ℝ)) →
        T.theory.HasMassGap) := by
  let R := Independent.fundedRun (GaugeGroup.coreSimple hg) hb
  let C : YM.Family g.core := R.family
  obtain ⟨M,hM⟩ := actualFundedWilson_period_formula g hg b hb
  obtain ⟨_,allOrders⟩ :=
    continuum_with_position_tests.{0,0} (GaugeGroup.coreSimple hg) hb
  -- Expose the quantified anchor after reducing the theorem's outer let.
  -- The local C is definitionally the same actual funded family.
  change ∀ a : ℕ, ∃ (order exponent : ℕ → ℕ) (T : Hierarchy (wilsonFamily (g := g) C)),
      StrictMono order ∧ StrictMono exponent ∧
      (∀ k : ℕ, (wilsonFamily C).period (order k) =
        (wilsonFamily C).period a * (2 : ℕ+)^(exponent k)) ∧
      T.Properties order ∧
      ((∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ k : ℕ,
        wilsonDefect (wilsonFamily C) N (order k)
          ((wilsonFamily C).period a * (wilsonFamily C).denominator N) ≤ (1/4096 : ℝ)) →
        T.theory.HasMassGap)
  intro a
  let p : Extraction.Order :=
    ⟨Extraction.Sequence.full,
      ⟨wilsonDyadicRequestedIndex M a, wilsonDyadicRequestedIndex_strict M a⟩⟩
  obtain ⟨q,S,F,L,Q,D,ordered,uv,core,nested,same,contacts,basis,thresholds,
      X,first,four⟩ := allOrders p
  have ope : Headline.SeparatedOPE F Q := by
    refine ⟨core.ope.coefficients, ?_, core.joint⟩
    intro I J _ _ d e x y K η c ε hK hη hc hε D'
    exact core.point x y hK hη hc hε D'
  have trace : Headline.TraceExclusions.{0,0} F :=
    ⟨core.trace.centered, core.trace.identified, core.trace.shortDistance,
      core.trace.positive, core.trace.wick,
      fun n U physical unit translations =>
        core.trace.maxwell n U ⟨physical,unit,translations⟩,
      core.trace.invariant⟩
  have hp : (hierarchy F Q).Properties (p.refine q).per :=
    ⟨wilsonLimit F Q ordered, publicReconstruction F Q L core.reconstruction,
      publicOPE F Q ope, publicTrace F Q hg trace⟩
  have hPeriod (k : ℕ) :
      (wilsonFamily C).period ((p.refine q).per k) =
        (wilsonFamily C).period a * (2 : ℕ+)^(q.per k) := by
    change (wilsonFamily C).period (wilsonDyadicRequestedIndex M a (q.per k)) =
      (wilsonFamily C).period a * (2 : ℕ+)^(q.per k)
    exact wilsonDyadicRequestedPeriod (wilsonFamily C) M a (q.per k) hM
  refine ⟨(p.refine q).per, q.per, hierarchy F Q, (p.refine q).per.monotone,
    q.per.monotone, hPeriod, hp, ?_⟩
  intro hBound
  have hSeed := wilsonDyadicSmallDefect_of_period_and_bound (wilsonFamily C)
    (p.refine q).per q.per ((wilsonFamily C).period a) hPeriod hBound
  exact nativeFinalMassGap_of_seed F Q R.makes (regular C hg R.makes)
    (actualFunded_fixedBounds g hg b hb) (p.refine q).per (p.refine q).per.monotone hp hSeed

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.jointTimeMirror_eq_ride
#print axioms YangMills.WilsonNativeLocalization.realize_translate
#print axioms YangMills.WilsonNativeLocalization.jointPush_eq_closedUp
#print axioms YangMills.WilsonNativeLocalization.nativeJointTokens_eq_tied
#print axioms YangMills.WilsonNativeLocalization.nativeWordPair_eq_heat
#print axioms YangMills.WilsonNativeLocalization.voiceHeat_sum_left
#print axioms YangMills.WilsonNativeLocalization.voiceHeat_sum_right
#print axioms YangMills.WilsonNativeLocalization.voiceHeat_palette
#print axioms YangMills.WilsonNativeLocalization.voice_palette_exists
#print axioms YangMills.WilsonNativeLocalization.nativePalette_eq_voiceHeat
#print axioms YangMills.WilsonNativeLocalization.nativeVoice_integerDecay_of_seed
#print axioms YangMills.WilsonNativeLocalization.anchoredKernel_compare
#print axioms YangMills.WilsonNativeLocalization.anchoredDifference_compare
#print axioms YangMills.WilsonNativeLocalization.mixedDifference_compare
#print axioms YangMills.WilsonNativeLocalization.mixedVoiceDecay_of_integer
#print axioms YangMills.WilsonNativeLocalization.nativeFinalMassGap_of_seed
#print axioms YangMills.WilsonNativeLocalization.actualFunded_hierarchy_massGap_of_seed
