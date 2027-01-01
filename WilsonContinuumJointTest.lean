import WilsonContinuumCenteredReadout

/-!
# Stage 9AD — Joint separated tests for centered OS pairs

Verified Stage 9AC Fix 1: 62ae7551cf44ec03042dd23678c5cb6b3aa1ebb3
(804 standard-only axiom reports).

For two fixed positive-time separated tests f,g, construct the actual
joint smooth compactly supported test on the concatenated configuration:
conjugate f evaluated at the time-reflected first slots, and g evaluated
at the last slots translated backwards by the physical delay.

This test belongs to the ORIGINAL separated test space, even when some
spatial coordinates coincide. Its support is the image of the product
of the original supports. Thus the existing ordered convergence
interface applies to this exact joint test. We also establish the
coordinate lift and exact physical concatenation at lattice points
whenever the combined configuration is in the strict fundamental cell.

The remaining work is to reindex the full two-mark sum with zero weights
at the seams, control a moving delay, and identify the result with the
dense point-word heat pairings. No seed estimate is asserted.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter Set MeasureTheory
open scoped Topology BigOperators Classical ComplexConjugate ContDiff

variable {g : GaugeGroup}

/-- Time reflection, as opposed to spatial parity. -/
def jointTimeMirror : Spacetime →L[ℝ] Spacetime := -continuumParity

theorem jointTimeMirror_coord (x : Spacetime) (i : Axis) :
    jointTimeMirror x i = if i = timeAxis then -x i else x i := by
  change -(continuumParity x i) = _
  rw [continuumParity_apply]
  split <;> simp_all

theorem jointTimeMirror_twice (x : Spacetime) :
    jointTimeMirror (jointTimeMirror x) = x := by
  apply PiLp.ext
  intro i
  by_cases hi : i = timeAxis <;> simp [jointTimeMirror_coord,hi]

/-- A physical translation in the actual time coordinate. -/
def jointTimeShift (q : ℝ) : Spacetime := q • YM.basis YM.timeAxis

theorem jointTimeShift_coord (q : ℝ) (i : Axis) :
    jointTimeShift q i = if i = timeAxis then q else 0 := by
  change q * (YM.basis YM.timeAxis i) = _
  by_cases hi : i = timeAxis <;> simp [YM.basis_eq,hi]

/-- The two coordinate projections are linear, and hence smooth
on the finite-dimensional Euclidean configuration spaces. -/
def jointLeft (a b : ℕ) : Points (a+b) →L[ℝ] Points a :=
  (show Points (a+b) →ₗ[ℝ] Points a from
    { toFun := fun z => YM.points (fun i => jointTimeMirror (z (Fin.castAdd b i)))
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        change jointTimeMirror (x (Fin.castAdd b i) + y (Fin.castAdd b i)) = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        change jointTimeMirror (c • x (Fin.castAdd b i)) = _
        rw [map_smul]
        rfl }).toContinuousLinearMap

def jointRightLinear (a b : ℕ) : Points (a+b) →L[ℝ] Points b :=
  (show Points (a+b) →ₗ[ℝ] Points b from
    { toFun := fun z => YM.points (fun i => z (Fin.natAdd a i))
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }).toContinuousLinearMap

def jointRight (a b : ℕ) (q : ℝ) (z : Points (a+b)) : Points b :=
  jointRightLinear a b z - YM.points (fun _ => jointTimeShift q)

theorem jointLeft_coord {a b : ℕ} (z : Points (a+b)) (i : Fin a) :
    jointLeft a b z i = jointTimeMirror (z (Fin.castAdd b i)) := rfl

theorem jointRight_coord {a b : ℕ} (q : ℝ) (z : Points (a+b)) (i : Fin b) :
    jointRight a b q z i = z (Fin.natAdd a i) - jointTimeShift q := rfl

/-- The inverse geometric map: reflect the first word and move the
second word forward by the prescribed physical time. -/
def jointPush {a b : ℕ} (q : ℝ) (x : Points a) (y : Points b) : Points (a+b) :=
  YM.points (Fin.addCases (fun i => jointTimeMirror (x i)) (fun i => y i + jointTimeShift q))

theorem jointPush_left {a b : ℕ} (q : ℝ) (x : Points a) (y : Points b) :
    jointLeft a b (jointPush q x y) = x := by
  apply PiLp.ext
  intro i
  simp [jointLeft_coord,jointPush,jointTimeMirror_twice]

theorem jointPush_right {a b : ℕ} (q : ℝ) (x : Points a) (y : Points b) :
    jointRight a b q (jointPush q x y) = y := by
  apply PiLp.ext
  intro i
  simp [jointRight_coord,jointPush]

theorem jointPush_inverse {a b : ℕ} (q : ℝ) (z : Points (a+b)) :
    jointPush q (jointLeft a b z) (jointRight a b q z) = z := by
  apply PiLp.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp [jointPush,jointLeft_coord,jointTimeMirror_twice]
  · intro j
    simp [jointPush,jointRight_coord]

theorem jointPush_continuous (a b : ℕ) (q : ℝ) :
    Continuous (fun z : Points a × Points b => jointPush q z.1 z.2) := by
  unfold jointPush YM.points
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (a+b) => Spacetime)).comp
  apply continuous_pi
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have h := jointTimeMirror.continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin a => Spacetime) j).comp
        (continuous_fst : Continuous (Prod.fst : Points a × Points b → Points a)))
    have he : (fun z : Points a × Points b =>
        Fin.addCases (fun i => jointTimeMirror (z.1 i))
          (fun i => z.2 i + jointTimeShift q) (Fin.castAdd b j)) =
        (fun z : Points a × Points b => jointTimeMirror (z.1 j)) := by
      funext z
      simp
    rw [he]
    first | exact h | simpa [Function.comp_def] using h
  · intro j
    have h := ((PiLp.continuous_apply 2 (fun _ : Fin b => Spacetime) j).comp
        (continuous_snd : Continuous (Prod.snd : Points a × Points b → Points b))).add
      (continuous_const : Continuous (fun _ : Points a × Points b => jointTimeShift q))
    have he : (fun z : Points a × Points b =>
        Fin.addCases (fun i => jointTimeMirror (z.1 i))
          (fun i => z.2 i + jointTimeShift q) (Fin.natAdd a j)) =
        (fun z : Points a × Points b => z.2 j + jointTimeShift q) := by
      funext z
      simp
    rw [he]
    first | exact h | simpa [Function.comp_def, Pi.add_apply] using h

/-- Positive-time separated words remain separated after joining:
each reflected time is negative, each shifted time strictly positive.
No generic-coordinate assumption is involved. -/
theorem jointPush_separated {a b : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (x : Points a) (y : Points b)
    (hx : Function.Injective x.ofLp) (hy : Function.Injective y.ofLp)
    (hxp : ∀ i, 0 < x i YM.timeAxis) (hyp : ∀ i, 0 < y i YM.timeAxis) :
    Function.Injective (jointPush q x y).ofLp := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro i'
    refine Fin.addCases ?_ ?_ j
    · intro j' he
      have hxy : jointTimeMirror (x i') = jointTimeMirror (x j') := by
        simpa [jointPush,YM.points] using he
      have he' : x i' = x j' := by
        simpa only [jointTimeMirror_twice] using congrArg jointTimeMirror hxy
      exact congrArg (Fin.castAdd b) (hx he')
    · intro j' he
      have he' : jointTimeMirror (x i') = y j' + jointTimeShift q := by
        simpa [jointPush,YM.points] using he
      have ht := congrArg (fun z : Spacetime => z YM.timeAxis) he'
      rw [jointTimeMirror_coord, if_pos rfl, PiLp.add_apply, jointTimeShift_coord, if_pos rfl] at ht
      linarith [hxp i',hyp j']
  · intro i'
    refine Fin.addCases ?_ ?_ j
    · intro j' he
      have he' : y i' + jointTimeShift q = jointTimeMirror (x j') := by
        simpa [jointPush,YM.points] using he
      have ht := congrArg (fun z : Spacetime => z YM.timeAxis) he'
      rw [PiLp.add_apply, jointTimeShift_coord, if_pos rfl, jointTimeMirror_coord, if_pos rfl] at ht
      linarith [hxp j',hyp i']
    · intro j' he
      have he' : y i' + jointTimeShift q = y j' + jointTimeShift q := by
        simpa [jointPush,YM.points] using he
      exact congrArg (Fin.natAdd a) (hy (add_right_cancel he'))

/-- The actual joint test, in the original public separated test
space. Its support is contained in the compact reflected/translated
product of the two supports, and this compact set is off the diagonal. -/
def jointSeparatedTest {a b : ℕ}
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (q : ℝ) (hq : 0 ≤ q)
    (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis) :
    WilsonFamily.SeparatedTest (a+b) := by
  let w : Points (a+b) → ℂ := fun z => conj (f (jointLeft a b z)) * h (jointRight a b q z)
  let K : Set (Points a × Points b) := tsupport f ×ˢ tsupport h
  let J : Points a × Points b → Points (a+b) := fun z => jointPush q z.1 z.2
  have hK : IsCompact K := f.hasCompactSupport.prod h.hasCompactSupport
  have hJK : IsCompact (J '' K) := hK.image (jointPush_continuous a b q)
  have hw : Function.support w ⊆ J '' K := by
    intro z hz
    change conj (f (jointLeft a b z)) * h (jointRight a b q z) ≠ 0 at hz
    have hl : f (jointLeft a b z) ≠ 0 := by
      intro he; apply hz; simp [he]
    have hr : h (jointRight a b q z) ≠ 0 := by
      intro he; apply hz; simp [he]
    exact ⟨(jointLeft a b z,jointRight a b q z),⟨subset_closure hl,subset_closure hr⟩,
      jointPush_inverse q z⟩
  have hsupp : tsupport w ⊆ J '' K := closure_minimal hw hJK.isClosed
  have hc : ContDiff ℝ ∞ w := by
    have hl : ContDiff ℝ ∞ (fun z => f (jointLeft a b z)) :=
      f.contDiff.comp (jointLeft a b).contDiff
    have hr0 : ContDiff ℝ ∞ (jointRight a b q) := by
      unfold jointRight
      exact (jointRightLinear a b).contDiff.sub contDiff_const
    have hr : ContDiff ℝ ∞ (fun z => h (jointRight a b q z)) :=
      h.contDiff.comp hr0
    have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := by
      first | fun_prop | exact Complex.conjCLE.contDiff | exact Complex.conjCLM.contDiff
    exact (hconj.comp hl).mul hr
  refine ⟨w,hc, hJK.of_isClosed_subset (isClosed_tsupport _) hsupp,?_⟩
  intro z hz
  obtain ⟨xy,hxy,rfl⟩ := hsupp hz
  have hx : Function.Injective xy.1.ofLp := f.tsupport_subset hxy.1
  have hy : Function.Injective xy.2.ofLp := h.tsupport_subset hxy.2
  exact jointPush_separated q hq xy.1 xy.2 hx hy (hf _ hxy.1) (hh _ hxy.2)

theorem jointSeparatedTest_apply {a b : ℕ}
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (q : ℝ) (hq : 0 ≤ q) (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (z : Points (a+b)) :
    jointSeparatedTest f h q hq hf hh z =
      conj (f (jointLeft a b z)) * h (jointRight a b q z) := rfl

theorem jointSeparatedTest_push {a b : ℕ}
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (q : ℝ) (hq : 0 ≤ q) (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (x : Points a) (y : Points b) :
    jointSeparatedTest f h q hq hf hh (jointPush q x y) = conj (f x) * h y := by
  rw [jointSeparatedTest_apply,jointPush_left,jointPush_right]

/-- Strict physical room gives the exact centered representative,
not just equality modulo physical period. -/
theorem nativePlace_wrap_inside (C : YM.Family g.core) (N p : ℕ)
    (x : YM.Lattice.Cover)
    (hx : ∀ i : Axis, -(C.S.radius p) < C.S.gridPoint N x i ∧
      C.S.gridPoint N x i < C.S.radius p) :
    C.S.place (m := N) (p := p) (YM.Lattice.wrap (C.side N p) x) = C.S.gridPoint N x := by
  unfold YM.Schedule.place
  congr 1
  apply YM.Lattice.lift_eq_iff.mpr
  refine ⟨rfl,?_⟩
  intro i
  have ha := C.S.a_pos N
  have hs := C.S.span_side N p
  change C.S.a N * ((C.side N p).val : ℝ) = _ at hs
  have h := hx i
  change -(C.S.radius p) < C.S.a N * (x i : ℝ) ∧
    C.S.a N * (x i : ℝ) < C.S.radius p at h
  unfold YM.Schedule.radius at h
  rw [← hs] at h
  have hl : -((C.side N p).val : ℝ) < 2 * (x i : ℝ) := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_left hn ha.le
    nlinarith only [hm,h.1]
  have hu : 2 * (x i : ℝ) ≤ ((C.side N p).val : ℝ) := by
    by_contra! hn
    have hm := mul_lt_mul_of_pos_left hn ha
    nlinarith only [hm,h.2]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

/-- Reflected cover coordinates agree with the real time reflection. -/
theorem nativeGridPoint_reflect (C : YM.Family g.core) (N : ℕ) (x : YM.Lattice.Cover) :
    C.S.gridPoint N ((YM.Signed.mirror YM.timeAxis).act x) =
      jointTimeMirror (C.S.gridPoint N x) := by
  apply PiLp.ext
  intro i
  rw [jointTimeMirror_coord]
  change C.S.a N * (((YM.Signed.mirror YM.timeAxis).act x) i : ℝ) =
    if i = YM.timeAxis then -(C.S.a N * (x i : ℝ)) else C.S.a N * (x i : ℝ)
  by_cases hi : i = YM.timeAxis
  · subst i
    simp [YM.Signed.act,YM.Signed.mirror]
  · have hne : YM.timeAxis ≠ i := Ne.symm hi
    simp [YM.Signed.act,YM.Signed.mirror,hi,hne]

/-- The literal integer cover shift for a gap of s lattice steps. -/
def jointCoverShift (s : ℕ) : YM.Lattice.Cover :=
  fun i => if i = YM.timeAxis then (s : ℤ) else 0

theorem jointCoverShift_wrap (l : ℕ+) (s : ℕ) :
    YM.Lattice.wrap l (jointCoverShift s) =
      transferJoinSite (s := cubeSides l) (s : ZMod l.val) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [transferJoinSite_time]
    change ((jointCoverShift s YM.timeAxis : ℤ) : ZMod l.val) = _
    simp [jointCoverShift]
  · rw [transferJoinSite_space]
    change ((jointCoverShift s j.castSucc : ℤ) : ZMod l.val) = _
    have hj : j.castSucc ≠ YM.timeAxis := Fin.castSucc_ne_last j
    simp only [jointCoverShift, if_neg hj, Int.cast_zero, Pi.zero_apply] <;>
      change (0 : ZMod l.val) = 0 <;> rfl

theorem nativeGridPoint_shift (C : YM.Family g.core) (N s : ℕ) (x : YM.Lattice.Cover) :
    C.S.gridPoint N (x + jointCoverShift s) =
      C.S.gridPoint N x + jointTimeShift ((s : ℝ)*C.S.a N) := by
  apply PiLp.ext
  intro i
  rw [PiLp.add_apply,jointTimeShift_coord]
  change C.S.a N * ((x + jointCoverShift s) i : ℝ) =
    C.S.a N * (x i : ℝ) + if i = YM.timeAxis then (s : ℝ)*C.S.a N else 0
  by_cases hi : i = YM.timeAxis <;>
    simp [jointCoverShift,Pi.add_apply,hi] <;> ring

/-- The actual reflected site has the expected physical representative
whenever the reflected cover point lies strictly inside the cell. -/
theorem nativePlace_reflect_inside (C : YM.Family g.core) (N p : ℕ)
    (x : YM.Lattice.Site (C.side N p))
    (hx : ∀ i : Axis, -(C.S.radius p) < jointTimeMirror (C.S.place (m := N) (p := p) x) i ∧
      jointTimeMirror (C.S.place (m := N) (p := p) x) i < C.S.radius p) :
    C.S.place (m := N) (p := p) (YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
      (0 : YM.Lattice.Site (C.side N p)) x) =
      jointTimeMirror (C.S.place (m := N) (p := p) x) := by
  let y := (YM.Signed.mirror YM.timeAxis).act (YM.Lattice.lift x)
  have hy : C.S.gridPoint N y = jointTimeMirror (C.S.place (m := N) (p := p) x) :=
    nativeGridPoint_reflect C N _
  have hw : YM.Lattice.wrap (C.side N p) y =
      YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
        (0 : YM.Lattice.Site (C.side N p)) x := by
    dsimp only [y]
    rw [← YM.Lattice.wrap_signed, YM.Lattice.wrap_lift]
    simp [YM.Lattice.affine]
  rw [← hw, nativePlace_wrap_inside C N p y (fun i => by rw [hy]; exact hx i), hy]

/-- And the same strict-cell identity for the actual forward placement. -/
theorem nativePlace_shift_inside (C : YM.Family g.core) (N p s : ℕ)
    (x : YM.Lattice.Site (C.side N p))
    (hx : ∀ i : Axis, -(C.S.radius p) <
        (C.S.place (m := N) (p := p) x + jointTimeShift ((s : ℝ)*C.S.a N)) i ∧
      (C.S.place (m := N) (p := p) x + jointTimeShift ((s : ℝ)*C.S.a N)) i < C.S.radius p) :
    C.S.place (m := N) (p := p) (ordinaryPlacedSites (s : ZMod (C.side N p).val)
      (fun _ : Fin 1 => x) 0) =
      C.S.place (m := N) (p := p) x + jointTimeShift ((s : ℝ)*C.S.a N) := by
  let y := YM.Lattice.lift x + jointCoverShift s
  have hy : C.S.gridPoint N y =
      C.S.place (m := N) (p := p) x + jointTimeShift ((s : ℝ)*C.S.a N) :=
    nativeGridPoint_shift C N s _
  have hw : YM.Lattice.wrap (C.side N p) y =
      ordinaryPlacedSites (s : ZMod (C.side N p).val) (fun _ : Fin 1 => x) 0 := by
    dsimp only [y,ordinaryPlacedSites]
    rw [map_add,YM.Lattice.wrap_lift,jointCoverShift_wrap]
  rw [← hw,nativePlace_wrap_inside C N p y (fun i => by rw [hy]; exact hx i),hy]

/-- At any pair whose transformed real sites lie strictly inside the
fundamental domain, the actual centered torus tuple has precisely the
physical joined coordinates. The two input arities need not agree. -/
theorem nativeCenteredTuple_place (C : YM.Family g.core) (N p s : ℕ)
    {a b : ℕ} (x : Fin a → YM.Lattice.Site (C.side N p))
    (y : Fin b → YM.Lattice.Site (C.side N p))
    (hroom : jointPush ((s:ℝ)*C.S.a N) (YM.Extraction.Order.cells C N p x)
      (YM.Extraction.Order.cells C N p y) ∈ YM.Extraction.Inside C.S p (a+b)) :
    YM.Extraction.Order.cells C N p (Fin.addCases
      (fun i => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
        (0 : YM.Lattice.Site (C.side N p)) (x i))
      (ordinaryPlacedSites (s : ZMod (C.side N p).val) y)) =
      jointPush ((s:ℝ)*C.S.a N) (YM.Extraction.Order.cells C N p x)
        (YM.Extraction.Order.cells C N p y) := by
  apply PiLp.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    have hx := hroom (Fin.castAdd b j)
    have h := nativePlace_reflect_inside C N p (x j) (fun d => by
      simpa [jointPush,YM.Extraction.Order.cells] using hx d)
    simpa [jointPush,YM.Extraction.Order.cells] using h
  · intro j
    have hy := hroom (Fin.natAdd a j)
    have h := nativePlace_shift_inside C N p s (y j) (fun d => by
      simpa [jointPush,YM.Extraction.Order.cells] using hy d)
    simpa [jointPush,YM.Extraction.Order.cells,ordinaryPlacedSites] using h

/-- A common physical volume threshold works for the entire bounded
delay interval and all nonzero original quadrature terms. -/
theorem jointPush_room_of_nonzero (C : YM.Family g.core) {a b : ℕ}
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ (C.S.period p).val →
      ∀ q : ℝ, 0 ≤ q → q ≤ Q → ∀ x : Points a, ∀ y : Points b,
        f x ≠ 0 → h y ≠ 0 → jointPush q x y ∈ YM.Extraction.Inside C.S p (a+b) := by
  obtain ⟨R,M,hM,hf,_⟩ := publicTest_uniformBox f
  obtain ⟨R',M',hM',hh,_⟩ := publicTest_uniformBox h
  obtain ⟨P,hP⟩ := exists_nat_gt (2*((R:ℝ)+(R':ℝ)+Q))
  refine ⟨P,?_⟩
  intro p hp q hq hqQ x y hx hy
  have hP' : (P:ℝ) ≤ ((C.S.period p).val:ℝ) := by exact_mod_cast hp
  have hrad : (R:ℝ)+(R':ℝ)+Q < C.S.radius p := by
    unfold YM.Schedule.radius
    linarith
  intro i d
  refine Fin.addCases ?_ ?_ i
  · intro j
    have h := abs_le.mp (hf x hx j d)
    change -(C.S.radius p) < jointPush q x y (Fin.castAdd b j) d ∧
      jointPush q x y (Fin.castAdd b j) d < C.S.radius p
    simp [jointPush,jointTimeMirror_coord]
    by_cases hd : d = YM.timeAxis <;> simp only [hd,if_true,if_false] at h ⊢ <;>
      constructor <;> linarith [show 0 ≤ (R':ℝ) by positivity]
  · intro j
    have h := abs_le.mp (hh y hy j d)
    change -(C.S.radius p) < jointPush q x y (Fin.natAdd a j) d ∧
      jointPush q x y (Fin.natAdd a j) d < C.S.radius p
    simp [jointPush,PiLp.add_apply,jointTimeShift_coord]
    by_cases hd : d = YM.timeAxis <;> simp only [hd,if_true,if_false] at h ⊢ <;>
      constructor <;> linarith [show 0 ≤ (R:ℝ) by positivity]

/-- At every strict-cell pair, the joint quadrature weight includes
exactly the two original mesh powers and the conjugate coefficient. -/
theorem nativeCenteredTuple_weight (C : YM.Family g.core) (N p s : ℕ)
    {a b : ℕ} (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (x : Fin a → YM.Lattice.Site (C.side N p)) (y : Fin b → YM.Lattice.Site (C.side N p))
    (hq : 0 ≤ (s:ℝ)*C.S.a N)
    (hroom : jointPush ((s:ℝ)*C.S.a N) (YM.Extraction.Order.cells C N p x)
      (YM.Extraction.Order.cells C N p y) ∈ YM.Extraction.Inside C.S p (a+b)) :
    publicSmearWeight (wilsonFamily C) N p
      (jointSeparatedTest f h ((s:ℝ)*C.S.a N) hq hf hh) (Fin.addCases
        (fun i => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
          (0 : YM.Lattice.Site (C.side N p)) (x i))
        (ordinaryPlacedSites (s : ZMod (C.side N p).val) y)) =
      conj (publicSmearWeight (wilsonFamily C) N p f x) *
        publicSmearWeight (wilsonFamily C) N p h y := by
  unfold publicSmearWeight
  change ((wilsonFamily C).mesh N : ℂ)^(4*(a+b)) *
    jointSeparatedTest f h ((s:ℝ)*C.S.a N) hq hf hh
      (YM.Extraction.Order.cells C N p (Fin.addCases
        (fun i => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
          (0 : YM.Lattice.Site (C.side N p)) (x i))
        (ordinaryPlacedSites (s : ZMod (C.side N p).val) y))) =
    conj (((wilsonFamily C).mesh N : ℂ)^(4*a) * f (YM.Extraction.Order.cells C N p x)) *
      (((wilsonFamily C).mesh N : ℂ)^(4*b) * h (YM.Extraction.Order.cells C N p y))
  rw [nativeCenteredTuple_place C N p s x y hroom,jointSeparatedTest_push]
  simp only [map_mul,map_pow,Complex.conj_ofReal,Nat.mul_add,pow_add]
  ring

/-- For the actual ordered hierarchy the constructed joint test has
an iterated mesh/volume limit. This uses the original Ordered reads
at the concatenated arity with its literal reflected labels. -/
theorem nativeJointTest_ordered (C : YM.Family g.core)
    (order : YM.Extraction.Order) (S : YM.Table C.book) (hOrder : order.Ordered C S)
    {a b : ℕ} (v : Fin a → C.book.Token) (w : Fin b → C.book.Token)
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (q : ℝ) (hq : 0 ≤ q) (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis) :
    let test : YM.Test (a+b) := jointSeparatedTest f h q hq hf hh
    let labels : Fin (a+b) → C.book.Token :=
      Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i)) w
    order.limits (fun p => YM.Extraction.suitable C.S p test)
      (fun N p => (wilsonFamily C).smear N p labels test)
      (∫ z, test z * S.read z labels) := by
  dsimp only
  simp only [smear_eq]
  exact hOrder.reads _ _ _

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.jointTimeMirror_coord
#print axioms YangMills.WilsonNativeLocalization.jointTimeMirror_twice
#print axioms YangMills.WilsonNativeLocalization.jointTimeShift_coord
#print axioms YangMills.WilsonNativeLocalization.jointLeft
#print axioms YangMills.WilsonNativeLocalization.jointRightLinear
#print axioms YangMills.WilsonNativeLocalization.jointPush_left
#print axioms YangMills.WilsonNativeLocalization.jointPush_right
#print axioms YangMills.WilsonNativeLocalization.jointPush_inverse
#print axioms YangMills.WilsonNativeLocalization.jointPush_continuous
#print axioms YangMills.WilsonNativeLocalization.jointPush_separated
#print axioms YangMills.WilsonNativeLocalization.jointSeparatedTest
#print axioms YangMills.WilsonNativeLocalization.jointSeparatedTest_apply
#print axioms YangMills.WilsonNativeLocalization.jointSeparatedTest_push
#print axioms YangMills.WilsonNativeLocalization.nativePlace_wrap_inside
#print axioms YangMills.WilsonNativeLocalization.nativeGridPoint_reflect
#print axioms YangMills.WilsonNativeLocalization.jointCoverShift_wrap
#print axioms YangMills.WilsonNativeLocalization.nativeGridPoint_shift
#print axioms YangMills.WilsonNativeLocalization.nativePlace_reflect_inside
#print axioms YangMills.WilsonNativeLocalization.nativePlace_shift_inside
#print axioms YangMills.WilsonNativeLocalization.nativeCenteredTuple_place
#print axioms YangMills.WilsonNativeLocalization.jointPush_room_of_nonzero
#print axioms YangMills.WilsonNativeLocalization.nativeCenteredTuple_weight
#print axioms YangMills.WilsonNativeLocalization.nativeJointTest_ordered
