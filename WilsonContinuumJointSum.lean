import WilsonContinuumJointTest

/-!
# Stage 9AE — Exact joint quadrature reindexing

Verified Stage 9AD: ce513085dcb867c78c9a10643da41530484ef835
(827 standard-only axiom reports).
Fix 1 for failed Stage 9AE commit 8338d695577d0386ab50854d6d36dc16b8166bda.
Explicit site subtraction, reflected inverse, cells, label and sum elaboration.

Reindex the full centered native two-mark sum on the actual torus.
Both directions of the strict-cell argument are needed: a nonzero
joint weight must come from the same reflected and translated pair,
not a different periodic representative. The physical volume bound
is uniform on a bounded interval of nonnegative delays.

No moving-delay limit or continuum spectral identification is assumed
or asserted here. The weak-coupling seed remains open.
-/

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter Set MeasureTheory
open scoped BigOperators Classical ComplexConjugate Topology
variable {g : GaugeGroup}

/-- Time reflection is an involution on the actual finite torus. -/
theorem nativeSiteReflect_twice (l : ℕ+) (x : YM.Lattice.Site l) :
    YM.Lattice.affine (YM.Signed.mirror YM.timeAxis) (0 : YM.Lattice.Site l)
      (YM.Lattice.affine (YM.Signed.mirror YM.timeAxis) (0 : YM.Lattice.Site l) x) = x := by
  funext i
  by_cases hi : i = YM.timeAxis
  · subst i
    simp [YM.Lattice.affine,YM.Signed.act,YM.Signed.mirror]
  · have hne : YM.timeAxis ≠ i := Ne.symm hi
    simp [YM.Lattice.affine,YM.Signed.act,YM.Signed.mirror,hi,hne]

/-- A full torus reindexing; no support condition is needed for the
bijection itself. -/
def nativeJointSitesEquiv (l : ℕ+) (s a b : ℕ) :
    ((Fin a → YM.Lattice.Site l) × (Fin b → YM.Lattice.Site l)) ≃
      (Fin (a+b) → YM.Lattice.Site l) where
  toFun xy := Fin.addCases
    (fun i => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
      (0 : YM.Lattice.Site l) (xy.1 i))
    (ordinaryPlacedSites (s : ZMod l.val) xy.2)
  invFun z :=
    (fun i => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
      (0 : YM.Lattice.Site l) (z (Fin.castAdd b i)),
     fun j => @HSub.hSub (YM.Lattice.Site l) (YM.Lattice.Site l)
       (YM.Lattice.Site l) inferInstance (z (Fin.natAdd a j))
       (transferJoinSite (s := cubeSides l) (s : ZMod l.val) 0))
  left_inv := by
    intro xy
    apply Prod.ext
    · funext i
      simpa [YM.Lattice.affine] using nativeSiteReflect_twice l (xy.1 i)
    · funext j
      simp [ordinaryPlacedSites]
  right_inv := by
    intro z
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [YM.Lattice.affine] using nativeSiteReflect_twice l (z (Fin.castAdd b j))
    · intro j
      simp [ordinaryPlacedSites]

/-- The integer cover shift can also be undone in physical coordinates. -/
theorem nativeGridPoint_unshift (C : YM.Family g.core) (N s : ℕ)
    (x : YM.Lattice.Cover) :
    C.S.gridPoint N (x - jointCoverShift s) =
      C.S.gridPoint N x - jointTimeShift ((s:ℝ)*C.S.a N) := by
  have h := nativeGridPoint_shift C N s (x - jointCoverShift s)
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- The inverse translation has the expected centered representative
whenever its real coordinate is in the strict cell. -/
theorem nativePlace_unshift_inside (C : YM.Family g.core) (N p s : ℕ)
    (x : YM.Lattice.Site (C.side N p))
    (hx : ∀ i : Axis, -(C.S.radius p) <
        (C.S.place (m := N) (p := p) x - jointTimeShift ((s:ℝ)*C.S.a N)) i ∧
      (C.S.place (m := N) (p := p) x - jointTimeShift ((s:ℝ)*C.S.a N)) i < C.S.radius p) :
    C.S.place (m := N) (p := p)
      (@HSub.hSub (YM.Lattice.Site (C.side N p)) (YM.Lattice.Site (C.side N p))
        (YM.Lattice.Site (C.side N p)) inferInstance x
        (transferJoinSite (s := cubeSides (C.side N p)) (s : ZMod (C.side N p).val) 0)) =
      C.S.place (m := N) (p := p) x - jointTimeShift ((s:ℝ)*C.S.a N) := by
  let y := YM.Lattice.lift x - jointCoverShift s
  have hy : C.S.gridPoint N y =
      C.S.place (m := N) (p := p) x - jointTimeShift ((s:ℝ)*C.S.a N) :=
    nativeGridPoint_unshift C N s _
  have hw : YM.Lattice.wrap (C.side N p) y =
      @HSub.hSub (YM.Lattice.Site (C.side N p)) (YM.Lattice.Site (C.side N p))
        (YM.Lattice.Site (C.side N p)) inferInstance x
        (transferJoinSite (s := cubeSides (C.side N p)) (s : ZMod (C.side N p).val) 0) := by
    dsimp only [y]
    rw [map_sub,YM.Lattice.wrap_lift,jointCoverShift_wrap]
  rw [← hw, nativePlace_wrap_inside C N p y (fun i => by rw [hy]; exact hx i), hy]

/-- A uniform physical box for the original nonzero test. -/
theorem nativeTest_room_of_nonzero (C : YM.Family g.core)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ (C.S.period p).val →
      ∀ z : Points n, t z ≠ 0 → z ∈ YM.Extraction.Inside C.S p n := by
  obtain ⟨R,M,hM,hbox,_⟩ := publicTest_uniformBox t
  obtain ⟨P,hP⟩ := exists_nat_gt (2*(R:ℝ))
  refine ⟨P,?_⟩
  intro p hp z hz i d
  have hP' : (P:ℝ) ≤ ((C.S.period p).val:ℝ) := by exact_mod_cast hp
  have hr : (R:ℝ) < C.S.radius p := by
    unfold YM.Schedule.radius
    linarith
  have h := abs_le.mp (hbox z hz i d)
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

/-- Inverse coordinate identification, including periodic seams.
The only premise is strict room for the two projected real tuples. -/
theorem nativeJointSitesEquiv_symm_place (C : YM.Family g.core)
    (N p s : ℕ) {a b : ℕ} (z : Fin (a+b) → YM.Lattice.Site (C.side N p))
    (hl : jointLeft a b (YM.Extraction.Order.cells C N p z) ∈ YM.Extraction.Inside C.S p a)
    (hr : jointRight a b ((s:ℝ)*C.S.a N) (YM.Extraction.Order.cells C N p z) ∈
      YM.Extraction.Inside C.S p b) :
    YM.Extraction.Order.cells C N p ((nativeJointSitesEquiv (C.side N p) s a b).symm z).1 =
      jointLeft a b (YM.Extraction.Order.cells C N p z) ∧
    YM.Extraction.Order.cells C N p ((nativeJointSitesEquiv (C.side N p) s a b).symm z).2 =
      jointRight a b ((s:ℝ)*C.S.a N) (YM.Extraction.Order.cells C N p z) := by
  constructor
  · apply PiLp.ext
    intro i
    rw [jointLeft_coord]
    have h := nativePlace_reflect_inside C N p (z (Fin.castAdd b i)) (fun d => by
      simpa [jointLeft_coord,YM.Extraction.Order.cells] using hl i d)
    exact h
  · apply PiLp.ext
    intro i
    rw [jointRight_coord]
    have h := nativePlace_unshift_inside C N p s (z (Fin.natAdd a i)) (fun d => by
      simpa [jointRight_coord,YM.Extraction.Order.cells] using hr i d)
    exact h

/-- Exact weights on the WHOLE torus, not only on the nonzero
original weights. The reverse support implication prevents aliasing
from wrapped periodic representatives. -/
theorem nativeJointWeights_uniform (C : YM.Family g.core) {a b : ℕ}
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ P : ℕ, ∀ N p s : ℕ, P ≤ (C.S.period p).val →
      ∀ (hq : 0 ≤ (s:ℝ)*C.S.a N), (s:ℝ)*C.S.a N ≤ Q →
      ∀ (xy : (Fin a → YM.Lattice.Site (C.side N p)) ×
        (Fin b → YM.Lattice.Site (C.side N p))),
      publicSmearWeight (wilsonFamily C) N p
        (jointSeparatedTest f h ((s:ℝ)*C.S.a N) hq hf hh)
        (nativeJointSitesEquiv (C.side N p) s a b xy) =
      conj (publicSmearWeight (wilsonFamily C) N p f xy.1) *
        publicSmearWeight (wilsonFamily C) N p h xy.2 := by
  obtain ⟨P₀,h₀⟩ := jointPush_room_of_nonzero C f h Q hQ
  obtain ⟨P₁,h₁⟩ := nativeTest_room_of_nonzero C f
  obtain ⟨P₂,h₂⟩ := nativeTest_room_of_nonzero C h
  let P := max P₀ (max P₁ P₂)
  refine ⟨P,?_⟩
  intro N p s hp hq hqQ xy
  let e := nativeJointSitesEquiv (C.side N p) s a b
  let z := e xy
  let X := YM.Extraction.Order.cells C N p xy.1
  let Y := YM.Extraction.Order.cells C N p xy.2
  let Z := YM.Extraction.Order.cells C N p z
  let q := (s:ℝ)*C.S.a N
  let t := jointSeparatedTest f h q hq hf hh
  have h0p : P₀ ≤ (C.S.period p).val := (le_max_left _ _).trans hp
  have h1p : P₁ ≤ (C.S.period p).val :=
    (le_max_left P₁ P₂).trans ((le_max_right P₀ _).trans hp)
  have h2p : P₂ ≤ (C.S.period p).val :=
    (le_max_right P₁ P₂).trans ((le_max_right P₀ _).trans hp)
  change publicSmearWeight (wilsonFamily C) N p t z = _
  by_cases hj : t Z = 0
  · have hz : f X = 0 ∨ h Y = 0 := by
      by_contra! hn
      have hr := h₀ p h0p q hq hqQ X Y hn.1 hn.2
      have he : Z = jointPush q X Y := nativeCenteredTuple_place C N p s xy.1 xy.2 hr
      rw [he] at hj
      change jointSeparatedTest f h q hq hf hh (jointPush q X Y) = 0 at hj
      rw [jointSeparatedTest_push] at hj
      rcases mul_eq_zero.mp hj with hzero | hzero
      · exact hn.1 (by simpa using congrArg (fun w : ℂ => conj w) hzero)
      · exact hn.2 hzero
    change ((wilsonFamily C).mesh N : ℂ)^(4*(a+b)) * t Z =
      conj (((wilsonFamily C).mesh N : ℂ)^(4*a) * f X) *
        (((wilsonFamily C).mesh N : ℂ)^(4*b) * h Y)
    rcases hz with hzero | hzero <;> simp [hj,hzero]
  · have hval : t Z = conj (f (jointLeft a b Z)) * h (jointRight a b q Z) := rfl
    have hl : f (jointLeft a b Z) ≠ 0 := by
      intro he
      apply hj
      simp [hval,he]
    have hr : h (jointRight a b q Z) ≠ 0 := by
      intro he
      apply hj
      simp [hval,he]
    obtain ⟨he₁,he₂⟩ := nativeJointSitesEquiv_symm_place C N p s z
      (h₁ p h1p _ hl) (h₂ p h2p _ hr)
    have hinv : (nativeJointSitesEquiv (C.side N p) s a b).symm z = xy := e.symm_apply_apply xy
    rw [hinv] at he₁ he₂
    change X = jointLeft a b Z at he₁
    change Y = jointRight a b q Z at he₂
    change ((wilsonFamily C).mesh N : ℂ)^(4*(a+b)) * t Z =
      conj (((wilsonFamily C).mesh N : ℂ)^(4*a) * f X) *
        (((wilsonFamily C).mesh N : ℂ)^(4*b) * h Y)
    rw [hval,← he₁,← he₂]
    simp only [map_mul,map_pow,Complex.conj_ofReal,Nat.mul_add,pow_add]
    ring

/-- The actual pair of fixed tests, with their original reflected
labels and exactly the two original quadrature weights. -/
def nativeJointPairSum (C : YM.Family g.core) (N p s : ℕ) {a b : ℕ}
    (v : Fin a → C.book.Token) (w : Fin b → C.book.Token)
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b) : ℂ :=
  ∑ xy : (Fin a → YM.Lattice.Site (C.side N p)) × (Fin b → YM.Lattice.Site (C.side N p)),
    (conj (publicSmearWeight (wilsonFamily C) N p f xy.1) *
      publicSmearWeight (wilsonFamily C) N p h xy.2) *
      (wilsonFamily C).finiteMoment N p
        (Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i)) w)
        (nativeJointSitesEquiv (C.side N p) s a b xy)

/-- Exact equality of the full finite two-test correlation and the
original single public joint-test quadrature. Uniform in mesh and
all lattice delays in the prescribed bounded physical interval. -/
theorem nativeJointPairSum_eq_smear (C : YM.Family g.core) {a b : ℕ}
    (v : Fin a → C.book.Token) (w : Fin b → C.book.Token)
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ P : ℕ, ∀ N p s : ℕ, P ≤ (C.S.period p).val →
      ∀ (hq : 0 ≤ (s:ℝ)*C.S.a N), (s:ℝ)*C.S.a N ≤ Q →
      nativeJointPairSum C N p s v w f h =
        (wilsonFamily C).smear N p
          (Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i)) w)
          (jointSeparatedTest f h ((s:ℝ)*C.S.a N) hq hf hh) := by
  obtain ⟨P,hP⟩ := nativeJointWeights_uniform C f h hf hh Q hQ
  refine ⟨P,?_⟩
  intro N p s hp hq hqQ
  let e := nativeJointSitesEquiv (C.side N p) s a b
  let J := jointSeparatedTest f h ((s:ℝ)*C.S.a N) hq hf hh
  let labels : Fin (a+b) → C.book.Token :=
    Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i)) w
  let F : (Fin (a+b) → YM.Lattice.Site (C.side N p)) → ℂ :=
    fun z => publicSmearWeight (wilsonFamily C) N p J z *
      (wilsonFamily C).finiteMoment N p labels z
  rw [publicSmear_eq_weightedMoment]
  change nativeJointPairSum C N p s v w f h = ∑ z, F z
  calc
    _ = ∑ xy, F (e xy) := by
      unfold nativeJointPairSum
      apply Finset.sum_congr rfl
      intro xy _
      dsimp only [F,J,e,labels]
      rw [hP N p s hp hq hqQ xy] <;> rfl
    _ = _ := Equiv.sum_comp e F


/-- The joint sums above are exactly the polynomial readout used by
the common anchored samples of Stage 9AC. No palette-size restriction
on the underlying mesh quadratures is imposed. -/
theorem nativePositiveSmearPair_eq_jointSums (C : YM.Family g.core)
    (N p s : ℕ) {m : ℕ} (r : Fin m → ℕ)
    (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ) :
    nativePositiveSmearPair C N p s r v test c =
      ∑ i : Fin m, ∑ j : Fin m, (conj (c i)*c j) *
        nativeJointPairSum C N p s (v i) (v j) (test i) (test j) := by
  unfold nativePositiveSmearPair nativeCenteredPairMoment
  simp only [Fintype.sum_prod_type,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  unfold nativeJointPairSum
  simp only [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  dsimp only [positiveSmearCoeff,centeredPairLabels,centeredPairSites]
  change (conj (c i * publicSmearWeight (wilsonFamily C) N p (test i) x) *
    (c j * publicSmearWeight (wilsonFamily C) N p (test j) y)) *
      (wilsonFamily C).finiteMoment N p
        (Fin.addCases (fun k => C.book.reflectedToken YM.timeAxis (v i k)) (v j))
        (nativeJointSitesEquiv (C.side N p) s (r i) (r j) (x,y)) = _
  simp only [map_mul]
  ring

/-- One common physical volume threshold for *all* pairs in the
actual fixed polynomial. This identifies the exact centered readout
with a finite sum of original separated public smears. -/
theorem nativePositiveSmearPair_eq_jointSmears (C : YM.Family g.core)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
    (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
      ∀ i : Fin (r j), 0 < z i YM.timeAxis)
    (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ P : ℕ, ∀ N p s : ℕ, P ≤ (C.S.period p).val →
      ∀ (hq : 0 ≤ (s:ℝ)*C.S.a N), (s:ℝ)*C.S.a N ≤ Q →
      nativePositiveSmearPair C N p s r v test c =
        ∑ i : Fin m, ∑ j : Fin m, (conj (c i)*c j) *
          (wilsonFamily C).smear N p
            (Fin.addCases (fun k => C.book.reflectedToken YM.timeAxis (v i k)) (v j))
            (jointSeparatedTest (test i) (test j) ((s:ℝ)*C.S.a N)
              hq (hpos i) (hpos j)) := by
  choose P hP using fun i j : Fin m =>
    nativeJointPairSum_eq_smear C (v i) (v j) (test i) (test j) (hpos i) (hpos j) Q hQ
  let B : ℕ := ∑ i : Fin m, ∑ j : Fin m, P i j
  refine ⟨B,?_⟩
  intro N p s hp hq hqQ
  rw [nativePositiveSmearPair_eq_jointSums]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hi : (∑ j : Fin m, P i j) ≤ B := by
    unfold B
    exact Finset.single_le_sum (fun k _ => Nat.zero_le (∑ j : Fin m, P k j)) (Finset.mem_univ i)
  have hj : P i j ≤ ∑ k : Fin m, P i k :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (P i k)) (Finset.mem_univ j)
  rw [hP i j N p s (hj.trans (hi.trans hp)) hq hqQ]

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.nativeSiteReflect_twice
#print axioms YangMills.WilsonNativeLocalization.nativeJointSitesEquiv
#print axioms YangMills.WilsonNativeLocalization.nativeGridPoint_unshift
#print axioms YangMills.WilsonNativeLocalization.nativePlace_unshift_inside
#print axioms YangMills.WilsonNativeLocalization.nativeTest_room_of_nonzero
#print axioms YangMills.WilsonNativeLocalization.nativeJointSitesEquiv_symm_place
#print axioms YangMills.WilsonNativeLocalization.nativeJointWeights_uniform
#print axioms YangMills.WilsonNativeLocalization.nativeJointPairSum
#print axioms YangMills.WilsonNativeLocalization.nativeJointPairSum_eq_smear
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmearPair_eq_jointSums
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmearPair_eq_jointSmears
