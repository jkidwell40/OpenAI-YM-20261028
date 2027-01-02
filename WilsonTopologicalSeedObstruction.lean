import WilsonTransferAllDirections

/-!
# Stage 9AI — Binary twist and Peierls obstruction (compilation candidate)

This file implements the finite-weight and trace-inequality parts of the
short Peierls proof. It does NOT prove the counterexample yet.

The binary character expansion proves domination by the untwisted sum
for EVERY plaquette twist, not just exact twists. Consequently one can
erase ONE large component and compare its remaining weight with the
untwisted partition. No count of flat configurations or cluster expansion
is required. The periodic cochain below is the actual discrete link
curl, with the (0,3) seam and all transverse planes.

Remaining tasks are expressly NOT supplied as axioms: identify connected
closed components with the finite cover/size-count hypotheses; prove the
finite twisted trace identity and sector identification; construct the
block-diagonal gauge group and its Haar/product factorization. The last
Wilson theorem is a sector-trace criterion, not an unconditional
obstruction. No previous declarations or hypotheses are changed.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace YangMills
namespace TopologicalSeed
open MeasureTheory Filter
open scoped BigOperators

section Binary
variable {A P : Type*} [Fintype A] [AddCommGroup A] [Fintype P]

/-- The real character of the binary additive group. -/
def binarySign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

theorem binarySign_add (a b : ZMod 2) :
    binarySign (a + b) = binarySign a * binarySign b := by
  have h : ∀ x y : ZMod 2, x + y = 0 ↔ (x = 0 ↔ y = 0) := by decide
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [binarySign, h, ha, hb]

def binaryWord (s : Finset P) (b : P → ZMod 2) : ℝ :=
  binarySign (∑ p ∈ s, b p)

theorem binaryWord_eq_prod (s : Finset P) (b : P → ZMod 2) :
    binaryWord s b = ∏ p ∈ s, binarySign (b p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binaryWord, binarySign]
  | @insert p s hp ih =>
    simp only [binaryWord, Finset.sum_insert hp, Finset.prod_insert hp,
      binarySign_add]
    exact congrArg (fun r : ℝ => binarySign (b p) * r) ih

theorem binaryWord_add (s : Finset P) (b c : P → ZMod 2) :
    binaryWord s (b + c) = binaryWord s b * binaryWord s c := by
  simp only [binaryWord, Pi.add_apply, Finset.sum_add_distrib, binarySign_add]

theorem binaryWord_le_one (s : Finset P) (b : P → ZMod 2) :
    binaryWord s b ≤ 1 := by
  unfold binaryWord binarySign
  split <;> norm_num

def binaryWeight (q : ℝ) (b : P → ZMod 2) : ℝ :=
  ∏ p : P, if b p = 0 then 1 else q

/-- Unnormalized finite counting sum. Its common factor |A|⁻¹ cancels
from ratios of all twists of the same plaquette system. -/
def binaryPartition (d : A →+ (P → ZMod 2)) (q : ℝ) (ω : P → ZMod 2) : ℝ :=
  ∑ a : A, binaryWeight q (ω + d a)

def binaryCoefficient (q : ℝ) (s : Finset P) : ℝ := by
  classical
  exact (∏ _p ∈ s, ((1-q)/2)) * ∏ _p ∈ (Finset.univ \ s), ((1+q)/2)

theorem binaryWeight_nonneg (q : ℝ) (hq : 0 ≤ q) (b : P → ZMod 2) :
    0 ≤ binaryWeight q b := by
  unfold binaryWeight
  apply Finset.prod_nonneg
  intro p _
  split <;> positivity

theorem binaryPartition_pos (d : A →+ (P → ZMod 2)) (q : ℝ)
    (hq : 0 < q) (ω : P → ZMod 2) :
    0 < binaryPartition d q ω := by
  classical
  have hp (a : A) : 0 < binaryWeight q (ω + d a) := by
    unfold binaryWeight
    apply Finset.prod_pos
    intro p _
    split <;> positivity
  unfold binaryPartition
  exact Finset.sum_pos (fun a _ => hp a) ⟨0, Finset.mem_univ _⟩

/-- Exact finite positive-character expansion of the discrete Wilson weight.
For q = exp(-2γ), its factors are 1 for a good plaquette and q for a bad one. -/
theorem binaryWeight_expansion (q : ℝ) (b : P → ZMod 2) :
    binaryWeight q b = ∑ s ∈ (Finset.univ : Finset P).powerset,
      binaryCoefficient q s * binaryWord s b := by
  classical
  unfold binaryWeight
  calc
    _ = ∏ p : P, (((1-q)/2) * binarySign (b p) + (1+q)/2) := by
      apply Finset.prod_congr rfl
      intro p _
      by_cases h : b p = 0 <;> simp [binarySign, h] <;> ring
    _ = ∑ s ∈ (Finset.univ : Finset P).powerset,
        (∏ p ∈ s, ((1-q)/2) * binarySign (b p)) *
          ∏ _p ∈ (Finset.univ \ s), ((1+q)/2) :=
      Finset.prod_add (fun p => ((1-q)/2) * binarySign (b p))
        (fun _ => (1+q)/2) Finset.univ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.prod_mul_distrib, ← binaryWord_eq_prod]
      unfold binaryCoefficient
      ring

/-- The sum of a real binary character over a finite group is nonnegative:
it is the cardinality for the trivial character, and zero otherwise.
The zero case is proved by translation, not asserted as orthogonality. -/
theorem binaryCharacterSum_nonneg (d : A →+ (P → ZMod 2)) (s : Finset P) :
    0 ≤ ∑ a : A, binaryWord s (d a) := by
  classical
  let f : A → ℝ := fun a => binaryWord s (d a)
  change 0 ≤ ∑ a : A, f a
  by_cases h : ∀ a, f a = 1
  · exact Finset.sum_nonneg (fun a _ => by rw [h a]; norm_num)
  · push_neg at h
    obtain ⟨t, ht⟩ := h
    have ht' : f t = -1 := by
      have he : f t = 1 ∨ f t = -1 := by
        change binarySign (∑ p ∈ s, d t p) = 1 ∨
          binarySign (∑ p ∈ s, d t p) = -1
        unfold binarySign
        split <;> simp
      exact he.resolve_left ht
    have hadd (a : A) : f (a + t) = f a * f t := by
      simp only [f, map_add, binaryWord_add]
    have htranslate : (∑ a : A, f (a + t)) = ∑ a : A, f a :=
      Equiv.sum_comp (Equiv.addRight t) f
    have hneg : (∑ a : A, f (a + t)) = -(∑ a : A, f a) := by
      simp only [hadd, ht', mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith

theorem binaryPartition_expansion (d : A →+ (P → ZMod 2)) (q : ℝ)
    (ω : P → ZMod 2) :
    binaryPartition d q ω = ∑ s ∈ (Finset.univ : Finset P).powerset,
      (binaryCoefficient q s * binaryWord s ω) *
        ∑ a : A, binaryWord s (d a) := by
  classical
  unfold binaryPartition
  simp_rw [binaryWeight_expansion, binaryWord_add]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Finset.mul_sum, mul_assoc]

/-- All twists (including arbitrary nonclosed plaquette masks) are dominated
by the untwisted partition at the SAME coupling. This replaces the
cohomology-sector regrouping of the original Peierls proof. -/
theorem binaryPartition_twist_le (d : A →+ (P → ZMod 2)) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ω : P → ZMod 2) :
    binaryPartition d q ω ≤ binaryPartition d q 0 := by
  classical
  rw [binaryPartition_expansion, binaryPartition_expansion]
  apply Finset.sum_le_sum
  intro s _
  have hc : 0 ≤ binaryCoefficient q s := by
    unfold binaryCoefficient
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro p _
      linarith
    · apply Finset.prod_nonneg
      intro p _
      linarith
  have hz : binaryWord s (0 : P → ZMod 2) = 1 := by
    simp [binaryWord, binarySign]
  rw [hz]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (binaryWord_le_one s ω) hc)
    (binaryCharacterSum_nonneg d s)

/-- Indicator cochain of a plaquette set. -/
def binaryMask (Γ : Finset P) : P → ZMod 2 := by
  classical
  exact fun p => if p ∈ Γ then 1 else 0

/-- Removing a subset of the occupied plaquettes factors out its exact
Boltzmann cost. The changed twist may be arbitrary. -/
theorem binaryWeight_erase (q : ℝ) (b : P → ZMod 2) (Γ : Finset P)
    (hΓ : ∀ p ∈ Γ, b p ≠ 0) :
    binaryWeight q b = q ^ Γ.card * binaryWeight q (b + binaryMask Γ) := by
  classical
  have h1 : ∀ z : ZMod 2, z ≠ 0 → z + 1 = 0 := by decide
  have hcard : (∏ p : P, if p ∈ Γ then q else 1) = q ^ Γ.card := by
    calc
      _ = ∏ p ∈ Γ, (if p ∈ Γ then q else 1) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ Γ)
        intro p _ hp
        simp [hp]
      _ = ∏ _p ∈ Γ, q := by
        apply Finset.prod_congr rfl
        intro p hp
        simp [hp]
      _ = _ := by simp
  rw [← hcard]
  unfold binaryWeight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  by_cases hp : p ∈ Γ
  · have hz := hΓ p hp
    simp [binaryMask, hp, hz, h1 (b p) hz]
  · simp [binaryMask, hp]

/-- Peierls bound without independence or a cluster expansion.
Every configuration in the twisted sum need only contain ONE member of G.
Erasing that member changes the twist; character positivity bounds its
remaining partition sum by the original untwisted sum. -/
theorem binaryPartition_peierls (d : A →+ (P → ZMod 2)) (q : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (ω : P → ZMod 2)
    (G : Finset (Finset P))
    (hcover : ∀ a : A, ∃ Γ ∈ G, ∀ p ∈ Γ, (ω + d a) p ≠ 0) :
    binaryPartition d q ω ≤ (∑ Γ ∈ G, q ^ Γ.card) *
      binaryPartition d q 0 := by
  classical
  have hs (a : A) : binaryWeight q (ω + d a) ≤
      ∑ Γ ∈ G, q ^ Γ.card * binaryWeight q ((ω + binaryMask Γ) + d a) := by
    obtain ⟨Γ,hΓ,ha⟩ := hcover a
    rw [binaryWeight_erase q (ω + d a) Γ ha]
    have he : (ω + d a) + binaryMask Γ = (ω + binaryMask Γ) + d a := by
      abel
    rw [he]
    exact Finset.single_le_sum (fun (Δ : Finset P) _ =>
      mul_nonneg (pow_nonneg hq Δ.card)
        (binaryWeight_nonneg q hq ((ω + binaryMask Δ) + d a))) hΓ
  calc
    binaryPartition d q ω ≤ ∑ a : A,
        ∑ Γ ∈ G, q ^ Γ.card * binaryWeight q ((ω + binaryMask Γ) + d a) :=
      Finset.sum_le_sum (fun a _ => hs a)
    _ = ∑ Γ ∈ G, q ^ Γ.card * binaryPartition d q (ω + binaryMask Γ) := by
      rw [Finset.sum_comm]
      simp only [binaryPartition, Finset.mul_sum]
    _ ≤ ∑ Γ ∈ G, q ^ Γ.card * binaryPartition d q 0 := by
      apply Finset.sum_le_sum
      intro Γ _
      exact mul_le_mul_of_nonneg_left (binaryPartition_twist_le d q hq hq1 _)
        (pow_nonneg hq _)
    _ = _ := by rw [Finset.sum_mul]


/-- The precise finite counting step. If there are at most c*K^m candidate
components of size m, every component has size ≥ M, and K*q ≤ 1/2,
then their total weight is ≤ 2*c*(1/2)^M. The graph enumeration which
supplies hcount is separate from this weighted summation. -/
theorem binaryPeierls_countBound {P : Type*} [Fintype P] (G : Finset (Finset P)) (M : ℕ)
    (q K c : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hsmall : K*q ≤ 1/2) (hsize : ∀ Γ ∈ G, M ≤ Γ.card)
    (hcount : ∀ m : ℕ, ((G.filter fun Γ => Γ.card = m).card : ℝ) ≤ c*K^m) :
    (∑ Γ ∈ G, q ^ Γ.card) ≤ 2*c*(1/2 : ℝ)^M := by
  classical
  let n := Fintype.card P + 1
  have hmem (Γ : Finset P) (hΓ : Γ ∈ G) :
      Γ.card - M ∈ Finset.range n := by
    have h := Finset.card_le_univ Γ
    simp only [Finset.mem_range, n]
    omega
  have hsplit : (∑ Γ ∈ G, q ^ Γ.card) =
      ∑ m ∈ Finset.range n, ∑ Γ ∈ G.filter (fun Γ => Γ.card = M+m), q^(M+m) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro Γ hΓ
    symm
    have hmin := hsize Γ hΓ
    have he : M + (Γ.card-M) = Γ.card := by omega
    calc
      _ = (if Γ.card = M+(Γ.card-M) then q^(M+(Γ.card-M)) else 0) := by
        apply Finset.sum_eq_single (Γ.card-M)
        · intro m _ hm
          have hne : Γ.card ≠ M+m := by omega
          simp [hne]
        · intro hn
          exact (hn (hmem Γ hΓ)).elim
      _ = _ := by simp [he]
  rw [hsplit]
  calc
    _ ≤ ∑ m ∈ Finset.range n, c*(1/2 : ℝ)^(M+m) := by
      apply Finset.sum_le_sum
      intro m _
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (c*K^(M+m))*q^(M+m) :=
          mul_le_mul_of_nonneg_right (hcount (M+m)) (pow_nonneg hq _)
        _ = c*(K*q)^(M+m) := by rw [mul_pow] <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg hK hq) hsmall _) hc
    _ = c*(1/2 : ℝ)^M * (∑ m ∈ Finset.range n, (1/2 : ℝ)^m) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [pow_add, mul_assoc]
    _ ≤ c*(1/2 : ℝ)^M * 2 :=
      mul_le_mul_of_nonneg_left
        (sum_le_hasSum (Finset.range n) (fun m _ => by positivity) hasSum_geometric_two)
        (mul_nonneg hc (pow_nonneg (by norm_num) _))
    _ = _ := by ring

/-- Combine the proved domination/erasure and exact geometric summation
without any assumption of independent surfaces. -/
theorem binaryPartition_peierls_counted (d : A →+ (P → ZMod 2)) (q K c : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hsmall : K*q ≤ 1/2) (ω : P → ZMod 2) (G : Finset (Finset P)) (M : ℕ)
    (hcover : ∀ a : A, ∃ Γ ∈ G, ∀ p ∈ Γ, (ω + d a) p ≠ 0)
    (hsize : ∀ Γ ∈ G, M ≤ Γ.card)
    (hcount : ∀ m : ℕ, ((G.filter fun Γ => Γ.card = m).card : ℝ) ≤ c*K^m) :
    binaryPartition d q ω ≤ (2*c*(1/2 : ℝ)^M) * binaryPartition d q 0 := by
  have hp : 0 ≤ binaryPartition d q 0 := by
    unfold binaryPartition
    exact Finset.sum_nonneg (fun a _ => binaryWeight_nonneg q hq _)
  exact (binaryPartition_peierls d q hq hq1 ω G hcover).trans
    (mul_le_mul_of_nonneg_right
      (binaryPeierls_countBound G M q K c hq hK hc hsmall hsize hcount) hp)

end Binary

/-! ## Actual periodic cube curl and central seam -/

abbrev BinarySite (l : ℕ) := Axis → ZMod l
abbrev BinaryLink (l : ℕ) := BinarySite l × Axis
abbrev BinaryFace (l : ℕ) := BinarySite l × Directions

def binaryStep {l : ℕ} (i : Axis) : BinarySite l := Pi.single i 1

/-- The exact discrete Wilson plaquette: all four orientation signs coincide
in characteristic two. Its domain is the same link set as the cubic Wilson
configuration. -/
def binaryCurl (l : ℕ) :
    (BinaryLink l → ZMod 2) →+ (BinaryFace l → ZMod 2) where
  toFun U p :=
    U (p.1,p.2.val.1) + U (p.1 + binaryStep p.2.val.1,p.2.val.2) +
    U (p.1 + binaryStep p.2.val.2,p.2.val.1) + U (p.1,p.2.val.2)
  map_zero' := by funext p; simp
  map_add' U V := by
    funext p
    simp only [Pi.add_apply]
    abel

def binaryTimeFace : Directions :=
  ⟨(0, timeAxis), by decide⟩

def binaryPlaneSite {l : ℕ} (u v a b : ZMod l) : BinarySite l :=
  ![u,a,b,v]

theorem binaryPlaneSite_step_zero {l : ℕ} (u v a b : ZMod l) :
    binaryPlaneSite u v a b + binaryStep (0 : Axis) =
      binaryPlaneSite (u+1) v a b := by
  funext i
  fin_cases i <;> simp [binaryPlaneSite, binaryStep, Pi.add_apply, Pi.single_apply]

theorem binaryPlaneSite_step_time {l : ℕ} (u v a b : ZMod l) :
    binaryPlaneSite u v a b + binaryStep timeAxis =
      binaryPlaneSite u (v+1) a b := by
  funext i
  fin_cases i <;>
    simp [binaryPlaneSite, binaryStep, timeAxis, Pi.add_apply, Pi.single_apply]

/-- One time/spatial-plane flux at each of the two transverse coordinates. -/
def binaryPlaneFlux {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (a b : ZMod l) : ZMod 2 :=
  ∑ u : ZMod l, ∑ v : ZMod l, B (binaryPlaneSite u v a b, binaryTimeFace)

/-- Central seam: the (0,time) plaquette at the two chosen cut coordinates.
The remaining two coordinates are unrestricted. -/
def binaryCentralSeam (l : ℕ) : BinaryFace l → ZMod 2 :=
  fun p => if p.2 = binaryTimeFace ∧ p.1 0 = 0 ∧ p.1 timeAxis = -1 then 1 else 0

theorem binaryPlaneFlux_add {l : ℕ} [NeZero l]
    (B C : BinaryFace l → ZMod 2) (a b : ZMod l) :
    binaryPlaneFlux (B+C) a b = binaryPlaneFlux B a b + binaryPlaneFlux C a b := by
  simp only [binaryPlaneFlux, Pi.add_apply, Finset.sum_add_distrib]

/-- Exact curls have zero flux through every periodic (0,time) plane.
The two cancellations are justified by finite translation equivalences. -/
theorem binaryPlaneFlux_curl {l : ℕ} [NeZero l]
    (U : BinaryLink l → ZMod 2) (a b : ZMod l) :
    binaryPlaneFlux (binaryCurl l U) a b = 0 := by
  let f : ZMod l → ZMod l → ZMod 2 :=
    fun u v => U (binaryPlaneSite u v a b, 0)
  let h : ZMod l → ZMod l → ZMod 2 :=
    fun u v => U (binaryPlaneSite u v a b, timeAxis)
  have hlocal (u v : ZMod l) :
      binaryCurl l U (binaryPlaneSite u v a b, binaryTimeFace) =
        f u v + h (u+1) v + f u (v+1) + h u v := by
    change U (binaryPlaneSite u v a b, 0) +
      U (binaryPlaneSite u v a b + binaryStep 0,timeAxis) +
      U (binaryPlaneSite u v a b + binaryStep timeAxis,0) +
      U (binaryPlaneSite u v a b,timeAxis) = _
    rw [binaryPlaneSite_step_zero, binaryPlaneSite_step_time] <;> rfl
  have hu : (∑ u : ZMod l, ∑ v : ZMod l, h (u+1) v) =
      ∑ u : ZMod l, ∑ v : ZMod l, h u v :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod l)) (fun u => ∑ v : ZMod l, h u v)
  have hv (u : ZMod l) : (∑ v : ZMod l, f u (v+1)) =
      ∑ v : ZMod l, f u v := Equiv.sum_comp (Equiv.addRight (1 : ZMod l)) (f u)
  have htwo : ∀ z : ZMod 2, z+z = 0 := by decide
  unfold binaryPlaneFlux
  simp_rw [hlocal, Finset.sum_add_distrib, hu, hv]
  generalize (∑ u : ZMod l, ∑ v : ZMod l, f u v) = F
  generalize (∑ u : ZMod l, ∑ v : ZMod l, h u v) = H
  calc
    F + H + F + H = (F+F)+(H+H) := by abel
    _ = 0 := by rw [htwo, htwo, add_zero]

theorem binaryCentralSeam_flux {l : ℕ} [NeZero l] (a b : ZMod l) :
    binaryPlaneFlux (binaryCentralSeam l) a b = 1 := by
  classical
  have he (u v : ZMod l) :
      binaryCentralSeam l (binaryPlaneSite u v a b, binaryTimeFace) =
        if u = 0 then (if v = -1 then 1 else 0) else 0 := by
    by_cases hu : u = 0 <;> by_cases hv : v = -1 <;>
      simp [binaryCentralSeam, binaryPlaneSite, timeAxis, hu, hv]
  unfold binaryPlaneFlux
  simp_rw [he]
  have hinner (u : ZMod l) :
      (∑ v : ZMod l, if u = 0 then (if v = -1 then (1 : ZMod 2) else 0) else 0) =
        if u = 0 then 1 else 0 := by
    by_cases hu : u = 0 <;> simp [hu]
  simp_rw [hinner]
  simp

/-- The concrete seam changes the actual flux on ALL transverse planes. -/
theorem binaryTwistedCurl_flux {l : ℕ} [NeZero l]
    (U : BinaryLink l → ZMod 2) (a b : ZMod l) :
    binaryPlaneFlux (binaryCentralSeam l + binaryCurl l U) a b = 1 := by
  rw [binaryPlaneFlux_add, binaryCentralSeam_flux, binaryPlaneFlux_curl, add_zero]

/-- A binary plaquette field with nonzero flux on each parallel plane has
at least l² occupied plaquettes: choose one in each disjoint plane.
This also applies to a connected closed component once its translated
flux is proved constant. -/
theorem binaryFlux_area_lower {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2)
    (hflux : ∀ a b : ZMod l, binaryPlaneFlux B a b ≠ 0) :
    l^2 ≤ (Finset.univ.filter fun p : BinaryFace l => B p ≠ 0).card := by
  classical
  have hw (ab : ZMod l × ZMod l) :
      ∃ uv : ZMod l × ZMod l,
        B (binaryPlaneSite uv.1 uv.2 ab.1 ab.2, binaryTimeFace) ≠ 0 := by
    by_contra! hz
    have hzero : binaryPlaneFlux B ab.1 ab.2 = 0 := by
      unfold binaryPlaneFlux
      have hZ (u v : ZMod l) :
          B (binaryPlaneSite u v ab.1 ab.2, binaryTimeFace) = 0 := hz (u,v)
      simp only [hZ, Finset.sum_const_zero]
    exact hflux ab.1 ab.2 hzero
  let S := Finset.univ.filter fun p : BinaryFace l => B p ≠ 0
  let f : (ZMod l × ZMod l) → S := fun ab =>
    ⟨(binaryPlaneSite (Classical.choose (hw ab)).1
      (Classical.choose (hw ab)).2 ab.1 ab.2, binaryTimeFace),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec (hw ab)⟩⟩
  have hinj : Function.Injective f := by
    intro ab cd he
    have hh := congrArg Subtype.val he
    have hsite := congrArg Prod.fst hh
    have h1 := congrFun hsite (1 : Axis)
    have h2 := congrFun hsite (2 : Axis)
    apply Prod.ext
    · simpa [f, binaryPlaneSite] using h1
    · simpa [f, binaryPlaneSite] using h2
  have hc := Fintype.card_le_of_injective f hinj
  change l^2 ≤ S.card
  simpa only [Fintype.card_prod, ZMod.card, Fintype.card_coe, pow_two] using hc

/-- Sum the local closed-cube law between two parallel planes. The other
four faces occur in translated pairs and cancel under the periodic sums.
The cube-law hypothesis is stated explicitly, so it may be instantiated
on a closed connected component, not just on an exact curl. -/
theorem binaryPlaneFlux_transport {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (a b c d : ZMod l)
    (f h : ZMod l → ZMod l → ZMod 2)
    (hcube : ∀ u v : ZMod l,
      B (binaryPlaneSite u v a b, binaryTimeFace) +
      B (binaryPlaneSite u v c d, binaryTimeFace) +
      f u v + f u (v+1) + h u v + h (u+1) v = 0) :
    binaryPlaneFlux B a b = binaryPlaneFlux B c d := by
  have hv (u : ZMod l) : (∑ v : ZMod l, f u (v+1)) =
      ∑ v : ZMod l, f u v := Equiv.sum_comp (Equiv.addRight (1 : ZMod l)) (f u)
  have hu : (∑ u : ZMod l, ∑ v : ZMod l, h (u+1) v) =
      ∑ u : ZMod l, ∑ v : ZMod l, h u v :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod l)) (fun u => ∑ v : ZMod l, h u v)
  have hs : (∑ u : ZMod l, ∑ v : ZMod l,
      (B (binaryPlaneSite u v a b, binaryTimeFace) +
       B (binaryPlaneSite u v c d, binaryTimeFace) +
       f u v + f u (v+1) + h u v + h (u+1) v)) = 0 := by
    simp only [hcube, Finset.sum_const_zero]
  simp_rw [Finset.sum_add_distrib, hv, hu] at hs
  let F := ∑ u : ZMod l, ∑ v : ZMod l, f u v
  let H := ∑ u : ZMod l, ∑ v : ZMod l, h u v
  change binaryPlaneFlux B a b + binaryPlaneFlux B c d + F+F+H+H = 0 at hs
  have htwo : ∀ z : ZMod 2, z+z=0 := by decide
  have hpair : binaryPlaneFlux B a b + binaryPlaneFlux B c d = 0 := by
    calc
      _ = (binaryPlaneFlux B a b + binaryPlaneFlux B c d)+(F+F)+(H+H) := by
        simp [htwo F, htwo H]
      _ = _ := by
        calc
          _ = binaryPlaneFlux B a b + binaryPlaneFlux B c d + F+F+H+H := by abel
          _ = 0 := hs
  have hchar : ∀ x y : ZMod 2, x+y=0 → x=y := by decide
  exact hchar _ _ hpair

/-- Local constancy in each transverse direction propagates to all planes,
because a cyclic coordinate is generated by its unit step. -/
theorem binaryFlux_area_of_translates {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2)
    (h₁ : ∀ a b : ZMod l, binaryPlaneFlux B a b = binaryPlaneFlux B (a+1) b)
    (h₂ : ∀ a b : ZMod l, binaryPlaneFlux B a b = binaryPlaneFlux B a (b+1))
    (hn : binaryPlaneFlux B 0 0 ≠ 0) :
    l^2 ≤ (Finset.univ.filter fun p : BinaryFace l => B p ≠ 0).card := by
  have he₁ (n : ℕ) (b : ZMod l) :
      binaryPlaneFlux B 0 b = binaryPlaneFlux B (n : ZMod l) b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans (h₁ (n : ZMod l) b)
  have he₂ (n : ℕ) :
      binaryPlaneFlux B 0 0 = binaryPlaneFlux B 0 (n : ZMod l) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact ih.trans (h₂ 0 (n : ZMod l))
  apply binaryFlux_area_lower
  intro a b hab
  have ha := he₁ a.val b
  have hb := he₂ b.val
  rw [ZMod.natCast_zmod_val] at ha hb
  exact hn (hb.trans (ha.trans hab))

theorem binaryTwistedCurl_area_lower {l : ℕ} [NeZero l]
    (U : BinaryLink l → ZMod 2) :
    l^2 ≤ (Finset.univ.filter fun p : BinaryFace l =>
      (binaryCentralSeam l + binaryCurl l U) p ≠ 0).card :=
  binaryFlux_area_lower _ (fun a b => by rw [binaryTwistedCurl_flux] <;> decide)

/-! ## Two-sector trace inequality and the actual four-axis defect -/

/-- Squares of nonnegative summable weights in each of two sectors are
bounded by the squares of their respective total weights. No countability
or finite rank hypothesis is needed. -/
theorem binarySector_traceSquare_le {ι : Type*} (x : ι → ℝ) (sgn : ι → Bool)
    (S R Q : ℝ) (hn : ∀ i, 0 ≤ x i)
    (hp : HasSum (fun i => if sgn i then x i else 0) ((S+R)/2))
    (hm : HasSum (fun i => if sgn i then 0 else x i) ((S-R)/2))
    (hq : HasSum (fun i => x i ^ 2) Q) :
    Q ≤ (S^2+R^2)/2 := by
  have hplus (i : ι) : 0 ≤ (if sgn i then x i else 0) := by
    split <;> simp [hn i]
  have hminus (i : ι) : 0 ≤ (if sgn i then 0 else x i) := by
    split <;> simp [hn i]
  have hle : Q ≤ ((S+R)/2)*((S+R)/2) + ((S-R)/2)*((S-R)/2) := by
    apply hasSum_le _ hq ((hp.mul_left ((S+R)/2)).add
      (hm.mul_left ((S-R)/2)))
    intro i
    by_cases h : sgn i
    · have hi := le_hasSum hp i (fun k _ => hplus k)
      simp only [h, if_true] at hi
      simp only [h, if_true, mul_zero, add_zero, pow_two]
      exact mul_le_mul_of_nonneg_right hi (hn i)
    · have hi := le_hasSum hm i (fun k _ => hminus k)
      have hi' : x i ≤ (S-R)/2 := by simpa [h] using hi
      simpa [h, pow_two] using mul_le_mul_of_nonneg_right hi' (hn i)
  calc
    Q ≤ _ := hle
    _ = _ := by ring

/-- A small twisted trace ratio forces a fixed positive defect in the
ACTUAL Wilson theory, via the already verified four-axis comparison.
The sector sums are explicit inputs; this is NOT a claim they have been
identified with any particular central twist yet. -/
theorem wilsonDefect_gt_seed_of_binarySectors {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (x : ι → ℝ) (sgn : ι → Bool) (R : ℝ)
    (hn : ∀ i, 0 ≤ x i)
    (hp : HasSum (fun i => if sgn i then x i else 0)
      ((wilsonTransferTraceMoment C N p (cubeSides l) l.val + R)/2))
    (hm : HasSum (fun i => if sgn i then 0 else x i)
      ((wilsonTransferTraceMoment C N p (cubeSides l) l.val - R)/2))
    (hq : HasSum (fun i => x i ^ 2)
      (wilsonTransferTraceMoment C N p (cubeSides l) (l.val*2)))
    (hR : |R| ≤ wilsonTransferTraceMoment C N p (cubeSides l) l.val / 2) :
    (1/4096 : ℝ) < wilsonDefect C N p l := by
  let S := wilsonTransferTraceMoment C N p (cubeSides l) l.val
  let Q := wilsonTransferTraceMoment C N p (cubeSides l) (l.val*2)
  have hS : 0 < S := wilsonTransferTraceMoment_pos C N p (cubeSides l) hβ
    l.val l.pos
  have hQ : 0 < Q := wilsonTransferTraceMoment_pos C N p (cubeSides l) hβ
    (l.val*2) (by positivity)
  have hsq : Q ≤ (S^2+R^2)/2 := binarySector_traceSquare_le x sgn S R Q hn hp hm hq
  have hR' : |R| ≤ S/2 := hR
  have hr2 : R^2 ≤ (S/2)^2 := by
    calc
      R^2 = |R|^2 := by rw [sq_abs]
      _ ≤ (S/2)^2 := pow_le_pow_left₀ (abs_nonneg _) hR' 2
  have hbound : Q ≤ 5/8*S^2 := by nlinarith only [hsq, hr2]
  have hratio : (3/2 : ℝ) ≤ S^2/Q := by
    apply (le_div_iff₀ hQ).2
    nlinarith [sq_nonneg S]
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 3/2) hratio
  have hD := wilsonDefect_ge_traceLog_of_beta_nonneg C N p l hβ
  change 8*Real.log (S^2/Q) ≤ wilsonDefect C N p l at hD
  have hloglower := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2/3)
  have he : Real.log (2/3 : ℝ) = -Real.log (3/2 : ℝ) := by
    rw [show (2/3 : ℝ) = (3/2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [he] at hloglower
  linarith

end TopologicalSeed
end YangMills

#print axioms YangMills.TopologicalSeed.binarySign_add
#print axioms YangMills.TopologicalSeed.binaryWord_eq_prod
#print axioms YangMills.TopologicalSeed.binaryWord_add
#print axioms YangMills.TopologicalSeed.binaryWord_le_one
#print axioms YangMills.TopologicalSeed.binaryWeight_nonneg
#print axioms YangMills.TopologicalSeed.binaryPartition_pos
#print axioms YangMills.TopologicalSeed.binaryWeight_expansion
#print axioms YangMills.TopologicalSeed.binaryCharacterSum_nonneg
#print axioms YangMills.TopologicalSeed.binaryPartition_expansion
#print axioms YangMills.TopologicalSeed.binaryPartition_twist_le
#print axioms YangMills.TopologicalSeed.binaryWeight_erase
#print axioms YangMills.TopologicalSeed.binaryPartition_peierls
#print axioms YangMills.TopologicalSeed.binaryPeierls_countBound
#print axioms YangMills.TopologicalSeed.binaryPartition_peierls_counted
#print axioms YangMills.TopologicalSeed.binaryCurl
#print axioms YangMills.TopologicalSeed.binaryPlaneSite_step_zero
#print axioms YangMills.TopologicalSeed.binaryPlaneSite_step_time
#print axioms YangMills.TopologicalSeed.binaryPlaneFlux_add
#print axioms YangMills.TopologicalSeed.binaryPlaneFlux_curl
#print axioms YangMills.TopologicalSeed.binaryCentralSeam_flux
#print axioms YangMills.TopologicalSeed.binaryTwistedCurl_flux
#print axioms YangMills.TopologicalSeed.binaryFlux_area_lower
#print axioms YangMills.TopologicalSeed.binaryPlaneFlux_transport
#print axioms YangMills.TopologicalSeed.binaryFlux_area_of_translates
#print axioms YangMills.TopologicalSeed.binaryTwistedCurl_area_lower
#print axioms YangMills.TopologicalSeed.binarySector_traceSquare_le
#print axioms YangMills.TopologicalSeed.wilsonDefect_gt_seed_of_binarySectors
