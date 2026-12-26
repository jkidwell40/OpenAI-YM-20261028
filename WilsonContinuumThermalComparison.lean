import WilsonContinuumUncentered

/-!
# Stage 9E — Periodic inserted trace versus the leading-vector diagonal

Compilation candidate based on verified Stage 9D commit
c8516fd8fd290bb72ebed0177c04b78d157eb7ac (488 axiom reports).

For nonnegative normalized eigenvalues r, a leading vector g with r_g=1,
and a bounded insertion B, the inserted periodic basis trace is compared
with the uncentered diagonal of B g. Both the individual gap bound
and the total excited trace weight at the FULL period are used.
No shortened-period trace estimate is assumed.

This is not yet identification of the public smeared Wilson correlators
with inserted traces. In particular, uniform control of the cutoff-
dependent field insertion and the selected continuum limits is not
established by this checkpoint.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 8000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped Topology BigOperators InnerProductSpace ComplexConjugate

/-- Two excited eigenvalues can be estimated by the full-period powers,
without a trace estimate at either of the two shorter time intervals. -/
theorem transferMixedPowers_le_fullPowers (x y : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (a n : ℕ) :
    x^a * y^n ≤ x^(a+n) + y^(a+n) := by
  rcases le_total x y with h | h
  · calc
      _ ≤ y^a * y^n := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx h a) (pow_nonneg hy n)
      _ = y^(a+n) := (pow_add y a n).symm
      _ ≤ _ := le_add_of_nonneg_left (pow_nonneg hx _)
  · calc
      _ ≤ x^a * x^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hy h n) (pow_nonneg hx a)
      _ = x^(a+n) := (pow_add x a n).symm
      _ ≤ _ := le_add_of_nonneg_right (pow_nonneg hy _)

/-- A bounded nonnegative family times a nonnegative summable weight. -/
theorem transferWeightedSum_le {I : Type*} (x R : I → ℝ) (X M : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hX : HasSum x X)
    (hR : ∀ i, 0 ≤ R i) (hb : ∀ i, R i ≤ M) :
    ∃ S : ℝ, HasSum (fun i => x i * R i) S ∧ S ≤ X*M := by
  have hs : Summable (fun i => x i * R i) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hx i) (hR i))
      (fun i => mul_le_mul_of_nonneg_left (hb i) (hx i))
      (hX.mul_right M).summable
  refine ⟨_, hs.hasSum, ?_⟩
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hb i) (hx i))
    hs.hasSum (hX.mul_right M)

/-- Sum over the column-weighted matrix, using actual convergence
and the column bound. -/
theorem transferWeightedColumns_hasSum {I J : Type*}
    (W : I → J → ℝ) (Q : J → ℝ) (x : J → ℝ) (X M : ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hQ : ∀ j, HasSum (fun i => W i j) (Q j))
    (hb : ∀ j, Q j ≤ M) (hx : ∀ j, 0 ≤ x j) (hX : HasSum x X) :
    ∃ S : ℝ, HasSum (fun i => ∑' j, x j * W i j) S ∧
      S ≤ X*M ∧ ∀ i, HasSum (fun j => x j * W i j) (∑' j, x j * W i j) := by
  have hq (j : J) : 0 ≤ Q j := by
    have h := hQ j
    rw [← h.tsum_eq]
    exact tsum_nonneg (fun i => hw i j)
  have hentry (i : I) (j : J) : W i j ≤ M :=
    (le_hasSum (hQ j) i (fun k _ => hw k j)).trans (hb j)
  have hs (i : I) : Summable (fun j => x j * W i j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hx j) (hw i j))
      (fun j => mul_le_mul_of_nonneg_left (hentry i j) (hx j))
      (hX.mul_right M).summable
  obtain ⟨S,hS,hSb⟩ := transferWeightedSum_le x Q X M hx hX hq hb
  refine ⟨S, ?_, hSb, fun i => (hs i).hasSum⟩
  exact transferHasSum_swap_nonneg (fun j i => x j * W i j)
    (fun j => x j * Q j) (fun i => ∑' j, x j * W i j) S
    (fun j i => mul_nonneg (hx j) (hw i j))
    (fun j => (hQ j).mul_left (x j)) hS (fun i => (hs i).hasSum)

/-- The full excited-row contribution, summed over all modes.
The coefficient matrix has uniformly bounded row and column sums.
F is the sum of the time-n weighted row, before the outer time-a power. -/
theorem transferThermalRows_hasSum {I : Type*}
    (r : I → ℝ) (g : I) (a n : ℕ) (Z D M : ℝ)
    (W : I → I → ℝ) (R Q F : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hg : r g = 1)
    (hZ : HasSum (fun i => r i^(a+n)) Z)
    (hD : 0 ≤ D) (hdec : ∀ i, i ≠ g → r i^a ≤ D)
    (hM : 0 ≤ M) (hw : ∀ i j, 0 ≤ W i j)
    (hR : ∀ i, HasSum (W i) (R i)) (hRb : ∀ i, R i ≤ M)
    (hQ : ∀ j, HasSum (fun i => W i j) (Q j)) (hQb : ∀ j, Q j ≤ M)
    (hF : ∀ i, HasSum (fun j => W i j * r j^n) (F i)) :
    ∃ S : ℝ, HasSum (fun i => r i^a * F i) S ∧
      1 ≤ Z ∧ 0 ≤ F g ∧ F g ≤ M ∧
      0 ≤ S - F g ∧ S - F g ≤ M * (D + 2*(Z-1)) := by
  classical
  let x : I → ℝ := fun i => if i = g then 0 else r i^(a+n)
  have hx : ∀ i, 0 ≤ x i := by
    intro i
    by_cases h : i = g <;> simp [x, h, pow_nonneg (hr i)]
  have hX : HasSum x (Z-1) := by
    have h := hasSum_ite_sub_hasSum hZ g
    simpa only [x, hg, one_pow] using h
  have hZ1 : 1 ≤ Z := by
    simpa only [hg, one_pow] using
      (le_hasSum hZ g (fun i _ => pow_nonneg (hr i) (a+n)))
  have hRn (i : I) : 0 ≤ R i := by
    rw [← (hR i).tsum_eq]
    exact tsum_nonneg (hw i)
  have hFn (i : I) : 0 ≤ F i := by
    rw [← (hF i).tsum_eq]
    exact tsum_nonneg (fun j => mul_nonneg (hw i j) (pow_nonneg (hr j) n))
  have hFb (i : I) : F i ≤ R i := by
    apply hasSum_le _ (hF i) (hR i)
    intro j
    have hp : r j^n ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hr j) (hr1 j) n
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (hw i j)
  let E : I → ℝ := fun i => if i = g then 0 else r i^a * F i
  have hEn (i : I) : 0 ≤ E i := by
    by_cases h : i = g
    · simp [E, h]
    · simpa only [E, if_neg h] using mul_nonneg (pow_nonneg (hr i) a) (hFn i)
  obtain ⟨S1,hS1,hS1b⟩ := transferWeightedSum_le x R (Z-1) M hx hX hRn hRb
  obtain ⟨S2,hS2,hS2b,hS2row⟩ :=
    transferWeightedColumns_hasSum W Q x (Z-1) M hw hQ hQb hx hX
  have hrow (i : I) : E i ≤ D * W i g + x i * R i + (∑' j, x j * W i j) := by
    have h0 : HasSum (fun j => if j = g then D * W i g else 0) (D * W i g) :=
      hasSum_ite_eq g (D * W i g)
    have hmajor := (h0.add ((hR i).mul_left (x i))).add (hS2row i)
    have hminor : HasSum (fun j => if i = g then 0 else r i^a * (W i j * r j^n))
        (E i) := by
      by_cases h : i = g
      · simp [E, h]
      · simpa only [E, if_neg h] using (hF i).mul_left (r i^a)
    apply hasSum_le _ hminor hmajor
    intro j
    change (if i = g then 0 else r i^a * (W i j * r j^n)) ≤
      (if j = g then D * W i g else 0) + x i * W i j + x j * W i j
    have ht (k : I) : 0 ≤ x k * W i j := mul_nonneg (hx k) (hw i j)
    by_cases hi : i = g
    · rw [if_pos hi]
      by_cases hj : j = g
      · subst j
        rw [if_pos rfl]
        exact add_nonneg (add_nonneg (mul_nonneg hD (hw i g)) (ht i)) (ht g)
      · rw [if_neg hj, zero_add]
        exact add_nonneg (ht i) (ht j)
    · rw [if_neg hi]
      by_cases hj : j = g
      · subst j
        rw [if_pos rfl, hg, one_pow, mul_one]
        have h := mul_le_mul_of_nonneg_right (hdec i hi) (hw i g)
        linarith only [h, ht i, ht g]
      · rw [if_neg hj, zero_add]
        simp only [x, if_neg hi, if_neg hj]
        calc
          _ = (r i^a * r j^n) * W i j := by ring
          _ ≤ (r i^(a+n) + r j^(a+n)) * W i j :=
            mul_le_mul_of_nonneg_right
              (transferMixedPowers_le_fullPowers (r i) (r j) (hr i) (hr j) a n) (hw i j)
          _ = _ := by ring
  have hmajor := (((hQ g).mul_left D).add hS1).add hS2
  have hEs : Summable E := Summable.of_nonneg_of_le hEn hrow hmajor.summable
  have hEb : (∑' i, E i) ≤ D * Q g + S1 + S2 :=
    hasSum_le hrow hEs.hasSum hmajor
  have hE0 : 0 ≤ ∑' i, E i := tsum_nonneg hEn
  have htotal : HasSum (fun i => r i^a * F i) (F g + ∑' i, E i) := by
    have hs := (hasSum_ite_eq g (F g)).add hEs.hasSum
    have heq : (fun i => (if i = g then F g else 0) + E i) = (fun i => r i^a * F i) := by
      funext i
      by_cases hi : i = g
      · subst i
        simp [E, hg]
      · simp [E, hi]
    rw [heq] at hs
    exact hs
  refine ⟨_, htotal, hZ1, hFn g, (hFb g).trans (hRb g), ?_, ?_⟩
  · linarith only [hE0]
  · have hDq := mul_le_mul_of_nonneg_left (hQb g) hD
    nlinarith only [hEb, hDq, hS1b, hS2b, show
      D*M + (Z-1)*M + (Z-1)*M = M*(D+2*(Z-1)) by ring]

/-- Divide by the actual normalized partition trace. The lower error
uses the trace excess; the upper error uses the excited numerator. -/
theorem transferThermalNormalizedError_le (S F Z D M : ℝ)
    (hZ : 1 ≤ Z) (hF : 0 ≤ F) (hFM : F ≤ M)
    (hD : 0 ≤ D) (hS : 0 ≤ S-F) (hSb : S-F ≤ M*(D+2*(Z-1))) :
    |S/Z-F| ≤ M*(D+2*(Z-1)) := by
  have hM : 0 ≤ M := hF.trans hFM
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hZn : 0 ≤ Z-1 := sub_nonneg.mpr hZ
  have hS0 : 0 ≤ S := by linarith only [hF,hS]
  have hupper : S/Z-F ≤ M*(D+2*(Z-1)) := by
    have h := div_le_self hS0 hZ
    linarith only [h,hSb]
  have hlower : F-S/Z ≤ M*(Z-1) := by
    calc
      _ = (F*Z-S)/Z := by field_simp [ne_of_gt hZp] <;> ring
      _ ≤ (F*(Z-1))/Z := by
        apply div_le_div_of_nonneg_right _ hZp.le
        nlinarith only [hS]
      _ ≤ F*(Z-1) := div_le_self (mul_nonneg hF hZn) hZ
      _ ≤ _ := mul_le_mul_of_nonneg_right hFM hZn
  have hb : M*(Z-1) ≤ M*(D+2*(Z-1)) := by
    apply mul_le_mul_of_nonneg_left _ hM
    linarith only [hD,hZn]
  exact abs_le.mpr ⟨by linarith only [hlower,hb], hupper⟩

/-! ## Actual bounded insertions in the Hilbert-space operator -/

/-- The real basis trace of the inserted product, expressed by its
time-a eigenvalue factors and the actual Stage 9D diagonals. -/
def transferThermalBasisNumerator {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ) (a n : ℕ) : ℝ :=
  ∑' i, r i^a * transferUncenteredDiagonal P (B (b i)) n

/-- A genuine full-basis inserted trace and its quantitative error
relative to the leading-vector uncentered diagonal. -/
theorem transferThermalBasisNumerator_compare {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ) (g : I)
    (a n : ℕ) (Z D : ℝ)
    (he : ∀ i, P (b i) = (r i : ℂ) • b i)
    (hr : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hg : r g = 1)
    (hZ : HasSum (fun i => r i^(a+n)) Z)
    (hD : 0 ≤ D) (hdec : ∀ i, i ≠ g → r i^a ≤ D) :
    HasSum (fun i => (inner ℂ (b i) (B.adjoint ((P^n) (B ((P^a) (b i)))))).re)
      (transferThermalBasisNumerator P B b r a n) ∧
    |transferThermalBasisNumerator P B b r a n/Z -
      transferUncenteredDiagonal P (B (b g)) n| ≤ ‖B‖^2 * (D+2*(Z-1)) := by
  let W : I → I → ℝ := fun i j => ‖inner ℂ (b j) (B (b i))‖^2
  let R : I → ℝ := fun i => ‖B (b i)‖^2
  let Q : I → ℝ := fun j => ‖B.adjoint (b j)‖^2
  let F : I → ℝ := fun i => transferUncenteredDiagonal P (B (b i)) n
  have hR (i : I) : HasSum (W i) (R i) := by
    have h := transferUncenteredDiagonal_hasSum P b r he (B (b i)) 0
    have hself : (inner ℂ (B (b i)) (B (b i))).re = ‖B (b i)‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (B (b i))).symm
    simpa only [W, R, pow_zero, mul_one, transferUncenteredDiagonal,
      one_apply_eq_self, hself] using h
  have hQ (j : I) : HasSum (fun i => W i j) (Q j) := by
    simpa only [W, Q, ← B.adjoint_inner_left] using
      transferHilbertBasis_hasSum_inner_norm_sq b (B.adjoint (b j))
  have hRb (i : I) : R i ≤ ‖B‖^2 := by
    have h := B.le_opNorm (b i)
    rw [b.orthonormal.norm_eq_one i, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hQb (j : I) : Q j ≤ ‖B‖^2 := by
    have h := B.adjoint.le_opNorm (b j)
    rw [b.orthonormal.norm_eq_one j, mul_one, LinearIsometryEquiv.norm_map] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hF (i : I) : HasSum (fun j => W i j * r j^n) (F i) :=
    transferUncenteredDiagonal_hasSum P b r he (B (b i)) n
  obtain ⟨S,hS,hZ1,hF0,hFM,hS0,hSb⟩ :=
    transferThermalRows_hasSum r g a n Z D (‖B‖^2) W R Q F hr hr1 hg hZ hD hdec
      (sq_nonneg _) (fun i j => sq_nonneg _) hR hRb hQ hQb hF
  have hS_eq : transferThermalBasisNumerator P B b r a n = S := hS.tsum_eq
  constructor
  · rw [hS_eq]
    have hterm (i : I) : (inner ℂ (b i) (B.adjoint ((P^n) (B ((P^a) (b i)))))).re =
        r i^a * F i := by
      rw [transferEigenvector_pow P (b i) (r i : ℂ) (he i) a,
        map_smul, map_smul, map_smul, inner_smul_right, ← Complex.ofReal_pow,
        B.adjoint_inner_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] <;> rfl
    simpa only [hterm] using hS
  · rw [hS_eq]
    exact transferThermalNormalizedError_le S (F g) Z D (‖B‖^2) hZ1 hF0 hFM hD hS0 hSb

/-! ## The actual Wilson operator at the public period -/

/-- An actual normalized Wilson eigenbasis obeys the inserted trace
comparison whenever the physical defect threshold is satisfied.
The estimate uses the known full-period trace excess, not an assumed
trace bound at a or n. The insertion may depend on the lattice. -/
theorem wilsonTransfer_public_thermalComparison_of_defect {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (m : ℝ) (hm : 0 < m)
    (hβ : 0 ≤ C.beta N p)
    (hD : wilsonDefect C N p (C.period p * C.denominator N) ≤
      transferPhysicalDefectThreshold m ((C.period p).val : ℝ)) :
    let l : ℕ+ := C.period p * C.denominator N
    ∃ (I : Type) (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides l)))
      (ev : I → ℝ) (i : I),
      (∀ j, 0 ≤ ev j) ∧
      (∀ j, wilsonTransferOperator C N p (cubeSides l) (b j) = (ev j : ℂ) • b j) ∧
      0 < ev i ∧ (∀ j, ev j ≤ ev i) ∧
      ∀ (B : WilsonTransferL2 C (cubeSides l) →L[ℂ] WilsonTransferL2 C (cubeSides l))
        (a n : ℕ), a+n = l.val →
        let P := wilsonNormalizedTransfer C N p (ev i)
        let r : I → ℝ := fun j => ev j / ev i
        let Z := wilsonTransferTraceMoment C N p (cubeSides l) l.val / (ev i)^l.val
        HasSum (fun j => (inner ℂ (b j) (B.adjoint ((P^n) (B ((P^a) (b j)))))).re)
          (transferThermalBasisNumerator P B b r a n) ∧
        |transferThermalBasisNumerator P B b r a n/Z -
          transferUncenteredDiagonal P (B (b i)) n| ≤
          ‖B‖^2 * (Real.exp (-m*((a : ℝ)*C.mesh N)) +
            2*Real.exp (-m*((C.period p).val : ℝ))) := by
  let l : ℕ+ := C.period p * C.denominator N
  obtain ⟨I,b,ev,i,hn,he,hi,hmax,_,_,hpow,htrace⟩ :=
    wilsonTransferOperator_public_spectralDecayAt_of_defect C N p m hm hβ hD
  refine ⟨I,b,ev,i,hn,he,hi,hmax,?_⟩
  intro B a n hperiod
  dsimp only
  let P := wilsonNormalizedTransfer C N p (ev i)
  let r : I → ℝ := fun j => ev j / ev i
  let Z := wilsonTransferTraceMoment C N p (cubeSides l) l.val / (ev i)^l.val
  have hr : ∀ j, 0 ≤ r j := fun j => div_nonneg (hn j) hi.le
  have hr1 : ∀ j, r j ≤ 1 := fun j => (div_le_one hi).mpr (hmax j)
  have hri : r i = 1 := div_self (ne_of_gt hi)
  have hPe (j : I) : P (b j) = (r j : ℂ) • b j :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev j) (b j) (he j)
  have hZ : HasSum (fun j => r j^(a+n)) Z := by
    rw [hperiod]
    have hs := (wilsonTransferTraceMoment_eigenvalue_hasSum C N p (cubeSides l)
      hβ b ev he l.val l.pos).div_const ((ev i)^l.val)
    simpa only [r, div_pow, Z] using hs
  obtain ⟨hs,hb⟩ := transferThermalBasisNumerator_compare P B b r i a n Z
    (Real.exp (-m*((a : ℝ)*C.mesh N))) hPe hr hr1 hri hZ
    (Real.exp_pos _).le (fun j hj => hpow j hj a)
  refine ⟨hs,hb.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change Z-1 ≤ Real.exp (-m*((C.period p).val : ℝ)) at htrace
  linarith only [htrace]

end YangMills

#print axioms YangMills.transferMixedPowers_le_fullPowers
#print axioms YangMills.transferWeightedSum_le
#print axioms YangMills.transferWeightedColumns_hasSum
#print axioms YangMills.transferThermalRows_hasSum
#print axioms YangMills.transferThermalNormalizedError_le
#print axioms YangMills.transferThermalBasisNumerator
#print axioms YangMills.transferThermalBasisNumerator_compare
#print axioms YangMills.wilsonTransfer_public_thermalComparison_of_defect
