import WilsonContinuumAnchoredPair

/-!
# Stage 9N — Thermal comparison by a four-mark transfer moment

Verified baseline: 93ddb52714ba1d75b9f9f493ee1d32994c7ec27f (617 reports).

Use the same positive transfer operator, coupling and FULL partition
trace for both a two-mark and a four-mark reading. For the latter, use
two copies of G = B* P^n B with unmarked gaps c,d. The lengths obey
L + c + d = 2*a, where a is the exterior gap in the original two-mark
reading and L is the full period. This is essential to the estimate.

For Z the normalized partition trace and Q the normalized nonnegative
four-mark operator trace, Z - 1 <= eta^2 implies the thermal comparison
error <= eta*(1+Q), with 0 < eta <= 1. The bound is independent of a
uniform supremum norm of the mark. Finite-cutoff boundedness is used
only for summability. The seed gives eta = exp(-m*physicalPeriod/2).

This file does NOT identify Q with a public smeared four-mark moment
or prove boundedness of Q along the public extraction. It is an actual
operator trace, not an arbitrary moment postulate. The remaining
coordinate / limiting identification and uniform seed are unproved.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal

/-- Weighted Young inequality, without division by an eigenvalue.
In particular this applies to zero eigenvalues. -/
theorem transferThermalMomentYoung (x y z eta : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hη : 0 < eta)
    (hxy : x^2 = y*z) :
    2*eta*x ≤ y + eta^2*z := by
  have hs : (y + eta^2*z)^2 =
      (2*eta*x)^2 + (y - eta^2*z)^2 := by
    calc
      _ = (2*eta*x)^2 + (y - eta^2*z)^2 + 4*eta^2*(y*z-x^2) := by ring
      _ = _ := by rw [hxy]; ring
  have hnon : 0 ≤ y + eta^2*z := add_nonneg hy (mul_nonneg (sq_nonneg _) hz)
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (hnon.trans_lt h) hnon)
  nlinarith only [hp, hs, sq_nonneg (y - eta^2*z)]

/-- A full-period trace controls the excited numerator by a weighted
second moment of the diagonal, not by its maximum. The coefficient
eta may be chosen as a square root of the full-period trace excess
or any larger positive number at most one. -/
theorem transferThermalMomentScalarComparison {I : Type*}
    (r f : I → ℝ) (i : I) (L a s : ℕ) (Z E V Q eta : ℝ)
    (hr : ∀ j, 0 ≤ r j) (hi : r i = 1) (hf : ∀ j, 0 ≤ f j)
    (hL : L+s = 2*a)
    (hZ : HasSum (fun j => (r j)^L) Z)
    (hE : HasSum (fun j => (r j)^a * f j) (Z*E))
    (hV : HasSum (fun j => (r j)^s * (f j)^2) V)
    (hQ : 0 ≤ Q) (hVQ : V ≤ Z*Q)
    (hη : 0 < eta) (hη1 : eta ≤ 1) (hTail : Z-1 ≤ eta^2) :
    |E-f i| ≤ eta*(1+Q) := by
  classical
  let X : I → ℝ := fun j => if j = i then 0 else (r j)^a * f j
  let Y : I → ℝ := fun j => if j = i then 0 else (r j)^L
  have hZ1 : 1 ≤ Z := by
    simpa only [hi, one_pow] using
      (le_hasSum hZ i (fun j _ => pow_nonneg (hr j) _))
  have hZp : 0 < Z := zero_lt_one.trans_le hZ1
  have hX : HasSum X (Z*E-f i) := by
    have h := hasSum_ite_sub_hasSum hE i
    simpa only [X, hi, one_pow, one_mul] using h
  have hY : HasSum Y (Z-1) := by
    have h := hasSum_ite_sub_hasSum hZ i
    simpa only [Y, hi, one_pow] using h
  have hX0 : 0 ≤ Z*E-f i := by
    rw [← hX.tsum_eq]
    apply tsum_nonneg
    intro j
    dsimp [X]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (hr j) _) (hf j)
  have hfi2 : (f i)^2 ≤ V := by
    simpa only [hi, one_pow, one_mul] using
      (le_hasSum hV i (fun j _ => mul_nonneg (pow_nonneg (hr j) _) (sq_nonneg _)))
  have hfi : f i ≤ Z*(1+Q) := by
    have h : f i ≤ 1 + (f i)^2 := by nlinarith [sq_nonneg (f i - (1/2 : ℝ))]
    nlinarith only [h, hfi2, hVQ, hZ1]
  have hS : 2*eta*(Z*E-f i) ≤ Z-1+eta^2*V := by
    apply hasSum_le _ (hX.mul_left (2*eta)) (hY.add (hV.mul_left (eta^2)))
    intro j
    change 2*eta*X j ≤ Y j + eta^2*((r j)^s*(f j)^2)
    by_cases hj : j = i
    · subst j
      simp only [X, Y, if_pos rfl, mul_zero, zero_add, hi, one_pow, one_mul]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · simp only [X, Y, if_neg hj]
      apply transferThermalMomentYoung _ _ _ _ (mul_nonneg (pow_nonneg (hr j) _) (hf j))
        (pow_nonneg (hr j) _) (mul_nonneg (pow_nonneg (hr j) _) (sq_nonneg _)) hη
      rw [mul_pow, ← pow_mul, show a*2 = L+s by omega, pow_add]
      ring
  have hη2 : eta^2 ≤ eta := by
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  have hXb : 2*eta*(Z*E-f i) ≤ eta^2*Z*(1+Q) := by
    have hV' := mul_le_mul_of_nonneg_left hVQ (sq_nonneg eta)
    have hZ' := mul_le_mul_of_nonneg_left hZ1 (sq_nonneg eta)
    nlinarith only [hS,hTail,hV',hZ']
  have hu : E-f i ≤ eta*(1+Q) := by
    by_contra! hbad
    have hb := mul_lt_mul_of_pos_left hbad
      (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hη) hZp)
    have hp := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      hη.le) (sub_nonneg.mpr hZ1)) (hf i)
    have hq := mul_nonneg (sq_nonneg eta) (mul_nonneg hZp.le (by linarith : 0 ≤ 1+Q))
    nlinarith only [hb,hp,hq,hXb]
  have hl : f i-E ≤ eta*(1+Q) := by
    by_contra! hbad
    have hb := mul_lt_mul_of_pos_left hbad hZp
    have hT := mul_le_mul_of_nonneg_right (hTail.trans hη2) (hf i)
    have hF := mul_le_mul_of_nonneg_left hfi hη.le
    nlinarith only [hb,hT,hF,hX0]
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩

/-- The actual positive-power diagonal lies between zero and the
squared vector norm; this is used only at each finite cutoff. -/
theorem transferThermalMoment_diagonal_bounds {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ)
    (he : ∀ j, P (b j) = (r j : ℂ) • b j)
    (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (v : H) (n : ℕ) :
    0 ≤ transferUncenteredDiagonal P v n ∧
      transferUncenteredDiagonal P v n ≤ ‖v‖^2 := by
  have hs := transferUncenteredDiagonal_hasSum P b r he v n
  constructor
  · rw [← hs.tsum_eq]
    exact tsum_nonneg (fun j => mul_nonneg (sq_nonneg _) (pow_nonneg (hr j) _))
  · have hzero := transferUncenteredDiagonal_hasSum P b r he v 0
    have hself : (inner ℂ v v).re = ‖v‖^2 :=
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
    have hnorm : HasSum (fun j => ‖inner ℂ (b j) v‖^2) (‖v‖^2) := by
      simpa only [pow_zero, mul_one, transferUncenteredDiagonal,
        one_apply_eq_self, hself] using hzero
    apply hasSum_le _ hs hnorm
    intro j
    have hp : r j ^ n ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (hr j) (hr1 j) n
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp (sq_nonneg (‖inner ℂ (b j) v‖))

/-- Composite of the actual marked operator, its adjoint, and a
positive transfer power between the two marked blocks. -/
def transferThermalCompositeMark {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  B.adjoint.comp ((P^n).comp B)

/-- Normalized actual four-mark basis trace. It is the spectral
expansion of Tr(G* P^c G P^d)/Z. In the application Z is the
partition trace at the SAME full period as both pairs. -/
def transferThermalFourthMoment {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ)
    (n c d : ℕ) (Z : ℝ) : ℝ :=
  (∑' j, (r j)^d * transferUncenteredDiagonal P
    (transferThermalCompositeMark P B n (b j)) c) / Z

/-- The fourth-moment trace exists and is nonnegative. Its diagonal
dominates the weighted squared two-mark diagonals needed by Young's
inequality. No uniform bound on B is needed. -/
theorem transferThermalFourthMoment_controlsSquares {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ)
    (n c d : ℕ) (Z : ℝ) (hZ : 0 < Z)
    (he : ∀ j, P (b j) = (r j : ℂ) • b j)
    (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    (hd : Summable (fun j => (r j)^d)) :
    let G := transferThermalCompositeMark P B n
    let Q := transferThermalFourthMoment P B b r n c d Z
    HasSum (fun j => (inner ℂ (b j)
      (G.adjoint ((P^c) (G ((P^d) (b j)))))).re) (Z*Q) ∧
    0 ≤ Q ∧
      ∃ V : ℝ,
        HasSum (fun j => (r j)^(c+d) *
          (transferUncenteredDiagonal P (B (b j)) n)^2) V ∧ V ≤ Z*Q := by
  let G := transferThermalCompositeMark P B n
  let Q := transferThermalFourthMoment P B b r n c d Z
  let f : I → ℝ := fun j => transferUncenteredDiagonal P (B (b j)) n
  let q : I → ℝ := fun j => (r j)^d * transferUncenteredDiagonal P (G (b j)) c
  have hq0 (j : I) : 0 ≤ q j := mul_nonneg (pow_nonneg (hr j) _)
    (transferThermalMoment_diagonal_bounds P b r he hr hr1 (G (b j)) c).1
  have hqb (j : I) : q j ≤ (r j)^d * ‖G‖^2 := by
    change (r j)^d * transferUncenteredDiagonal P (G (b j)) c ≤ _
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hr j) _)
    have h := G.le_opNorm (b j)
    rw [b.orthonormal.norm_eq_one j, mul_one] at h
    exact (transferThermalMoment_diagonal_bounds P b r he hr hr1 (G (b j)) c).2.trans
      (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hqs : Summable q := Summable.of_nonneg_of_le hq0 hqb (hd.mul_right _)
  have hqsum : HasSum q (Z*Q) := by
    have h : Z*Q = ∑' j, q j := by
      change Z*((∑' j, q j)/Z) = _
      field_simp [ne_of_gt hZ] <;> ring
    rw [h]
    exact hqs.hasSum
  have hQ0 : 0 ≤ Q := div_nonneg (tsum_nonneg hq0) hZ.le
  have hsq (j : I) : (r j)^(c+d) * (f j)^2 ≤ q j := by
    have hinner : (inner ℂ (b j) (G (b j))).re = f j := by
      change (inner ℂ (b j) (B.adjoint ((P^n) (B (b j))))).re = _
      rw [B.adjoint_inner_right] <;> rfl
    have hh := Complex.abs_re_le_norm (inner ℂ (b j) (G (b j)))
    have hf0 := (transferThermalMoment_diagonal_bounds P b r he hr hr1 (B (b j)) n).1
    change 0 ≤ f j at hf0
    rw [hinner, abs_of_nonneg hf0] at hh
    have hp := transferUncenteredDiagonal_hasSum P b r he (G (b j)) c
    have hdiag : ‖inner ℂ (b j) (G (b j))‖^2 * (r j)^c ≤
        transferUncenteredDiagonal P (G (b j)) c :=
      le_hasSum hp j (fun u _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hr u) _))
    calc
      _ = (r j)^d * ((f j)^2 * (r j)^c) := by rw [pow_add]; ring
      _ ≤ (r j)^d * (‖inner ℂ (b j) (G (b j))‖^2 * (r j)^c) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf0 hh 2) (pow_nonneg (hr j) _))
          (pow_nonneg (hr j) _)
      _ ≤ q j := mul_le_mul_of_nonneg_left hdiag (pow_nonneg (hr j) _)
  have hs : Summable (fun j => (r j)^(c+d) * (f j)^2) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (pow_nonneg (hr j) _) (sq_nonneg _)) hsq hqs
  have hterm (j : I) : (inner ℂ (b j)
      (G.adjoint ((P^c) (G ((P^d) (b j)))))).re = q j := by
    rw [transferEigenvector_pow P (b j) (r j : ℂ) (he j) d,
      map_smul, map_smul, map_smul, inner_smul_right, ← Complex.ofReal_pow,
      G.adjoint_inner_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] <;> rfl
  have htrace : HasSum (fun j => (inner ℂ (b j)
      (G.adjoint ((P^c) (G ((P^d) (b j)))))).re) (Z*Q) := by
    simpa only [hterm] using hqsum
  exact ⟨htrace, hQ0, _, hs.hasSum, hasSum_le hsq hs.hasSum hqsum⟩

/-- Compare the true two-mark trace with its leading-vector diagonal.
The only quantitative mark dependence on the right is the genuine
four-mark moment (not a supremum or operator norm). -/
theorem transferThermalBasisMomentComparison {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P B : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (r : I → ℝ)
    (i : I) (L a n c d : ℕ) (Z E eta : ℝ)
    (he : ∀ j, P (b j) = (r j : ℂ) • b j)
    (hr : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1) (hi : r i = 1)
    (hL : L+c+d = 2*a)
    (hZ : HasSum (fun j => (r j)^L) Z)
    (hd : Summable (fun j => (r j)^d))
    (hE : HasSum (fun j => (inner ℂ (b j)
        (B.adjoint ((P^n) (B ((P^a) (b j)))))).re) (Z*E))
    (hη : 0 < eta) (hη1 : eta ≤ 1) (hTail : Z-1 ≤ eta^2) :
    let Q := transferThermalFourthMoment P B b r n c d Z
    0 ≤ Q ∧
      |E-transferUncenteredDiagonal P (B (b i)) n| ≤ eta*(1+Q) := by
  let f : I → ℝ := fun j => transferUncenteredDiagonal P (B (b j)) n
  have hZ1 : 1 ≤ Z := by
    simpa only [hi, one_pow] using
      (le_hasSum hZ i (fun j _ => pow_nonneg (hr j) _))
  have hf (j : I) : 0 ≤ f j :=
    (transferThermalMoment_diagonal_bounds P b r he hr hr1 (B (b j)) n).1
  have hterm (j : I) : (inner ℂ (b j)
        (B.adjoint ((P^n) (B ((P^a) (b j)))))).re = (r j)^a * f j := by
    rw [transferEigenvector_pow P (b j) (r j : ℂ) (he j) a,
      map_smul, map_smul, map_smul, inner_smul_right, ← Complex.ofReal_pow,
      B.adjoint_inner_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] <;> rfl
  have hE' : HasSum (fun j => (r j)^a * f j) (Z*E) := by
    simpa only [hterm] using hE
  obtain ⟨_,hQ,V,hV,hVQ⟩ := transferThermalFourthMoment_controlsSquares P B b r n c d Z
    (zero_lt_one.trans_le hZ1) he hr hr1 hd
  dsimp only at hQ hVQ ⊢
  refine ⟨hQ, ?_⟩
  exact transferThermalMomentScalarComparison r f i L a (c+d) Z E V
    (transferThermalFourthMoment P B b r n c d Z) eta hr hi hf
    (by omega) hZ hE' hV hQ hVQ hη hη1 hTail

/-- Improved error for the ACTUAL original Wilson reflected pair,
with the four-mark trace on the same finite-volume Hilbert space.
The finite-cutoff mark bound is required to define the existing
operator, but it is not a factor in this error. -/
theorem wilsonPublicReflectedPair_momentComparison_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k a n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hfour : 2*((k+1)+(n+1)+(k+1)) + c + d =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hd : 0 < d)
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let s := cubeSides (C.period p * C.denominator N)
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    let Z := wilsonTransferTraceMoment C N p s (s timeAxis).val / (ev i)^(s timeAxis).val
    let Q := transferThermalFourthMoment P B b (fun q => ev q / ev i) (n+1) c d Z
    let eta := Real.exp (-wilsonTransferSeedRate base * ((C.period p).val : ℝ) / 2)
    0 ≤ Q ∧
      |wilsonPublicReflectedPairReal C N p k a n F hL -
        transferUncenteredDiagonal P (B (b i)) (n+1)| ≤ eta*(1+Q) := by
  let s := cubeSides (C.period p * C.denominator N)
  letI : Countable I := wilsonTransferBasis_countable C s b
  let P := wilsonNormalizedTransfer C N p (ev i)
  let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
  let r : I → ℝ := fun q => ev q / ev i
  let L := (s timeAxis).val
  let Z := wilsonTransferTraceMoment C N p s L / (ev i)^L
  let E := wilsonPublicReflectedPairReal C N p k a n F hL
  let eta := Real.exp (-wilsonTransferSeedRate base * ((C.period p).val : ℝ) / 2)
  have hr (q : I) : 0 ≤ r q := div_nonneg (hn q) hi.le
  have hr1 (q : I) : r q ≤ 1 := (div_le_one hi).mpr (hmax q)
  have hri : r i = 1 := div_self (ne_of_gt hi)
  have hPe (q : I) : P (b q) = (r q : ℂ) • b q :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev q) (b q) (he q)
  have hsum (t : ℕ) (ht : 0 < t) :
      HasSum (fun q => r q^t) (wilsonTransferTraceMoment C N p s t / (ev i)^t) := by
    have hs := (wilsonTransferTraceMoment_eigenvalue_hasSum C N p s hβ b ev he t ht).div_const ((ev i)^t)
    simpa only [r, div_pow] using hs
  have hfull : HasSum (fun q => r q^L) Z := hsum L (s timeAxis).pos
  have hE' : HasSum (fun q => (inner ℂ (b q) (B.adjoint
        ((P^(n+1)) (B ((P^(a+1)) (b q)))))).re) (Z*E) := by
    have hs := Complex.hasSum_re
      (wilsonPublicReflectedPair_normalizedTrace_hasSum C N p hβ k a n
        (ev i) F hF M hM0 hM hL b)
    change HasSum (fun q => (inner ℂ (b q) (B.adjoint
        ((P^(n+1)) (B ((P^(a+1)) (b q)))))).re)
      (((Z : ℂ) * ∫ U, wilsonReflectedPairObservable k a n F hL U
        ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).re) at hs
    simpa only [E, wilsonPublicReflectedPairReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hs
  have hD := wilsonDefect_public_threshold_of_seed C N p base j hβ hperiod hseed
  have hTail := wilsonTransferTraceExcess_le_exp_of_cube_defect C N p
    (C.period p*C.denominator N) (wilsonTransferSeedRate base) ((C.period p).val : ℝ)
    hβ b ev hn he i hi hmax hD
  change Z-1 ≤ Real.exp (-wilsonTransferSeedRate base * ((C.period p).val : ℝ)) at hTail
  have hη : 0 < eta := Real.exp_pos _
  have hη1 : eta ≤ 1 := by
    dsimp only [eta]
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have hm := wilsonTransferSeedRate_pos base
    have hp : 0 ≤ ((C.period p).val : ℝ) := by positivity
    nlinarith only [mul_nonneg hm.le hp]
  have hηsq : eta^2 = Real.exp (-wilsonTransferSeedRate base*((C.period p).val : ℝ)) := by
    dsimp only [eta]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hbal : L+c+d = 2*(a+1) := by
    change (k+1)+(n+1)+(k+1)+(a+1) = L at hL
    change 2*((k+1)+(n+1)+(k+1)) + c + d = L at hfour
    omega
  rw [← hηsq] at hTail
  exact transferThermalBasisMomentComparison P B b r i L (a+1) (n+1) c d Z E eta
    hPe hr hr1 hri hbal hfull (hsum d hd).summable hE' hη hη1 hTail

/-- The improved thermal bounds feed the SAME anchored inequality
as Stage 9M. Choose one basis and the same mark for all three samples;
the four-mark geometries can use one fixed interior separator c and
compensating exterior gaps d0,d1,d2. -/
theorem wilsonPublicReflectedPair_anchoredSub_moment_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^j)
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k n0 n extra a0 a1 a2 c d0 d1 d2 : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL0 : (k+1)+(n0+1)+(k+1)+(a0+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hL1 : (k+1)+(n0+n+1)+(k+1)+(a1+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hL2 : (k+1)+(n0+n+extra+1)+(k+1)+(a2+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hfour0 : 2*((k+1)+(n0+1)+(k+1))+c+d0 =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hfour1 : 2*((k+1)+(n0+n+1)+(k+1))+c+d1 =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hfour2 : 2*((k+1)+(n0+n+extra+1)+(k+1))+c+d2 =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hd0 : 0 < d0) (hd1 : 0 < d1) (hd2 : 0 < d2)
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let s := cubeSides (C.period p*C.denominator N)
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    let Z := wilsonTransferTraceMoment C N p s (s timeAxis).val / (ev i)^(s timeAxis).val
    let Q (l d : ℕ) := transferThermalFourthMoment P B b (fun q => ev q/ev i) l c d Z
    let eta := Real.exp (-wilsonTransferSeedRate base * ((C.period p).val : ℝ) / 2)
    let E0 := wilsonPublicReflectedPairReal C N p k a0 n0 F hL0
    let E1 := wilsonPublicReflectedPairReal C N p k a1 (n0+n) F hL1
    let E2 := wilsonPublicReflectedPairReal C N p k a2 (n0+n+extra) F hL2
    let e0 := eta*(1+Q (n0+1) d0)
    let e1 := eta*(1+Q (n0+n+1) d1)
    let e2 := eta*(1+Q (n0+n+extra+1) d2)
    E1-E2 ≤ (E0+e0)*Real.exp (-wilsonTransferSeedRate base * ((n : ℝ)*C.mesh N)) + e1+e2 := by
  let P := wilsonNormalizedTransfer C N p (ev i)
  let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
  let v := B (b i)
  let r : I → ℝ := fun q => ev q / ev i
  let D := Real.exp (-wilsonTransferSeedRate base * ((n : ℝ)*C.mesh N))
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hPe (q : I) : P (b q) = (r q : ℂ) • b q :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev q) (b q) (he q)
  have hr (q : I) : 0 ≤ r q := div_nonneg (hn q) hi.le
  have hri : r i = 1 := div_self (ne_of_gt hi)
  have hdec (q : I) (hq : q ≠ i) : (r q)^n ≤ D :=
    wilsonPublic_eigenbasis_decay_of_seed C N p base j hβ hperiod hseed
      b ev i hn he hi hmax q hq n
  have hA := transferUncenteredDiagonal_anchoredSub_le P b r hPe hr i hri
    v (n0+1) n extra D hD hdec
  have hA' : transferUncenteredDiagonal P v (n0+n+1) -
      transferUncenteredDiagonal P v (n0+n+extra+1) ≤
        transferUncenteredDiagonal P v (n0+1) * D := by
    have hn1 : n0+1+n = n0+n+1 := by omega
    have hn2 : n0+1+n+extra = n0+n+extra+1 := by omega
    calc
      _ = transferUncenteredDiagonal P v (n0+1+n) -
          transferUncenteredDiagonal P v (n0+1+n+extra) := by rw [hn2,hn1]
      _ ≤ _ := hA
  have h0 := (wilsonPublicReflectedPair_momentComparison_of_seed C N p base j
    hβ hperiod hseed k a0 n0 c d0 F hF M hM0 hM hL0 hfour0 hd0 b ev i hn he hi hmax).2
  have h1 := (wilsonPublicReflectedPair_momentComparison_of_seed C N p base j
    hβ hperiod hseed k a1 (n0+n) c d1 F hF M hM0 hM hL1 hfour1 hd1 b ev i hn he hi hmax).2
  have h2 := (wilsonPublicReflectedPair_momentComparison_of_seed C N p base j
    hβ hperiod hseed k a2 (n0+n+extra) c d2 F hF M hM0 hM hL2 hfour2 hd2 b ev i hn he hi hmax).2
  dsimp only at h0 h1 h2 ⊢
  exact transferAnchoredPair_error_le _ _ _ _ _ _ _ _ _ D h0 h1 h2 hD hA'

end YangMills

#print axioms YangMills.transferThermalMomentYoung
#print axioms YangMills.transferThermalMomentScalarComparison
#print axioms YangMills.transferThermalMoment_diagonal_bounds
#print axioms YangMills.transferThermalCompositeMark
#print axioms YangMills.transferThermalFourthMoment
#print axioms YangMills.transferThermalFourthMoment_controlsSquares
#print axioms YangMills.transferThermalBasisMomentComparison
#print axioms YangMills.wilsonPublicReflectedPair_momentComparison_of_seed
#print axioms YangMills.wilsonPublicReflectedPair_anchoredSub_moment_of_seed
