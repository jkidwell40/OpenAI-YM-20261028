import WilsonTransferCompact
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Stage 8.7B — Spectral resolution of the actual Wilson transfer operator

COMPILATION CANDIDATE. Stage 8.7A verified at commit
db6cab68206ceb635039e70a66d3e4059b0fdfbd (257 cumulative audits).

Use the compact self-adjoint spectral theorem on the actual Wilson L²
operator. Construct a complete Hilbert basis by combining Hilbert bases
within every closed eigenspace, including the zero eigenspace. Positivity
forces the eigenvalues to be nonnegative real numbers. Identify the exact
periodic Wilson partition function with their power sum, counting
multiplicity via the basis. No uniform gap or continuum limit is asserted.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills

open Module End MeasureTheory Filter InnerProductSpace
open scoped BigOperators InnerProductSpace ComplexConjugate Topology

universe u

/-! ## Hilbert bases of eigenspaces and their orthogonal union -/

theorem transferEigenspace_isClosed {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (z : ℂ) :
    IsClosed (eigenspace (T : Module.End ℂ H) z : Set H) := by
  have h : IsClosed {x : H | T x = z • x} :=
    isClosed_eq T.continuous (continuous_id.const_smul z)
  convert h using 1
  ext x
  exact mem_eigenspace_iff

/-- The full Hilbert space, including the kernel, has a basis of eigenvectors. -/
theorem transferCompactEigenbasis_exists {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hs : (T : Module.End ℂ H).IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (z : ι → ℂ),
      ∀ i, T (b i) = z i • b i := by
  classical
  let U : ℂ → Submodule ℂ H := fun z => eigenspace (T : Module.End ℂ H) z
  letI (z : ℂ) : CompleteSpace (U z) :=
    (transferEigenspace_isClosed T z).completeSpace_coe
  have hB (z : ℂ) : ∃ (w : Set (U z)) (b : HilbertBasis w ℂ (U z)),
      ⇑b = ((↑) : w → U z) :=
    exists_hilbertBasis ℂ (U z)
  choose w b hb using hB
  let ι := Σ z : ℂ, w z
  let v : ι → H := fun i => (b i.1 i.2 : U i.1)
  have hv : Orthonormal ℂ v := by
    constructor
    · rintro ⟨z,i⟩
      exact (b z).orthonormal.norm_eq_one i
    · rintro ⟨z,i⟩ ⟨q,j⟩ hij
      by_cases h : z = q
      · subst q
        have hn : i ≠ j := by
          intro he
          subst j
          exact hij rfl
        exact (b z).orthonormal.inner_eq_zero hn
      · exact hs.orthogonalFamily_eigenspaces z q h (b z i) (b q j)
  let K := Submodule.span ℂ (Set.range v)
  have hU : (⨆ z, U z)ᗮ = ⊥ :=
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
  have hK : Kᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← hU, ← Submodule.iInf_orthogonal]
    apply le_iInf
    intro z x hx
    rw [Submodule.mem_orthogonal']
    intro y hy
    let y' : U z := ⟨y, hy⟩
    let F : U z →L[ℂ] ℂ := (innerSL ℂ x).comp (U z).subtypeL
    have hsum : HasSum (fun i : w z => F ((b z).repr y' i • b z i)) (F y') :=
      ((b z).hasSum_repr y').mapL F
    have hz (i : w z) : F ((b z).repr y' i • b z i) = 0 := by
      have hi : ⟪x, v ⟨z,i⟩⟫_ℂ = 0 :=
        Submodule.inner_left_of_mem_orthogonal
          (show v ⟨z,i⟩ ∈ K from Submodule.subset_span ⟨⟨z,i⟩, rfl⟩) hx
      rw [map_smul]
      change (b z).repr y' i • ⟪x, v ⟨z,i⟩⟫_ℂ = 0
      rw [hi, smul_zero]
    have hzero : F y' = 0 := by
      rw [← hsum.tsum_eq]
      simp only [hz, tsum_zero]
    exact hzero
  let B : HilbertBasis ι ℂ H := HilbertBasis.mkOfOrthogonalEqBot hv hK
  have hBv : ⇑B = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv hK
  refine ⟨ι, B, fun i => i.1, ?_⟩
  intro i
  change T ((B : ι → H) i) = i.1 • (B : ι → H) i
  rw [hBv]
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

/-! ## Reality, positivity and powers of eigenvalues -/

theorem transferUnitEigenvector_inner {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (v : H) (z : ℂ)
    (hv : ‖v‖ = 1) (he : T v = z • v) :
    ⟪v, T v⟫_ℂ = z := by
  rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  simp

theorem transferPositiveEigenvalue_real_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H)
    (hs : (T : Module.End ℂ H).IsSymmetric)
    (hp : ∀ x : H, 0 ≤ (⟪x, T x⟫_ℂ).re)
    (v : H) (z : ℂ) (hv : ‖v‖ = 1) (he : T v = z • v) :
    ((z.re : ℂ) = z) ∧ 0 ≤ z.re := by
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    exact zero_ne_one hv
  have hμ : HasEigenvalue (T : Module.End ℂ H) z :=
    hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr he, hv0⟩
  have hconj := hs.conj_eigenvalue_eq_self hμ
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  refine ⟨?_, ?_⟩
  · apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im]
      linarith
  · have h := hp v
    rw [transferUnitEigenvector_inner T v z hv he] at h
    exact h

theorem transferEigenvector_pow {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (v : H) (z : ℂ)
    (he : T v = z • v) (m : ℕ) :
    (T^m) v = z^m • v := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (T^(m+1)) v = T ((T^m) v) := by simp only [pow_succ', mul_apply_eq_comp]
      _ = z^m • (z • v) := by rw [ih, map_smul, he]
      _ = z^(m+1) • v := by rw [smul_smul, pow_succ]

/-! ## Specialization to the actual Wilson transfer operator -/

theorem wilsonTransferOperator_eigenspaces_complete {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    (⨆ z : ℂ, eigenspace
      (wilsonTransferOperator C N p s : Module.End ℂ (WilsonTransferL2 C s)) z)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (wilsonTransferOperator_isCompactOperator C N p s hβ)
    (wilsonTransferOperator_symmetric C N p s)

theorem wilsonTransferOperator_nonzero_eigenspace_finiteDimensional {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (z : ℂ) (hz : z ≠ 0) :
    FiniteDimensional ℂ (eigenspace
      (wilsonTransferOperator C N p s : Module.End ℂ (WilsonTransferL2 C s)) z) :=
  ContinuousLinearMap.finite_dimensional_eigenspace
    (wilsonTransferOperator_isCompactOperator C N p s hβ) z hz

/-- Existence of a complete eigenbasis, with real nonnegative eigenvalues. -/
theorem wilsonTransferOperator_positiveEigenbasis_exists {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) ∧
      (∀ i, wilsonTransferOperator C N p s (b i) = (a i : ℂ) • b i) := by
  let T := wilsonTransferOperator C N p s
  obtain ⟨ι, b, z, he⟩ := transferCompactEigenbasis_exists T
    (wilsonTransferOperator_isCompactOperator C N p s hβ)
    (wilsonTransferOperator_symmetric C N p s)
  have h (i : ι) := transferPositiveEigenvalue_real_nonneg T
    (wilsonTransferOperator_symmetric C N p s)
    (wilsonTransferOperator_quadratic_nonneg C N p s hβ)
    (b i) (z i) (b.orthonormal.norm_eq_one i) (he i)
  refine ⟨ι, b, fun i => (z i).re, fun i => (h i).2, ?_⟩
  intro i
  change T (b i) = ((z i).re : ℂ) • b i
  rw [(h i).1]
  exact he i

theorem rectangularWilsonPartition_eq_eigenvaluePowerSum_hasSum {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    {ι : Type*} (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ)
    (he : ∀ i, wilsonTransferOperator C N p s (b i) = (a i : ℂ) • b i) :
    HasSum (fun i => a i ^ (s timeAxis).val) (rectangularWilsonPartition C N p s) := by
  let T := wilsonTransferOperator C N p s
  let m := (s timeAxis).val
  have hdiag (i : ι) : (⟪b i, (T^m) (b i)⟫_ℂ).re = a i ^ m := by
    have hpow := transferEigenvector_pow T (b i) (a i : ℂ) (he i) m
    have hinner := transferUnitEigenvector_inner (T^m) (b i) ((a i : ℂ)^m)
      (b.orthonormal.norm_eq_one i) hpow
    rw [hinner, ← Complex.ofReal_pow, Complex.ofReal_re]
  have h : HasSum (fun i => (⟪b i, (T^m) (b i)⟫_ℂ).re)
      (rectangularWilsonPartition C N p s) :=
    rectangularWilsonPartition_eq_powerTrace_hasSum C N p s hβ b
  simpa only [hdiag] using h

/-- Exact Wilson partition function as the nonnegative eigenvalue power sum
    of the actual compact operator, not a hypothetical transfer matrix. -/
theorem rectangularWilsonPartition_positiveSpectrum_exists {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C s)) (a : ι → ℝ),
      (∀ i, 0 ≤ a i) ∧
      (∀ i, wilsonTransferOperator C N p s (b i) = (a i : ℂ) • b i) ∧
      HasSum (fun i => a i ^ (s timeAxis).val) (rectangularWilsonPartition C N p s) := by
  obtain ⟨ι, b, a, hn, he⟩ := wilsonTransferOperator_positiveEigenbasis_exists C N p s hβ
  exact ⟨ι, b, a, hn, he, rectangularWilsonPartition_eq_eigenvaluePowerSum_hasSum C N p s hβ b a he⟩

end YangMills

#print axioms YangMills.transferEigenspace_isClosed
#print axioms YangMills.transferCompactEigenbasis_exists
#print axioms YangMills.transferUnitEigenvector_inner
#print axioms YangMills.transferPositiveEigenvalue_real_nonneg
#print axioms YangMills.transferEigenvector_pow
#print axioms YangMills.wilsonTransferOperator_eigenspaces_complete
#print axioms YangMills.wilsonTransferOperator_nonzero_eigenspace_finiteDimensional
#print axioms YangMills.wilsonTransferOperator_positiveEigenbasis_exists
#print axioms YangMills.rectangularWilsonPartition_eq_eigenvaluePowerSum_hasSum
#print axioms YangMills.rectangularWilsonPartition_positiveSpectrum_exists
