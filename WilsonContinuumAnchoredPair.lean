import WilsonContinuumHalfPeriodTrace
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Stage 9M — Actual anchored reflected-pair differences

Verified baseline: 17d71e4ba7b20f60c694df886ecb406873ae505f (608 reports).

Derive countability from the original finite spatial product Haar L².
Choose a common leading eigenbasis independently of the marks. Compare
three actual finite-volume reflected-pair expectations using the same
mark, operator and leading vector, with compensating unmarked gaps.
Retain the explicit three thermal errors; no uniform bound on the marks
or limit is asserted here. The weak-coupling seed remains a hypothesis.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 10000000

noncomputable section

namespace YangMills
open MeasureTheory Filter Set TopologicalSpace
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal Matrix.Norms.Frobenius

/-- The finite spatial link configuration has a countably generated
Borel measurable structure inherited from the public matrix group. -/
theorem wilsonTransferSpatial_countablyGenerated (g : GaugeGroup)
    (s : RectangularSides) : MeasurableSpace.CountablyGenerated (TransferSpatialLinks g s) := by
  letI : SecondCountableTopology (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  letI : BorelSpace (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :=
    inferInstanceAs (BorelSpace (Fin (g.n + 1) → Fin (g.n + 1) → ℂ))
  letI : SecondCountableTopology (UnitaryRepresentation g.n) := by
    change SecondCountableTopology
      (↥(Matrix.unitaryGroup (Fin (g.n + 1)) ℂ :
        Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)))
    infer_instance
  letI : BorelSpace (UnitaryRepresentation g.n) := by
    change BorelSpace
      (↥(Matrix.unitaryGroup (Fin (g.n + 1)) ℂ :
        Set (Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)))
    infer_instance
  letI : SecondCountableTopology g.image := by
    change SecondCountableTopology (↥(g.image : Set (UnitaryRepresentation g.n)))
    infer_instance
  letI : BorelSpace g.image := by
    change BorelSpace (↥(g.image : Set (UnitaryRepresentation g.n)))
    infer_instance
  letI : Countable (TransferSpatialSite s × SpaceAxis) := inferInstance
  letI : SecondCountableTopology (TransferSpatialLinks g s) := inferInstance
  letI : BorelSpace (TransferSpatialLinks g s) := Pi.borelSpace
  infer_instance

/-- The ORIGINAL full complex spatial L², not an auxiliary Hilbert
space or a countably supported restriction, is second-countable. -/
theorem wilsonTransferL2_secondCountable {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) :
    SecondCountableTopology (WilsonTransferL2 C s) := by
  letI : MeasurableSpace.CountablyGenerated (TransferSpatialLinks g s) :=
    wilsonTransferSpatial_countablyGenerated g s
  letI : IsProbabilityMeasure (transferSpatialPrior C s) := transferSpatialPrior_probability C s
  letI : IsFiniteMeasure (transferSpatialPrior C s) := inferInstance
  letI : SigmaFinite (transferSpatialPrior C s) := IsFiniteMeasure.toSigmaFinite _
  letI : MeasureTheory.IsSeparable (transferSpatialPrior C s) :=
    MeasureTheory.isSeparable_of_sigmaFinite _
  letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  change SecondCountableTopology (Lp ℂ 2 (transferSpatialPrior C s))
  infer_instance

/-- Every orthonormal family in a separable complex Hilbert space
has countable index set: the open radius-1/2 balls are disjoint.
No compactness or finite-rank assumption on the transfer is needed. -/
theorem transferOrthonormal_countable {H I : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [SeparableSpace H]
    (v : I → H) (hv : Orthonormal ℂ v) : Countable I := by
  let S : I → Set H := fun i => Metric.ball (v i) (1/2)
  have hdist (i j : I) (hij : i ≠ j) : 1 ≤ dist (v i) (v j) := by
    rw [dist_eq_norm]
    have hs : ‖v i-v j‖^2 = 2 := by
      rw [norm_sub_pow_two (𝕜 := ℂ), hv.norm_eq_one i, hv.norm_eq_one j,
        hv.inner_eq_zero hij]
      norm_num
    by_contra! h
    have hp : ‖v i-v j‖^2 < (1 : ℝ)^2 :=
      pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
    norm_num at hp
    linarith only [hs, hp]
  have hdis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    change Disjoint (S i) (S j)
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have h1 : dist x (v i) < 1/2 := hxi
    have h2 : dist x (v j) < 1/2 := hxj
    have ht := dist_triangle (v i) x (v j)
    rw [dist_comm (v i) x] at ht
    linarith only [h1, h2, ht, hdist i j hij]
  exact hdis.countable_of_isOpen_disjoint
    (fun i => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

/-- Countability of ANY Hilbert basis used in the actual Wilson L². -/
theorem wilsonTransferBasis_countable {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C s)) : Countable I := by
  letI : SecondCountableTopology (WilsonTransferL2 C s) :=
    wilsonTransferL2_secondCountable C s
  letI : SeparableSpace (WilsonTransferL2 C s) := inferInstance
  exact transferOrthonormal_countable (fun i => b i) b.orthonormal

/-- Real part of the expectation under the original public Wilson law.
Both marks may span many adjacent slices. -/
def wilsonPublicReflectedPairReal {g : GaugeGroup}
    (C : WilsonFamily g) (N p k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val) : ℝ :=
  (∫ U, wilsonReflectedPairObservable k a n F hL U
    ∂wilsonLaw g (C.period p * C.denominator N) (C.beta N p) C.haar).re

/-- The explicit, nonnegative error from the verified Stage 9L. -/
def wilsonThermalSeedError {g : GaugeGroup}
    (C : WilsonFamily g) (N : ℕ) (base : ℕ+) (j a : ℕ) (M : ℝ) : ℝ :=
  M^2 * (Real.exp (-wilsonTransferSeedRate base * (((a+1 : ℕ) : ℝ)*C.mesh N)) +
    (1/512 : ℝ) * (1/2 : ℝ)^(2^j : ℕ))

/-- The countability premise of Stage 9L is discharged without
changing the actual observables or the chosen leading basis. -/
theorem wilsonPublicReflectedPair_comparison_of_seed_anyBasis {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^(j+1))
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hgap : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ (a+1)+(n+1))
    {I : Type*}
    (b : HilbertBasis I ℂ (WilsonTransferL2 C (cubeSides (C.period p * C.denominator N))))
    (ev : I → ℝ) (i : I) (hn : ∀ q, 0 ≤ ev q)
    (he : ∀ q, wilsonTransferOperator C N p (cubeSides (C.period p * C.denominator N))
      (b q) = (ev q : ℂ) • b q)
    (hi : 0 < ev i) (hmax : ∀ q, ev q ≤ ev i) :
    let P := wilsonNormalizedTransfer C N p (ev i)
    let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
    |wilsonPublicReflectedPairReal C N p k a n F hL -
      transferUncenteredDiagonal P (B (b i)) (n+1)| ≤
      wilsonThermalSeedError C N base j a M := by
  letI : Countable I := wilsonTransferBasis_countable C _ b
  exact wilsonPublicReflectedPair_thermalComparison_of_seed C N p base j
    hβ hperiod hseed k a n F hF M hM0 hM hL hgap b ev i hn he hi hmax

/-- Elementary error propagation for three actual readings of a
single anchored spectral diagonal. The anchor error is multiplied
by the same exponential as the diagonal anchor. -/
theorem transferAnchoredPair_error_le
    (E0 E1 E2 A X Y e0 e1 e2 D : ℝ)
    (h0 : |E0-A| ≤ e0) (h1 : |E1-X| ≤ e1) (h2 : |E2-Y| ≤ e2)
    (hD : 0 ≤ D) (h : X-Y ≤ A*D) :
    E1-E2 ≤ (E0+e0)*D + e1 + e2 := by
  have ha : A ≤ E0+e0 := by linarith only [(abs_le.mp h0).1]
  have hm := mul_le_mul_of_nonneg_right ha hD
  linarith only [hm, h, (abs_le.mp h1).2, (abs_le.mp h2).1]

/-- A finite-cutoff anchored difference theorem directly for actual
public reflected-pair expectations, with NO spectral-basis premise.

All three marks are identical, at one fixed lattice and coupling.
The three exterior gaps close the same period while the interior
separation increases from n0+1 to n0+1+n and n0+1+n+d.
Each comparison leaves at least half the period unmarked.
The original defect seed suffices for all spectral and trace effects. -/
theorem wilsonPublicReflectedPair_anchoredSub_of_seed {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (base : ℕ+) (j : ℕ)
    (hβ : 0 ≤ C.beta N p)
    (hperiod : C.period p = base * (2 : ℕ+)^(j+1))
    (hseed : wilsonDefect C N p (base*C.denominator N) ≤ (1/4096 : ℝ))
    (k n0 n d a0 a1 a2 : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p * C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hL0 : (k+1)+(n0+1)+(k+1)+(a0+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hL1 : (k+1)+(n0+n+1)+(k+1)+(a1+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hL2 : (k+1)+(n0+n+d+1)+(k+1)+(a2+1) =
      ((cubeSides (C.period p * C.denominator N)) timeAxis).val)
    (hg0 : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ (a0+1)+(n0+1))
    (hg1 : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ (a1+1)+(n0+n+1))
    (hg2 : ((2 : ℕ+)^j*(base*C.denominator N)).val ≤ (a2+1)+(n0+n+d+1)) :
    let E0 := wilsonPublicReflectedPairReal C N p k a0 n0 F hL0
    let E1 := wilsonPublicReflectedPairReal C N p k a1 (n0+n) F hL1
    let E2 := wilsonPublicReflectedPairReal C N p k a2 (n0+n+d) F hL2
    let e0 := wilsonThermalSeedError C N base j a0 M
    let e1 := wilsonThermalSeedError C N base j a1 M
    let e2 := wilsonThermalSeedError C N base j a2 M
    E1-E2 ≤ (E0+e0) * Real.exp (-wilsonTransferSeedRate base * ((n : ℝ)*C.mesh N)) + e1 + e2 := by
  let s := cubeSides (C.period p * C.denominator N)
  obtain ⟨I,b,ev,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p s hβ
  let P := wilsonNormalizedTransfer C N p (ev i)
  let B := wilsonNormalizedMarkedPairOperator C N p k (ev i) F hF M hM0 hM
  let v := B (b i)
  let r : I → ℝ := fun q => ev q / ev i
  let D := Real.exp (-wilsonTransferSeedRate base * ((n : ℝ)*C.mesh N))
  have hD : 0 ≤ D := (Real.exp_pos _).le
  have hre (q : I) : P (b q) = (r q : ℂ) • b q :=
    wilsonNormalizedTransfer_eigen C N p (ev i) (ev q) (b q) (he q)
  have hr (q : I) : 0 ≤ r q := div_nonneg (hn q) hi.le
  have hri : r i = 1 := div_self (ne_of_gt hi)
  have hdec (q : I) (hq : q ≠ i) : (r q)^n ≤ D :=
    wilsonPublic_eigenbasis_decay_of_seed C N p base (j+1) hβ hperiod hseed
      b ev i hn he hi hmax q hq n
  have hA := transferUncenteredDiagonal_anchoredSub_le P b r hre hr i hri
    v (n0+1) n d D hD hdec
  have hA' : transferUncenteredDiagonal P v (n0+n+1) -
      transferUncenteredDiagonal P v (n0+n+d+1) ≤
        transferUncenteredDiagonal P v (n0+1) * D := by
    have hn1 : n0+1+n = n0+n+1 := by omega
    have hn2 : n0+1+n+d = n0+n+d+1 := by omega
    calc
      _ = transferUncenteredDiagonal P v (n0+1+n) -
          transferUncenteredDiagonal P v (n0+1+n+d) := by rw [hn2, hn1]
      _ ≤ _ := hA
  have h0 := wilsonPublicReflectedPair_comparison_of_seed_anyBasis C N p base j
    hβ hperiod hseed k a0 n0 F hF M hM0 hM hL0 hg0 b ev i hn he hi hmax
  have h1 := wilsonPublicReflectedPair_comparison_of_seed_anyBasis C N p base j
    hβ hperiod hseed k a1 (n0+n) F hF M hM0 hM hL1 hg1 b ev i hn he hi hmax
  have h2 := wilsonPublicReflectedPair_comparison_of_seed_anyBasis C N p base j
    hβ hperiod hseed k a2 (n0+n+d) F hF M hM0 hM hL2 hg2 b ev i hn he hi hmax
  dsimp only at h0 h1 h2 ⊢
  exact transferAnchoredPair_error_le _ _ _ _ _ _ _ _ _ D h0 h1 h2 hD hA'

end YangMills

#print axioms YangMills.wilsonTransferSpatial_countablyGenerated
#print axioms YangMills.wilsonTransferL2_secondCountable
#print axioms YangMills.transferOrthonormal_countable
#print axioms YangMills.wilsonTransferBasis_countable
#print axioms YangMills.wilsonPublicReflectedPairReal
#print axioms YangMills.wilsonThermalSeedError
#print axioms YangMills.wilsonPublicReflectedPair_comparison_of_seed_anyBasis
#print axioms YangMills.transferAnchoredPair_error_le
#print axioms YangMills.wilsonPublicReflectedPair_anchoredSub_of_seed
