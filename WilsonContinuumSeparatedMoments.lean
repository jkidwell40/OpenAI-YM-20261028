import WilsonContinuumBlockPlacement
import YM.FullVolume.Literal

/-!
# Stage 9W — Uniform separated moments of the actual funded family

Baseline c56cb9f933e0bbeb194ece4d01016aacee03809b: 750 audit reports.

The original FullVolume.genuine theorem yields a bound on every fixed
native word, uniformly over sufficiently fine cutoffs, ALL volume
indices, and ALL configurations of insertion sites with fixed positive
physical separation. Transfer the zero-difference case to the exact
public Wilson law and finite linear combinations.

The last theorem applies this estimate to the actual eight-segment
four-mark observable once its native product expansion and the common
physical separation have been supplied. It does not assume boundedness
of the marks uniformly in the cutoff. It does not establish the
placement/separation of continuum test supports, convergence of the
two-mark readouts, or the small-defect seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization

open Filter MeasureTheory Function
open scoped BigOperators Topology Classical

variable {g : GaugeGroup}

/-- The original uniform zero-difference bound, expressed in terms
of native lattice sites, not just integer cover representatives. -/
theorem nativeMoment_uniform_of_fixedBounds
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    {n : ℕ} (v : Fin n → C.book.Token) (r : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        ∀ x : Fin n → YM.Lattice.Site (C.side N p),
          YM.FullVolume.spaceout C r (N,p) x →
          ‖(wilsonFamily C).finiteMoment N p v x‖ ≤ B := by
  obtain ⟨B,hB,hbound⟩ := h.bounds n v [] r hr
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with N hN
  intro p x hx
  let y : YM.FullVolume.Positions n := fun j => YM.Lattice.lift (x j)
  have hy : YM.Lattice.wrap (C.side N p) ∘ y = x := by
    funext j
    exact YM.Lattice.wrap_lift (x j)
  have hsep : YM.FullVolume.spaceout C r (N,p)
      (YM.Lattice.wrap (C.side N p) ∘ y) := by
    rw [hy]
    exact hx
  have hval := hN p y hsep
  change ‖C.numeric N p v (YM.Lattice.wrap (C.side N p) ∘ y)‖ ≤ B at hval
  rw [hy] at hval
  rw [moment_eq]
  exact hval

/-- Fixed finite combinations have a common bound even when their
sites vary with both cutoff and period. No uniform pointwise bound
on the underlying renormalized fields is used. -/
theorem nativeLinearMoment_uniform_of_fixedBounds
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    {m : ℕ} (arity : Fin m → ℕ)
    (v : ∀ i : Fin m, Fin (arity i) → C.book.Token)
    (a : Fin m → ℂ) (r : ℝ) (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        ∀ x : ∀ i : Fin m, Fin (arity i) → YM.Lattice.Site (C.side N p),
          (∀ i, YM.FullVolume.spaceout C r (N,p) (x i)) →
          ‖∑ i, a i * (wilsonFamily C).finiteMoment N p (v i) (x i)‖ ≤ B := by
  choose b hb0 hb using
    fun i : Fin m => nativeMoment_uniform_of_fixedBounds C h (v i) r hr
  refine ⟨∑ i, ‖a i‖ * b i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hb0 i)), ?_⟩
  have hall : ∀ᶠ N : ℕ in atTop, ∀ i : Fin m,
      ∀ p : ℕ, ∀ x : Fin (arity i) → YM.Lattice.Site (C.side N p),
        YM.FullVolume.spaceout C r (N,p) x →
        ‖(wilsonFamily C).finiteMoment N p (v i) x‖ ≤ b i :=
    eventually_all.mpr hb
  filter_upwards [hall] with N hN
  intro p x hx
  calc
    ‖∑ i, a i * (wilsonFamily C).finiteMoment N p (v i) (x i)‖ ≤
        ∑ i, ‖a i * (wilsonFamily C).finiteMoment N p (v i) (x i)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, ‖a i‖ * b i := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hN i p (x i) (hx i)) (norm_nonneg _)

/-- No additional analytic hypothesis is needed to obtain the
original FixedBounds certificate on the SAME funded Run as Stage 9R. -/
theorem actualFunded_fixedBounds (g : GaugeGroup) (hg : g.IsSimple)
    (b : ℝ) (hb : 0 < b) :
    YM.FullVolume.FixedBounds
      (YM.Independent.fundedRun (GaugeGroup.coreSimple hg) hb).family :=
  YM.FullVolume.genuine
    (YM.Independent.fundedRun (GaugeGroup.coreSimple hg) hb)
    (GaugeGroup.coreSimple hg)

/-- Exact expansion of the eight-segment observable into the two
reflected and two ordinary reads. P and R can be the native products
supplied by nativeProduct_placedMarks, at the actual cut starts.
The four gap segments carry the constant mark 1. -/
theorem fourthObservable_eq_placedReads
    {l : ℕ+} (k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides l) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = ((cubeSides l) timeAxis).val)
    (P R : ZMod l.val → Configuration g l → ℂ)
    (hP : ∀ b U,
      F (nativeBlockData (s := cubeSides l) (linearBlockTimes (l := l) k b)
        (linearBlockEnd (l := l) k b) U) = P b U)
    (hR : ∀ b U,
      wilsonReflectedBlockMark k F
        (nativeBlockData (s := cubeSides l) (linearBlockTimes (l := l) k b)
          (linearBlockEnd (l := l) k b) U) = R b U)
    (U : Configuration g l) :
    let e := wilsonFourthMomentCut k n c d F hL
    wilsonFourthMomentObservable k n c d F hL U =
      R (e.index ⟨0,0⟩) U * P (e.index ⟨2,0⟩) U *
        R (e.index ⟨4,0⟩) U * P (e.index ⟨6,0⟩) U := by
  let L : Fin 8 → ℕ := fun i => (wilsonFourthMomentBlocks k n c d F i).1
  let e := wilsonFourthMomentCut k n c d F hL
  let A : Fin 8 → ℂ := fun i =>
    (wilsonFourthMomentBlocks k n c d F i).2
      (transferEightPeriodicBlockData L e.index
        (transferSpatialLayers (s := cubeSides l) U,
          transferTemporalLayers (s := cubeSides l) U) i)
  change (∏ i, A i) =
    R (e.index ⟨0,0⟩) U * P (e.index ⟨2,0⟩) U *
      R (e.index ⟨4,0⟩) U * P (e.index ⟨6,0⟩) U
  let B : Fin 8 → ℂ :=
    ![R (e.index ⟨0,0⟩) U, 1, P (e.index ⟨2,0⟩) U, 1,
      R (e.index ⟨4,0⟩) U, 1, P (e.index ⟨6,0⟩) U, 1]
  have hAB : ∀ i, A i = B i := by
    intro i
    dsimp only [A]
    rw [eightCutData_linear L e]
    fin_cases i
    · exact hR _ _
    · rfl
    · exact hP _ _
    · rfl
    · exact hR _ _
    · rfl
    · exact hP _ _
    · rfl
  rw [show A = B from funext hAB]
  simp [B, Fin.prod_univ_succ, mul_assoc]

/-- A single fixed native product gives a cutoff/period-independent
bound on the actual four-mark readout, for any placements and gap
lengths, provided the exact native product identity and positive
physical separation hold. The lengths and mark may depend on N,p. -/
theorem fourthMoment_uniform_of_nativeProduct
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    {r : ℕ} (v : Fin r → C.book.Token) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p k n c d : ℕ,
        ∀ (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
          (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
            ((cubeSides (C.side N p)) timeAxis).val)
          (x : Fin r → YM.Lattice.Site (C.side N p)),
          YM.FullVolume.spaceout C δ (N,p) x →
          (∀ U : Configuration g (C.side N p),
            wilsonFourthMomentObservable k n c d F hL U =
              ∏ j, C.seen (N := N) (p := p) (v j) (x j) U) →
          wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL ≤ B := by
  obtain ⟨B,hB,hbound⟩ := nativeMoment_uniform_of_fixedBounds C h v δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with N hN
  intro p k n c d F hL x hx hread
  have hEq : wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL =
      ((wilsonFamily C).finiteMoment N p v x).re := by
    unfold wilsonPublicFourthMomentReal WilsonFamily.finiteMoment
    apply congrArg Complex.re
    apply integral_congr_ae
    exact Eventually.of_forall hread
  rw [hEq]
  exact (Complex.re_le_norm _).trans (hN p x hx)

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.nativeMoment_uniform_of_fixedBounds
#print axioms YangMills.WilsonNativeLocalization.nativeLinearMoment_uniform_of_fixedBounds
#print axioms YangMills.WilsonNativeLocalization.actualFunded_fixedBounds
#print axioms YangMills.WilsonNativeLocalization.fourthObservable_eq_placedReads
#print axioms YangMills.WilsonNativeLocalization.fourthMoment_uniform_of_nativeProduct
