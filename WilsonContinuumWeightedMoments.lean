import WilsonContinuumSeparatedMoments

/-!
# Stage 9X — Weighted native moments and compactly supported smears

Verified baseline: fa2d9c7c4ff3a8138f503153d11279a74dfad7e3
(755 standard-only axiom reports).

The uniform native correlation bound is chosen BEFORE arbitrary finite
sum indices and weights. The exact public smearing weights have uniform
total absolute mass, even for unbounded physical periods: their compact
support bounds the number of nonzero lattice samples by a fixed box.
The weighted estimate also controls the real four-mark expectation
once its exact separated weighted native product expansion is given.

This does not yet construct that expansion for the full dense voice
domain, establish the needed common physical separation, or prove the
continuum two-mark identification or weak-coupling seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization

open Filter MeasureTheory Function Set
open scoped BigOperators Topology Classical

variable {g : GaugeGroup}

/-- Uniform in the number of terms: the coefficient type, its cardinality,
weights and sites are all quantified AFTER the correlation bound. -/
theorem nativeWeightedMoment_uniform_of_fixedBounds
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    {n : ℕ} (v : Fin n → C.book.Token) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (ι : Type) [Fintype ι]
        (a : ι → ℂ) (x : ι → Fin n → YM.Lattice.Site (C.side N p)),
        (∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i)) →
        ‖∑ i, a i * (wilsonFamily C).finiteMoment N p v (x i)‖ ≤
          B * ∑ i, ‖a i‖ := by
  obtain ⟨B,hB,hb⟩ := nativeMoment_uniform_of_fixedBounds C h v δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with N hN
  intro p ι _ a x hx
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : a i = 0
  · simp [hi]
  · rw [norm_mul, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hN p (x i) (hx i hi)) (norm_nonneg _)

/-- The actual weight in the public mesh quadrature, including joint
arity normalization (a_N)^(4*n). -/
def publicSmearWeight (C : WilsonFamily g) (N p : ℕ)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n)
    (x : Fin n → Site (C.period p * C.denominator N)) : ℂ :=
  (C.mesh N : ℂ)^(4*n) * t (WithLp.toLp 2 fun i => C.place N p (x i))

theorem publicSmear_eq_weightedMoment (C : WilsonFamily g)
    (N p : ℕ) {n : ℕ} (v : Fin n → C.Token)
    (t : WilsonFamily.SeparatedTest n) :
    C.smear N p v t =
      ∑ x, publicSmearWeight C N p t x * C.finiteMoment N p v x := by
  unfold WilsonFamily.smear publicSmearWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- Compact support supplies one physical coordinate box and one
amplitude bound before N and p are chosen. -/
theorem publicTest_uniformBox {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ (R : ℕ) (M : ℝ), 0 ≤ M ∧
      (∀ z : Points n, t z ≠ 0 → ∀ i a, |z i a| ≤ (R : ℝ)) ∧
      ∀ z : Points n, ‖t z‖ ≤ M := by
  have hcoord (i : Fin n) (a : Axis) :
      ∃ r : ℝ, ∀ z ∈ tsupport t, |z i a| ≤ r := by
    obtain ⟨r,hr⟩ := (t.hasCompactSupport.image
      (show Continuous (fun z : Points n => |z i a|) from by fun_prop)).bddAbove
    exact ⟨r, fun z hz => hr ⟨z,hz,rfl⟩⟩
  choose r hr using hcoord
  let T : ℝ := ∑ i : Fin n, ∑ a : Axis, |r i a|
  obtain ⟨R,hR⟩ := exists_nat_ge T
  obtain ⟨m,hm⟩ := (t.hasCompactSupport.image
    (show Continuous (fun z : Points n => ‖t z‖) from t.continuous.norm)).bddAbove
  refine ⟨R,max 0 m,le_max_left _ _,?_,?_⟩
  · intro z hz i a
    have h1 : |r i a| ≤ ∑ b : Axis, |r i b| :=
      Finset.single_le_sum (fun b _ => abs_nonneg (r i b)) (Finset.mem_univ a)
    have h2 : (∑ b : Axis, |r i b|) ≤ T :=
      Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg (fun b _ => abs_nonneg (r j b)))
        (Finset.mem_univ i)
    exact (hr i a z (subset_closure hz)).trans
      ((le_abs_self _).trans (h1.trans (h2.trans hR)))
  · intro z
    by_cases hz : t z = 0
    · simp [hz]
    · exact (hm ⟨z,subset_closure hz,rfl⟩).trans (le_max_right _ _)

/-- Compact support bounds the actual sum of absolute quadrature weights
UNIFORMLY over both cutoff and physical volume. Count only nonzero
test values via centered integer representatives, not the full torus.
If the physical support is in [-R,R]^(4*n), at most (2 R D + 1)^(4*n)
sites contribute, where D is the mesh denominator. -/
theorem publicSmearWeight_uniform (C : WilsonFamily g) {n : ℕ}
    (t : WilsonFamily.SeparatedTest n) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N p : ℕ,
      (∑ x, ‖publicSmearWeight C N p t x‖) ≤ A := by
  obtain ⟨R,M,hM,hbox,hamp⟩ := publicTest_uniformBox t
  refine ⟨(2*(R:ℝ)+1)^(4*n)*M, by positivity, ?_⟩
  intro N p
  let D : ℕ := (C.denominator N).val
  have hDnat : 0 < D := (C.denominator N).pos
  have hD : 0 < (D : ℝ) := by exact_mod_cast hDnat
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  let X := Fin n → Site (C.period p * C.denominator N)
  let y (x : X) : Points n := WithLp.toLp 2 (fun i => C.place N p (x i))
  let s : Finset X := Finset.univ.filter (fun x => t (y x) ≠ 0)
  let z (x : X) (i : Fin n) (a : Axis) : ℤ := ZMod.valMinAbs (x i a)
  have hcoords (x : ↥s) (i : Fin n) (a : Axis) :
      -((R*D : ℕ) : ℤ) ≤ z x.val i a ∧ z x.val i a ≤ ((R*D : ℕ) : ℤ) := by
    have hx := (Finset.mem_filter.mp x.property).2
    have h := hbox (y x.val) hx i a
    change |(D:ℝ)⁻¹ * (z x.val i a : ℝ)| ≤ (R:ℝ) at h
    obtain ⟨hl,hu⟩ := abs_le.mp h
    have hmul : (D:ℝ)⁻¹ * (z x.val i a : ℝ) * D = (z x.val i a : ℝ) := by
      field_simp [hD.ne'] <;> ring
    have hl' := mul_le_mul_of_nonneg_right hl hD.le
    have hu' := mul_le_mul_of_nonneg_right hu hD.le
    rw [hmul] at hl' hu'
    constructor
    · exact_mod_cast (show -((R:ℝ)*(D:ℝ)) ≤ (z x.val i a : ℝ) by linarith)
    · exact_mod_cast hu'
  let f (x : ↥s) (i : Fin n) (a : Axis) : Fin (2*(R*D)+1) :=
    ⟨(z x.val i a + ((R*D : ℕ) : ℤ)).toNat, by
      have hc := hcoords x i a
      have hz0 : 0 ≤ z x.val i a + ((R*D : ℕ) : ℤ) := by omega
      have hz1 := Int.toNat_of_nonneg hz0
      omega⟩
  have hfinj : Function.Injective f := by
    intro x x' he
    apply Subtype.ext
    funext i a
    have hh := congrArg (fun q : Fin n → Axis → Fin (2*(R*D)+1) =>
      (q i a).val) he
    change (z x.val i a + ((R*D:ℕ):ℤ)).toNat =
      (z x'.val i a + ((R*D:ℕ):ℤ)).toNat at hh
    have hx := (hcoords x i a).1
    have hx' := (hcoords x' i a).1
    have hz : z x.val i a = z x'.val i a := by omega
    have hc := congrArg
      (fun w : ℤ => (w : ZMod (C.period p * C.denominator N).val)) hz
    simpa only [z, ZMod.coe_valMinAbs] using hc
  have hcard : s.card ≤ (2*(R*D)+1)^(4*n) := by
    calc
      s.card = Fintype.card ↥s := by simp
      _ ≤ Fintype.card (Fin n → Axis → Fin (2*(R*D)+1)) :=
        Fintype.card_le_of_injective f hfinj
      _ = (2*(R*D)+1)^(4*n) := by simp [Axis, Fintype.card_fun, ← pow_mul]
  have hcardR : (s.card : ℝ) ≤ (2*(R:ℝ)*(D:ℝ)+1)^(4*n) := by
    have hcast : (s.card:ℝ) ≤ (2*((R:ℝ)*(D:ℝ))+1)^(4*n) := by exact_mod_cast hcard
    simpa only [mul_assoc] using hcast
  have hcardR' : (s.card : ℝ) ≤ ((2*(R:ℝ)+1)*(D:ℝ))^(4*n) :=
    hcardR.trans (pow_le_pow_left₀ (by positivity)
      (by nlinarith only [hD1] : 2*(R:ℝ)*(D:ℝ)+1 ≤ (2*(R:ℝ)+1)*(D:ℝ)) _)
  have hsum : (∑ x ∈ s, ‖publicSmearWeight C N p t x‖) =
      ∑ x, ‖publicSmearWeight C N p t x‖ := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x _ hx
    have hz : t (y x) = 0 := by
      by_contra hh
      exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    unfold publicSmearWeight
    change ‖(C.mesh N : ℂ)^(4*n) * t (y x)‖ = 0
    rw [hz,mul_zero,norm_zero]
  have hterm (x : X) : ‖publicSmearWeight C N p t x‖ ≤
      ((D:ℝ)⁻¹)^(4*n)*M := by
    unfold publicSmearWeight
    change ‖(((D:ℝ)⁻¹ : ℝ) : ℂ)^(4*n) * t (y x)‖ ≤ _
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hD.le)]
    exact mul_le_mul_of_nonneg_left (hamp _) (by positivity)
  have hcancel : (D:ℝ)^(4*n) * ((D:ℝ)⁻¹)^(4*n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hD.ne', one_pow]
  calc
    (∑ x, ‖publicSmearWeight C N p t x‖) =
        ∑ x ∈ s, ‖publicSmearWeight C N p t x‖ := hsum.symm
    _ ≤ ∑ _x ∈ s, ((D:ℝ)⁻¹)^(4*n)*M :=
      Finset.sum_le_sum (fun x _ => hterm x)
    _ = (s.card:ℝ)*(((D:ℝ)⁻¹)^(4*n)*M) := by simp [nsmul_eq_mul]
    _ ≤ ((2*(R:ℝ)+1)*(D:ℝ))^(4*n)*(((D:ℝ)⁻¹)^(4*n)*M) :=
      mul_le_mul_of_nonneg_right hcardR' (by positivity)
    _ = (2*(R:ℝ)+1)^(4*n)*M := by
      rw [mul_pow]
      calc
        _ = (2*(R:ℝ)+1)^(4*n)*((D:ℝ)^(4*n)*((D:ℝ)⁻¹)^(4*n))*M := by ring
        _ = _ := by rw [hcancel,mul_one]

/-- Consequently actual public smears have a uniform bound wherever
the nonzero test samples obey the common physical separation condition. -/
theorem nativeSmear_uniform_of_separation
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    {n : ℕ} (v : Fin n → C.book.Token) (t : WilsonFamily.SeparatedTest n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        (∀ x, publicSmearWeight (wilsonFamily C) N p t x ≠ 0 →
          YM.FullVolume.spaceout C δ (N,p) x) →
        ‖(wilsonFamily C).smear N p v t‖ ≤ K := by
  obtain ⟨B,hB,hb⟩ := nativeWeightedMoment_uniform_of_fixedBounds C h v δ hδ
  obtain ⟨A,hA,ha⟩ := publicSmearWeight_uniform (wilsonFamily C) t
  refine ⟨B*A,mul_nonneg hB hA,?_⟩
  filter_upwards [hb] with N hN
  intro p hx
  rw [publicSmear_eq_weightedMoment]
  exact (hN p (Fin n → YM.Lattice.Site (C.side N p))
    (publicSmearWeight (wilsonFamily C) N p t) (fun x => x) hx).trans (mul_le_mul_of_nonneg_left (ha N p) hB)

/-- The exact real four-mark expectation of a weighted native-product
expansion, with no extra integrability hypothesis: each native product
is integrable under the original Wilson law, by the actual construction. -/
theorem fourthMoment_eq_nativeWeightedProducts
    (C : YM.Family g.core) (N p k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.side N p)) timeAxis).val)
    {r : ℕ} (v : Fin r → C.book.Token)
    (ι : Type) [Fintype ι] (a : ι → ℂ)
    (x : ι → Fin r → YM.Lattice.Site (C.side N p))
    (hread : ∀ U : Configuration g (C.side N p),
      wilsonFourthMomentObservable k n c d F hL U =
        ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v j) (x i j) U) :
    wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL =
      (∑ i, a i * (wilsonFamily C).finiteMoment N p v (x i)).re := by
  let μ := wilsonLaw g (C.side N p) (C.beta N p) g.core.probHaar
  let W (i : ι) (U : Configuration g (C.side N p)) :=
    ∏ j, C.seen (N := N) (p := p) (v j) (x i j) U
  have hi (i : ι) : Integrable (W i) μ := by
    dsimp only [μ]
    rw [law_eq]
    exact C.integrableR v (x i)
  change (∫ U, wilsonFourthMomentObservable k n c d F hL U ∂μ).re =
    (∑ i, a i * (∫ U, W i U ∂μ)).re
  apply congrArg Complex.re
  calc
    (∫ U, wilsonFourthMomentObservable k n c d F hL U ∂μ) =
        ∫ U, ∑ i, a i * W i U ∂μ :=
      integral_congr_ae (Eventually.of_forall hread)
    _ = ∑ i, ∫ U, a i * W i U ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ => (hi i).const_mul (a i))]
    _ = ∑ i, a i * (∫ U, W i U ∂μ) := by
      simp only [integral_const_mul]

/-- A single estimate valid for EACH genuine four-mark layout and
arbitrarily many terms. The remaining geometric construction must
provide the exact expansion hread, separation for its nonzero terms,
and a common bound on its total absolute weight. -/
theorem fourthMoment_uniform_of_nativeWeightedProducts
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    {r : ℕ} (v : Fin r → C.book.Token) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p k n c d : ℕ,
        ∀ (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
          (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
            ((cubeSides (C.side N p)) timeAxis).val)
          (ι : Type) [Fintype ι] (a : ι → ℂ)
          (x : ι → Fin r → YM.Lattice.Site (C.side N p)),
          (∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i)) →
          (∀ U : Configuration g (C.side N p),
            wilsonFourthMomentObservable k n c d F hL U =
              ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v j) (x i j) U) →
          wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL ≤
            B * ∑ i, ‖a i‖ := by
  obtain ⟨B,hB,hb⟩ := nativeWeightedMoment_uniform_of_fixedBounds C h v δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [hb] with N hN
  intro p k n c d F hL ι _ a x hx hread
  rw [fourthMoment_eq_nativeWeightedProducts C N p k n c d F hL v ι a x hread]
  exact (Complex.re_le_norm _).trans (hN p ι a x hx)

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.nativeWeightedMoment_uniform_of_fixedBounds
#print axioms YangMills.WilsonNativeLocalization.publicSmearWeight
#print axioms YangMills.WilsonNativeLocalization.publicSmear_eq_weightedMoment
#print axioms YangMills.WilsonNativeLocalization.publicTest_uniformBox
#print axioms YangMills.WilsonNativeLocalization.publicSmearWeight_uniform
#print axioms YangMills.WilsonNativeLocalization.nativeSmear_uniform_of_separation
#print axioms YangMills.WilsonNativeLocalization.fourthMoment_eq_nativeWeightedProducts
#print axioms YangMills.WilsonNativeLocalization.fourthMoment_uniform_of_nativeWeightedProducts
