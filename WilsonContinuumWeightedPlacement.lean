import WilsonContinuumWeightedMoments

/-!
# Stage 9Y — Weighted block placement and actual four-mark expansion

Verified baseline: a16e01698c89aa39b7f2260255c787f5b5fd08d0
(763 standard-only axiom reports).

A fixed finite palette of native token words, with varying arities, can
be summed over arbitrarily many lattice sites. Combine 9V's exact
forward/reflected monomial localizations into one measurable mark.
Expand its actual eight-segment observable, concatenate four token
words, and use the 9W/9X estimate with a fixed palette of four-word
patterns. The bound is proportional to the fourth power of total
absolute weight, independent of cutoff, period or number of terms.

Compact support also gives uniform separation of each original test
inside a sufficiently large physical period. The necessary cross-mark
separation of combined terms and the placement of the chosen dense
continuum tests remain to be established. No spectral identification or defect seed is assumed.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter MeasureTheory Function Set
open scoped BigOperators Topology Classical ComplexConjugate

variable {g : GaugeGroup}

/-- A bound uniform over a finite FIXED palette, including words
of differing arity; the chosen pattern, arbitrary finite index
type, coefficients and sites can vary after the cutoff is chosen. -/
theorem nativePatternMoment_uniform_of_fixedBounds
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    (J : Type) [Fintype J] (r : J → ℕ)
    (v : ∀ j : J, Fin (r j) → C.book.Token)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ (p : ℕ) (ι : Type) [Fintype ι]
        (pat : ι → J) (a : ι → ℂ)
        (x : ∀ i : ι, Fin (r (pat i)) → YM.Lattice.Site (C.side N p)),
        (∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i)) →
        ‖∑ i, a i * (wilsonFamily C).finiteMoment N p (v (pat i)) (x i)‖ ≤
          B * ∑ i, ‖a i‖ := by
  choose b hb0 hb using
    fun j : J => nativeMoment_uniform_of_fixedBounds C h (v j) δ hδ
  let B := ∑ j, b j
  refine ⟨B, Finset.sum_nonneg (fun j _ => hb0 j), ?_⟩
  have hall : ∀ᶠ N : ℕ in atTop, ∀ j : J, ∀ p : ℕ,
      ∀ x : Fin (r j) → YM.Lattice.Site (C.side N p),
        YM.FullVolume.spaceout C δ (N,p) x →
          ‖(wilsonFamily C).finiteMoment N p (v j) x‖ ≤ b j :=
    eventually_all.mpr hb
  filter_upwards [hall] with N hN
  intro p ι _ pat a x hx
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases ha : a i = 0
  · simp [ha]
  · rw [norm_mul, mul_comm B]
    have hle : b (pat i) ≤ B :=
      Finset.single_le_sum (fun j _ => hb0 j) (Finset.mem_univ (pat i))
    exact mul_le_mul_of_nonneg_left
      ((hN (pat i) p (x i) (hx i ha)).trans hle) (norm_nonneg _)

/-- The literal sites and labels at a forward or reflected block. -/
def ordinaryPlacedSites {l : ℕ+} {r : ℕ} (b : ZMod l.val)
    (x : Fin r → YM.Lattice.Site l) : Fin r → YM.Lattice.Site l :=
  fun j => @HAdd.hAdd (YM.Lattice.Site l) (YM.Lattice.Site l)
    (YM.Lattice.Site l) inferInstance (x j)
    (transferJoinSite (s := cubeSides l) b 0)

def reflectedPlacedSites {l : ℕ+} {r : ℕ} (k : ℕ) (b : ZMod l.val)
    (x : Fin r → YM.Lattice.Site l) : Fin r → YM.Lattice.Site l :=
  fun j => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
    (transferJoinSite (s := cubeSides l) (linearBlockEnd (l := l) k b) 0) (x j)

/-- An entire finite weighted polynomial has ONE mark, even with
different native words and arities. Zero terms need no stencil coverage.
The same mark works for every forward and reflected placement, with
complex conjugation of the coefficients on the reflected side. -/
theorem nativeWeighted_placedMarks (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (N p k : ℕ) (ι : Type) [Fintype ι]
    (r : ι → ℕ) (v : ∀ i : ι, Fin (r i) → C.book.Token)
    (a : ι → ℂ)
    (x : ∀ i : ι, Fin (r i) → YM.Lattice.Site (C.side N p))
    (t : ∀ i : ι, Fin (r i) → ℤ)
    (hv : ∀ i, a i ≠ 0 → ∀ j, C.ref (v i j).1 ≤ N)
    (hx : ∀ i, a i ≠ 0 → ∀ j, x i j YM.timeAxis = (t i j : ZMod (C.side N p).val))
    (hlo : ∀ i, a i ≠ 0 → ∀ j, (stencilTimeRadius C (v i j).1 : ℤ) ≤ t i j)
    (hhi : ∀ i, a i ≠ 0 → ∀ j,
      t i j + (stencilTimeRadius C (v i j).1 : ℤ) ≤ (k : ℤ)) :
    ∃ F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ,
      Measurable F ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ q, ‖F q‖ ≤ M) ∧
      ∀ (b : ZMod (C.side N p).val) (U : Configuration g (C.side N p)),
        F (nativeBlockData (s := cubeSides (C.side N p))
          (linearBlockTimes (l := C.side N p) k b)
          (linearBlockEnd (l := C.side N p) k b) U) =
          (∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v i j)
            (ordinaryPlacedSites b (x i) j) U) ∧
        wilsonReflectedBlockMark k F
          (nativeBlockData (s := cubeSides (C.side N p))
            (linearBlockTimes (l := C.side N p) k b)
            (linearBlockEnd (l := C.side N p) k b) U) =
          ∑ i, conj (a i) * ∏ j, C.seen (N := N) (p := p)
            (C.book.reflectedToken YM.timeAxis (v i j))
            (reflectedPlacedSites k b (x i) j) U := by
  have hterm (i : ι) :
      ∃ F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ,
        Measurable F ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ q, ‖F q‖ ≤ M) ∧
        ∀ (b : ZMod (C.side N p).val) (U : Configuration g (C.side N p)),
          F (nativeBlockData (s := cubeSides (C.side N p))
            (linearBlockTimes (l := C.side N p) k b)
            (linearBlockEnd (l := C.side N p) k b) U) =
              a i * ∏ j, C.seen (N := N) (p := p) (v i j)
                (ordinaryPlacedSites b (x i) j) U ∧
          wilsonReflectedBlockMark k F (nativeBlockData (s := cubeSides (C.side N p))
            (linearBlockTimes (l := C.side N p) k b)
            (linearBlockEnd (l := C.side N p) k b) U) =
              conj (a i) * ∏ j, C.seen (N := N) (p := p)
                (C.book.reflectedToken YM.timeAxis (v i j))
                (reflectedPlacedSites k b (x i) j) U := by
    by_cases ha : a i = 0
    · refine ⟨fun _ => 0, measurable_const, 0, le_rfl, ?_, ?_⟩
      · intro q
        simp
      · intro b U
        simp [ha, wilsonReflectedBlockMark, transferReflectedMark]
    · obtain ⟨G,hG,M,hM,hbound,hread⟩ :=
        nativeProduct_placedMarks C hMade hReg N p k (r i) (v i) (hv i ha)
          (x i) (t i) (hx i ha) (hlo i ha) (hhi i ha)
      refine ⟨fun q => a i * G q, measurable_const.mul hG, ‖a i‖*M,
        mul_nonneg (norm_nonneg _) hM, ?_, ?_⟩
      · intro q
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound q) (norm_nonneg _)
      · intro b U
        constructor
        · simpa only [ordinaryPlacedSites] using
            congrArg (fun z : ℂ => a i * z) (hread b U).1
        · have hr := (hread b U).2
          unfold wilsonReflectedBlockMark transferReflectedMark at hr ⊢
          rw [map_mul, hr] <;> rfl
  choose G hG M hM hbound hread using hterm
  let F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ :=
    fun q => ∑ i, G i q
  refine ⟨F, ?_, ∑ i, M i, Finset.sum_nonneg (fun i _ => hM i), ?_, ?_⟩
  · exact Finset.measurable_sum _ (fun i _ => hG i)
  · intro q
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hbound i q)
  · intro b U
    constructor
    · exact Finset.sum_congr rfl (fun i _ => (hread i b U).1)
    · unfold wilsonReflectedBlockMark transferReflectedMark at hread ⊢
      change conj (∑ i, G i _) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun i _ => (hread i b U).2)

/-- Fixed quartet palette and concatenated native word, ordered
R, P, R, P as in the genuine eight-segment observable. -/
def quartetArity {J : Type} (r : J → ℕ) (q : J × J × J × J) : ℕ :=
  r q.1 + (r q.2.1 + (r q.2.2.1 + r q.2.2.2))

def quartetLabels (C : YM.Family g.core) {J : Type} (r : J → ℕ)
    (v : ∀ j : J, Fin (r j) → C.book.Token) (q : J × J × J × J) :
    Fin (quartetArity r q) → C.book.Token :=
  Fin.addCases (fun j => C.book.reflectedToken YM.timeAxis (v q.1 j))
    (Fin.addCases (v q.2.1)
      (Fin.addCases (fun j => C.book.reflectedToken YM.timeAxis (v q.2.2.1 j))
        (v q.2.2.2)))

def quartetSites {l : ℕ+} {ι : Type} (r : ι → ℕ)
    (x : ∀ i : ι, Fin (r i) → YM.Lattice.Site l)
    (k : ℕ) (b0 b1 b2 b3 : ZMod l.val) (q : ι × ι × ι × ι) :
    Fin (quartetArity r q) → YM.Lattice.Site l :=
  Fin.addCases (reflectedPlacedSites k b0 (x q.1))
    (Fin.addCases (ordinaryPlacedSites b1 (x q.2.1))
      (Fin.addCases (reflectedPlacedSites k b2 (x q.2.2.1))
        (ordinaryPlacedSites b3 (x q.2.2.2))))

def quartetPattern {J ι : Type} (pat : ι → J) (q : ι × ι × ι × ι) :
    J × J × J × J := (pat q.1,pat q.2.1,pat q.2.2.1,pat q.2.2.2)

def quartetWeight {ι : Type} (a : ι → ℂ) (q : ι × ι × ι × ι) : ℂ :=
  conj (a q.1) * (a q.2.1 * (conj (a q.2.2.1) * a q.2.2.2))

/-- Expansion of four finite sums using a single quartet index.
Reflected coefficients are conjugated, not replaced by their norms. -/
theorem quartet_sum_expand {ι : Type} [Fintype ι]
    (A B D E : ι → ℂ) :
    (∑ i, A i) * (∑ j, B j) * (∑ h, D h) * (∑ l, E l) =
      ∑ q : ι × ι × ι × ι, A q.1 * (B q.2.1 * (D q.2.2.1 * E q.2.2.2)) := by
  simp only [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Total absolute weight of the genuine four-fold expansion. -/
theorem quartetWeight_mass {ι : Type} [Fintype ι] (a : ι → ℂ) :
    (∑ q : ι × ι × ι × ι, ‖quartetWeight a q‖) = (∑ i, ‖a i‖)^4 := by
  simp only [quartetWeight, norm_mul, RCLike.norm_conj, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc] <;> ring

/-- Split two concatenated label/site maps together.  This helper uses
the concrete sum of the two Fin arities, rather than asking simp to
infer that sum through a dependent quartet index. -/
private theorem product_addCases_pair {a b : ℕ} {X Y : Type*}
    (f : X → Y → ℂ) (u₁ : Fin a → X) (u₂ : Fin b → X)
    (w₁ : Fin a → Y) (w₂ : Fin b → Y) :
    (∏ i : Fin (a+b), f (Fin.addCases u₁ u₂ i) (Fin.addCases w₁ w₂ i)) =
      (∏ i, f (u₁ i) (w₁ i)) * (∏ i, f (u₂ i) (w₂ i)) := by
  rw [Fin.prod_univ_add] <;> simp

/-- Product over the concatenated lattice word equals the four
individual native products in the actual orientation and placement. -/
theorem quartet_product_eq (C : YM.Family g.core) (N p k : ℕ)
    {J ι : Type} (r : J → ℕ) (v : ∀ j : J, Fin (r j) → C.book.Token)
    (pat : ι → J)
    (x : ∀ i : ι, Fin (r (pat i)) → YM.Lattice.Site (C.side N p))
    (b0 b1 b2 b3 : ZMod (C.side N p).val) (q : ι × ι × ι × ι)
    (U : Configuration g (C.side N p)) :
    (∏ j, C.seen (N := N) (p := p)
      (quartetLabels C r v (quartetPattern pat q) j)
      (quartetSites (r ∘ pat) x k b0 b1 b2 b3 q j) U) =
      (∏ j, C.seen (N := N) (p := p)
        (C.book.reflectedToken YM.timeAxis (v (pat q.1) j))
        (reflectedPlacedSites k b0 (x q.1) j) U) *
      ((∏ j, C.seen (N := N) (p := p) (v (pat q.2.1) j)
        (ordinaryPlacedSites b1 (x q.2.1) j) U) *
      ((∏ j, C.seen (N := N) (p := p)
        (C.book.reflectedToken YM.timeAxis (v (pat q.2.2.1) j))
        (reflectedPlacedSites k b2 (x q.2.2.1) j) U) *
      (∏ j, C.seen (N := N) (p := p) (v (pat q.2.2.2) j)
        (ordinaryPlacedSites b3 (x q.2.2.2) j) U))) := by
  let f : C.book.Token → YM.Lattice.Site (C.side N p) → ℂ :=
    fun w y => C.seen (N := N) (p := p) w y U
  let V0 : Fin (r (pat q.1)) → C.book.Token :=
    fun j => C.book.reflectedToken YM.timeAxis (v (pat q.1) j)
  let V1 : Fin (r (pat q.2.1)) → C.book.Token := v (pat q.2.1)
  let V2 : Fin (r (pat q.2.2.1)) → C.book.Token :=
    fun j => C.book.reflectedToken YM.timeAxis (v (pat q.2.2.1) j)
  let V3 : Fin (r (pat q.2.2.2)) → C.book.Token := v (pat q.2.2.2)
  let X0 : Fin (r (pat q.1)) → YM.Lattice.Site (C.side N p) :=
    reflectedPlacedSites k b0 (x q.1)
  let X1 : Fin (r (pat q.2.1)) → YM.Lattice.Site (C.side N p) :=
    ordinaryPlacedSites b1 (x q.2.1)
  let X2 : Fin (r (pat q.2.2.1)) → YM.Lattice.Site (C.side N p) :=
    reflectedPlacedSites k b2 (x q.2.2.1)
  let X3 : Fin (r (pat q.2.2.2)) → YM.Lattice.Site (C.side N p) :=
    ordinaryPlacedSites b3 (x q.2.2.2)
  change
    (∏ j : Fin (r (pat q.1) + (r (pat q.2.1) +
      (r (pat q.2.2.1) + r (pat q.2.2.2)))),
      f (Fin.addCases V0 (Fin.addCases V1 (Fin.addCases V2 V3)) j)
        (Fin.addCases X0 (Fin.addCases X1 (Fin.addCases X2 X3)) j)) =
    (∏ j, f (V0 j) (X0 j)) *
      ((∏ j, f (V1 j) (X1 j)) *
        ((∏ j, f (V2 j) (X2 j)) * (∏ j, f (V3 j) (X3 j))))
  rw [product_addCases_pair f V0 (Fin.addCases V1 (Fin.addCases V2 V3))
        X0 (Fin.addCases X1 (Fin.addCases X2 X3)),
      product_addCases_pair f V1 (Fin.addCases V2 V3) X1 (Fin.addCases X2 X3),
      product_addCases_pair f V2 V3 X2 X3]

/-- Exact weighted expansion at the actual canonical four-mark starts.
The hypotheses hP,hR are precisely the two outputs of
nativeWeighted_placedMarks. No assumption of an expanded observable. -/
theorem fourthObservable_eq_weightedPlacedProducts
    (C : YM.Family g.core) (N p k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.side N p)) timeAxis).val)
    {J ι : Type} [Fintype ι] (r : J → ℕ)
    (v : ∀ j : J, Fin (r j) → C.book.Token) (pat : ι → J)
    (a : ι → ℂ)
    (x : ∀ i : ι, Fin (r (pat i)) → YM.Lattice.Site (C.side N p))
    (hP : ∀ b U,
      F (nativeBlockData (s := cubeSides (C.side N p))
        (linearBlockTimes (l := C.side N p) k b)
        (linearBlockEnd (l := C.side N p) k b) U) =
        ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v (pat i) j)
          (ordinaryPlacedSites b (x i) j) U)
    (hR : ∀ b U,
      wilsonReflectedBlockMark k F
        (nativeBlockData (s := cubeSides (C.side N p))
          (linearBlockTimes (l := C.side N p) k b)
          (linearBlockEnd (l := C.side N p) k b) U) =
        ∑ i, conj (a i) * ∏ j, C.seen (N := N) (p := p)
          (C.book.reflectedToken YM.timeAxis (v (pat i) j))
          (reflectedPlacedSites k b (x i) j) U)
    (U : Configuration g (C.side N p)) :
    let e := wilsonFourthMomentCut k n c d F hL
    wilsonFourthMomentObservable k n c d F hL U =
      ∑ q : ι × ι × ι × ι, quartetWeight a q *
        ∏ j, C.seen (N := N) (p := p)
          (quartetLabels C r v (quartetPattern pat q) j)
          (quartetSites (r ∘ pat) x k (e.index ⟨0,0⟩) (e.index ⟨2,0⟩)
            (e.index ⟨4,0⟩) (e.index ⟨6,0⟩) q j) U := by
  let P (b : ZMod (C.side N p).val) (U : Configuration g (C.side N p)) :=
    ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v (pat i) j)
      (ordinaryPlacedSites b (x i) j) U
  let R (b : ZMod (C.side N p).val) (U : Configuration g (C.side N p)) :=
    ∑ i, conj (a i) * ∏ j, C.seen (N := N) (p := p)
      (C.book.reflectedToken YM.timeAxis (v (pat i) j))
      (reflectedPlacedSites k b (x i) j) U
  dsimp only
  rw [fourthObservable_eq_placedReads k n c d F hL P R hP hR U]
  dsimp only [P,R]
  rw [quartet_sum_expand]
  apply Finset.sum_congr rfl
  intro q _
  rw [quartet_product_eq C N p k r v pat x _ _ _ _ q U]
  unfold quartetWeight
  ring

/-- Exact actual four-mark integration for any finite expansion with
varying native arities; native integrability is inherited from the
fixed Family on the genuine Wilson law. -/
theorem fourthMoment_eq_patternProducts
    (C : YM.Family g.core) (N p k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.side N p)) timeAxis).val)
    (ι : Type) [Fintype ι] (r : ι → ℕ)
    (v : ∀ i : ι, Fin (r i) → C.book.Token) (a : ι → ℂ)
    (x : ∀ i : ι, Fin (r i) → YM.Lattice.Site (C.side N p))
    (hread : ∀ U : Configuration g (C.side N p),
      wilsonFourthMomentObservable k n c d F hL U =
        ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v i j) (x i j) U) :
    wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL =
      (∑ i, a i * (wilsonFamily C).finiteMoment N p (v i) (x i)).re := by
  let μ := wilsonLaw g (C.side N p) (C.beta N p) g.core.probHaar
  let W (i : ι) (U : Configuration g (C.side N p)) :=
    ∏ j, C.seen (N := N) (p := p) (v i j) (x i j) U
  have hi (i : ι) : Integrable (W i) μ := by
    dsimp only [μ]
    rw [law_eq]
    exact C.integrableR (v i) (x i)
  change (∫ U, wilsonFourthMomentObservable k n c d F hL U ∂μ).re =
    (∑ i, a i * (∫ U, W i U ∂μ)).re
  apply congrArg Complex.re
  calc
    (∫ U, wilsonFourthMomentObservable k n c d F hL U ∂μ) =
        ∫ U, ∑ i, a i * W i U ∂μ :=
      integral_congr_ae (Eventually.of_forall hread)
    _ = ∑ i, ∫ U, a i * W i U ∂μ := by
      rw [integral_finsetSum Finset.univ (fun i _ => (hi i).const_mul (a i))]
    _ = ∑ i, a i * (∫ U, W i U ∂μ) := by simp only [integral_const_mul]

/-- Actual fourth-moment bound for the localized weighted mark. Its
constant is selected from the fixed quartet palette, BEFORE cutoffs,
volumes, cut lengths, site sums or placements are chosen. -/
theorem fourthMoment_uniform_of_weightedPlacedMarks
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    (J : Type) [Fintype J] (r : J → ℕ)
    (v : ∀ j : J, Fin (r j) → C.book.Token) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p k n c d : ℕ,
        ∀ (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
        (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
          ((cubeSides (C.side N p)) timeAxis).val)
        (ι : Type) [Fintype ι] (pat : ι → J) (a : ι → ℂ)
        (x : ∀ i : ι, Fin (r (pat i)) → YM.Lattice.Site (C.side N p)),
        (∀ b U,
          F (nativeBlockData (s := cubeSides (C.side N p))
            (linearBlockTimes (l := C.side N p) k b)
            (linearBlockEnd (l := C.side N p) k b) U) =
            ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v (pat i) j)
              (ordinaryPlacedSites b (x i) j) U) →
        (∀ b U,
          wilsonReflectedBlockMark k F
            (nativeBlockData (s := cubeSides (C.side N p))
              (linearBlockTimes (l := C.side N p) k b)
              (linearBlockEnd (l := C.side N p) k b) U) =
            ∑ i, conj (a i) * ∏ j, C.seen (N := N) (p := p)
              (C.book.reflectedToken YM.timeAxis (v (pat i) j))
              (reflectedPlacedSites k b (x i) j) U) →
        (let e := wilsonFourthMomentCut k n c d F hL
         ∀ q : ι × ι × ι × ι, quartetWeight a q ≠ 0 →
          YM.FullVolume.spaceout C δ (N,p)
            (quartetSites (r ∘ pat) x k (e.index ⟨0,0⟩) (e.index ⟨2,0⟩)
              (e.index ⟨4,0⟩) (e.index ⟨6,0⟩) q)) →
        wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL ≤
          B * (∑ i, ‖a i‖)^4 := by
  obtain ⟨B,hB,hbound⟩ := nativePatternMoment_uniform_of_fixedBounds C h
    (J × J × J × J) (quartetArity r) (quartetLabels C r v) δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with N hN
  intro p k n c d F hL ι _ pat a x hP hR hsep
  let e := wilsonFourthMomentCut k n c d F hL
  let X (q : ι × ι × ι × ι) :=
    quartetSites (r ∘ pat) x k (e.index ⟨0,0⟩) (e.index ⟨2,0⟩)
      (e.index ⟨4,0⟩) (e.index ⟨6,0⟩) q
  have hr := fourthMoment_eq_patternProducts C N p k n c d F hL
    (ι × ι × ι × ι) (quartetArity r ∘ quartetPattern pat)
    (fun q => quartetLabels C r v (quartetPattern pat q)) (quartetWeight a) X
    (fourthObservable_eq_weightedPlacedProducts C N p k n c d F hL r v pat a x hP hR)
  rw [hr, ← quartetWeight_mass a]
  exact (Complex.re_le_norm _).trans
    (hN p (ι × ι × ι × ι) (quartetPattern pat) (quartetWeight a) X hsep)

/-- Compact support inside the separated configuration open set gives
a strictly positive common coordinate-distance lower bound for every
distinct slot pair, including at support boundary points. -/
theorem publicTest_uniformSpread {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ z : Points n, z ∈ tsupport t → ∀ i j : Fin n, i ≠ j →
        4*δ ≤ ∑ a : Axis, |z i a - z j a| := by
  have hp (i j : Fin n) :
      ∃ d : ℝ, 0 < d ∧ ∀ z : Points n, z ∈ tsupport t → i ≠ j →
        d ≤ ∑ a : Axis, |z i a - z j a| := by
    by_cases hij : i = j
    · exact ⟨1,by norm_num,fun z hz h => (h hij).elim⟩
    by_cases he : (tsupport t).Nonempty
    · let f (z : Points n) := ∑ a : Axis, |z i a - z j a|
      have hf : Continuous f := by
        exact continuous_finsetSum _ (fun a _ => by fun_prop)
      obtain ⟨z,hz,hmin⟩ := t.hasCompactSupport.exists_isMinOn he hf.continuousOn
      have hpos : 0 < f z := by
        by_contra! hn
        have hsame : z i = z j := by
          apply PiLp.ext
          intro a
          have hle : |z i a-z j a| ≤ f z :=
            Finset.single_le_sum (fun b _ => abs_nonneg (z i b-z j b))
              (Finset.mem_univ a)
          exact sub_eq_zero.mp (abs_eq_zero.mp
            (le_antisymm (hle.trans hn) (abs_nonneg _)))
        have hinj : Function.Injective z.ofLp := t.tsupport_subset hz
        exact hij (hinj hsame)
      refine ⟨f z,hpos,?_⟩
      intro w hw _
      exact hmin hw
    · exact ⟨1,by norm_num,fun z hz _ => (he ⟨z,hz⟩).elim⟩
  choose d hd hdist using hp
  let S : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, (d i j)⁻¹
  have hS : 0 < S := by
    unfold S
    have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (d i j)⁻¹ :=
      Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (hd i j).le))
    linarith
  refine ⟨(1/S)/4,by positivity,?_⟩
  intro z hz i j hij
  have h1 : (d i j)⁻¹ ≤ ∑ a : Fin n, (d i a)⁻¹ :=
    Finset.single_le_sum (fun a _ => inv_nonneg.mpr (hd i a).le)
      (Finset.mem_univ j)
  have h2 : (∑ a : Fin n, (d i a)⁻¹) ≤
      ∑ b : Fin n, ∑ a : Fin n, (d b a)⁻¹ :=
    Finset.single_le_sum
      (fun b _ => Finset.sum_nonneg (fun a _ => inv_nonneg.mpr (hd b a).le))
      (Finset.mem_univ i)
  have h3 : (d i j)⁻¹ ≤ S := by
    unfold S
    linarith only [h1,h2]
  have h4 := mul_le_mul_of_nonneg_right h3 (hd i j).le
  rw [inv_mul_cancel₀ (hd i j).ne'] at h4
  have h5 : 1/S ≤ d i j := (div_le_iff₀ hS).2 (by simpa [mul_comm] using h4)
  calc
    4*((1/S)/4) = 1/S := by ring
    _ ≤ d i j := h5
    _ ≤ _ := hdist i j z hz hij

/-- At sufficiently large physical period, every nonzero sample of an
original compactly supported separated test is uniformly separated in
the actual native periodic metric. This checks the no-wrap condition
on pair differences, not merely the positions themselves. -/
theorem nativeSmearWeight_spaceout_largeVolume (C : YM.Family g.core)
    {n : ℕ} (t : WilsonFamily.SeparatedTest n) :
    ∃ (δ : ℝ) (R : ℕ), 0 < δ ∧
      ∀ N p : ℕ, 4*(R:ℝ) < ((C.S.period p).val : ℝ) →
        ∀ x : Fin n → YM.Lattice.Site (C.side N p),
          publicSmearWeight (wilsonFamily C) N p t x ≠ 0 →
          YM.FullVolume.spaceout C δ (N,p) x := by
  obtain ⟨δ,hδ,hspread⟩ := publicTest_uniformSpread t
  obtain ⟨R,M,hM,hbox,hamp⟩ := publicTest_uniformBox t
  refine ⟨δ,R,hδ,?_⟩
  intro N p hperiod x hx i j hij
  let z : Points n := WithLp.toLp 2 (fun i => (wilsonFamily C).place N p (x i))
  have ht : t z ≠ 0 := by
    intro hz
    apply hx
    simp only [publicSmearWeight]
    change _ * t z = 0
    rw [hz,mul_zero]
  have hz : z ∈ tsupport t := subset_closure ht
  let q : YM.Lattice.Cover := YM.Lattice.lift (x i) - YM.Lattice.lift (x j)
  have ha := C.S.a_pos N
  have hside : C.S.a N * ((C.side N p).val : ℝ) = ((C.S.period p).val : ℝ) :=
    C.S.span_side N p
  have hdiff (b : Axis) : z i b - z j b = C.S.a N * (q b : ℝ) := by
    change C.S.a N * (YM.Lattice.lift (x i) b : ℝ) -
      C.S.a N * (YM.Lattice.lift (x j) b : ℝ) = _
    simp only [q, Pi.sub_apply, Int.cast_sub, mul_sub]
  have hcenter (b : Axis) :
      -((C.side N p).val : ℤ) < 2*q b ∧ 2*q b ≤ ((C.side N p).val : ℤ) := by
    obtain ⟨hi1,hi2⟩ := abs_le.mp (hbox z ht i b)
    obtain ⟨hj1,hj2⟩ := abs_le.mp (hbox z ht j b)
    have h1 : -(2*(R:ℝ)) ≤ C.S.a N * (q b : ℝ) := by
      rw [← hdiff]
      linarith
    have h2 : C.S.a N * (q b : ℝ) ≤ 2*(R:ℝ) := by
      rw [← hdiff]
      linarith
    have hl : -((C.side N p).val : ℝ) < 2*(q b : ℝ) := by
      by_contra! hh
      have hh' := mul_le_mul_of_nonneg_left hh ha.le
      nlinarith only [hh',hside,h1,hperiod]
    have hu : 2*(q b : ℝ) ≤ ((C.side N p).val : ℝ) := by
      by_contra! hh
      have hh' := mul_lt_mul_of_pos_left hh ha
      nlinarith only [hh',hside,h2,hperiod]
    exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩
  have hlift : YM.Lattice.lift (x i - x j) = q := by
    apply YM.Lattice.lift_eq_iff.mpr
    refine ⟨?_,hcenter⟩
    simp [q,map_sub]
  have hc (b : Axis) : |z i b-z j b| ≤
      C.S.a N * (YM.Lattice.separation (x i) (x j) : ℝ) := by
    have hh := YM.Lattice.component_le (x i - x j) b
    rw [hlift] at hh
    have hhR : ((q b).natAbs : ℝ) ≤ (YM.Lattice.separation (x i) (x j) : ℝ) := by
      exact_mod_cast hh
    have hcast : ((q b).natAbs : ℝ) = |(q b : ℝ)| := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
    rw [hdiff,abs_mul,abs_of_pos ha,← hcast]
    exact mul_le_mul_of_nonneg_left hhR ha.le
  have H := (hspread z hz i j hij).trans
    (Finset.sum_le_sum (fun b _ => hc b))
  change δ ≤ C.S.a N * (YM.Lattice.separation (x i) (x j) : ℝ)
  have H' : 4*δ ≤ (4:ℝ) *
      (C.S.a N * (YM.Lattice.separation (x i) (x j) : ℝ)) := by
    simpa [Axis,nsmul_eq_mul] using H
  linarith

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.nativePatternMoment_uniform_of_fixedBounds
#print axioms YangMills.WilsonNativeLocalization.nativeWeighted_placedMarks
#print axioms YangMills.WilsonNativeLocalization.quartet_sum_expand
#print axioms YangMills.WilsonNativeLocalization.quartetWeight_mass
#print axioms YangMills.WilsonNativeLocalization.quartet_product_eq
#print axioms YangMills.WilsonNativeLocalization.fourthObservable_eq_weightedPlacedProducts
#print axioms YangMills.WilsonNativeLocalization.fourthMoment_eq_patternProducts
#print axioms YangMills.WilsonNativeLocalization.fourthMoment_uniform_of_weightedPlacedMarks
#print axioms YangMills.WilsonNativeLocalization.publicTest_uniformSpread
#print axioms YangMills.WilsonNativeLocalization.nativeSmearWeight_spaceout_largeVolume
