import WilsonContinuumPositiveSmear

/-!
# Stage 9AC — Centered native two-mark readouts

Verified Stage 9AB baseline f57dd1aa42a6154237ffae252cb457c438938194
(794 standard-only axiom reports).

The actual reflected-pair observable has two nonconstant marks in
the four-segment canonical cut. After integration, translate the
entire pair by the endpoint of its reflected block. Native translation
invariance cancels that endpoint exactly. The resulting readout is
the original Wilson finiteMoment of reflected labels at reflected
sites, and ordinary labels at sites translated by the gap n+1.

Apply this to the SAME common samples of Stage 9AB, with their three
fourth-moment bounds. All three two-mark readouts now have a formula
in terms of the chosen native smeared polynomial and their actual
elapsed lattice gaps. The continuum limits and the passage to a
dense OS domain remain to be established. The weak-coupling seed
is still unproved.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization

open MeasureTheory Filter Set
open scoped BigOperators Classical ComplexConjugate Topology

variable {g : GaugeGroup}

/-- The starts of the actual two marked pieces of the canonical cut. -/
theorem reflectedPairCut_markStarts {l : ℕ+} (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides l) k → ℂ)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) = ((cubeSides l) timeAxis).val) :
    let e := wilsonReflectedPairCut k a n F hL
    e.index ⟨0,0⟩ = (0 : ZMod l.val) ∧
    e.index ⟨2,0⟩ = (((k+1)+(n+1) : ℕ) : ZMod l.val) := by
  dsimp only
  letI : NeZero l.val := ⟨Nat.ne_of_gt l.pos⟩
  let lengths : Fin 4 → ℕ := fun i => (wilsonReflectedPairBlocks k a n F i).1
  let e : TransferCyclicCut (TransferTimeIndex (cubeSides l)) lengths :=
    wilsonReflectedPairCut k a n F hL
  let start (i : Fin 4) : ZMod l.val := e.index ⟨i,0⟩
  change start 0 = 0 ∧ start 2 = (((k+1)+(n+1) : ℕ) : ZMod l.val)
  have hz : start 0 = 0 := by
    change (wilsonReflectedPairCut k a n F hL).index ⟨0,0⟩ = (0 : ZMod l.val)
    unfold wilsonReflectedPairCut
    change transferCutTimeEquiv lengths l.val ((wilsonReflectedPairBlocks_length k a n F).trans hL)
      ⟨0,0⟩ = _
    rw [transferCutTimeEquiv_apply] <;> simp
  have hstep (i : Fin 4) :
      start (i+1) = start i + ((lengths i+1 : ℕ) : ZMod l.val) := by
    have ht : (fun j : Fin (lengths i+1) => e.index ⟨i,j⟩) =
        linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩) :=
      funext (successiveTimes_linear (l := l) (lengths i) _ (e.internal i))
    change e.index ⟨i+1,0⟩ = start i + ((lengths i+1 : ℕ) : ZMod l.val)
    rw [e.boundary, show e.index ⟨i,Fin.last (lengths i)⟩ =
      linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩) (Fin.last (lengths i)) from
      congrFun ht _]
    change start i + (lengths i : ZMod l.val) + 1 =
      start i + ((lengths i+1 : ℕ) : ZMod l.val)
    simp only [Nat.cast_add,Nat.cast_one] <;> ring
  have h01 : start 1 = start 0 + ((k+1 : ℕ) : ZMod l.val) := hstep 0
  have h12 : start 2 = start 1 + ((n+1 : ℕ) : ZMod l.val) := hstep 1
  exact ⟨hz,by simp only [h12,h01,hz,zero_add,← Nat.cast_add]⟩

/-- The exact observable, with both unmarked gaps integrated as mark 1. -/
theorem reflectedPairObservable_eq_placedReads {l : ℕ+} (k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides l) k → ℂ)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) = ((cubeSides l) timeAxis).val)
    (P R : ZMod l.val → Configuration g l → ℂ)
    (hP : ∀ b W,
      F (nativeBlockData (s := cubeSides l) (linearBlockTimes (l := l) k b)
        (linearBlockEnd (l := l) k b) W) = P b W)
    (hR : ∀ b W,
      wilsonReflectedBlockMark k F
        (nativeBlockData (s := cubeSides l) (linearBlockTimes (l := l) k b)
          (linearBlockEnd (l := l) k b) W) = R b W)
    (W : Configuration g l) :
    wilsonReflectedPairObservable k a n F hL W =
      R 0 W * P (((k+1)+(n+1) : ℕ) : ZMod l.val) W := by
  let L : Fin 4 → ℕ := fun i => (wilsonReflectedPairBlocks k a n F i).1
  let e := wilsonReflectedPairCut k a n F hL
  let A (i : Fin 4) : ℂ :=
    (wilsonReflectedPairBlocks k a n F i).2
      (transferPeriodicBlockData L e.index
        (transferSpatialLayers (s := cubeSides l) W,
          transferTemporalLayers (s := cubeSides l) W) i)
  let B : Fin 4 → ℂ := ![R (e.index ⟨0,0⟩) W,1,P (e.index ⟨2,0⟩) W,1]
  have hAB : ∀ i, A i = B i := by
    intro i
    dsimp only [A]
    rw [fourCutData_linear L e]
    fin_cases i
    · exact hR _ _
    · rfl
    · exact hP _ _
    · rfl
  change (∏ i, A i) = _
  rw [show A = B from funext hAB]
  obtain ⟨hz,hs⟩ := reflectedPairCut_markStarts k a n F hL
  change e.index ⟨0,0⟩ = (0 : ZMod l.val) at hz
  change e.index ⟨2,0⟩ = (((k+1)+(n+1) : ℕ) : ZMod l.val) at hs
  simp [B,Fin.prod_univ_succ,hz,hs]

/-- Concatenated native labels, including exact native reflection of
the first word. Both words may have different arities. -/
def centeredPairLabels (C : YM.Family g.core) {ι : Type} (r : ι → ℕ)
    (v : ∀ i, Fin (r i) → C.book.Token) (q : ι × ι) :
    Fin (r q.1+r q.2) → C.book.Token :=
  Fin.addCases (fun j => C.book.reflectedToken YM.timeAxis (v q.1 j)) (v q.2)

/-- Positions about time-zero reflection, with the ordinary word
shifted by the full intervening gap (in lattice units). -/
def centeredPairSites {l : ℕ+} {ι : Type} (r : ι → ℕ)
    (x : ∀ i, Fin (r i) → YM.Lattice.Site l) (s : ℕ) (q : ι × ι) :
    Fin (r q.1+r q.2) → YM.Lattice.Site l :=
  Fin.addCases (fun j => YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
    (0 : YM.Lattice.Site l) (x q.1 j))
    (ordinaryPlacedSites (s : ZMod l.val) (x q.2))

/-- Reintroducing the reflected block endpoint translates every site
by the same vector. This is a torus identity, including at wraparound. -/
theorem centeredPairSites_translate {l : ℕ+} {ι : Type} (r : ι → ℕ)
    (x : ∀ i, Fin (r i) → YM.Lattice.Site l) (k s : ℕ) (q : ι × ι) :
    (fun j => @HAdd.hAdd (YM.Lattice.Site l) (YM.Lattice.Site l)
      (YM.Lattice.Site l) inferInstance (centeredPairSites r x s q j)
      (transferJoinSite (s := cubeSides l) ((k+1 : ℕ) : ZMod l.val) 0)) =
    Fin.addCases (reflectedPlacedSites k 0 (x q.1))
      (ordinaryPlacedSites (((k+1)+s : ℕ) : ZMod l.val) (x q.2)) := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [centeredPairSites,reflectedPlacedSites,linearBlockEnd,YM.Lattice.affine]
  · intro i
    have hjoin := join_timeTranslate (l := l) (s : ZMod l.val)
      ((k+1 : ℕ) : ZMod l.val) (0 : TransferSpatialSite (cubeSides l))
    have hcoord : (s : ZMod l.val) + ((k+1 : ℕ) : ZMod l.val) =
        (((k+1)+s : ℕ) : ZMod l.val) := by
      simp only [Nat.cast_add, Nat.cast_one]
      ac_rfl
    rw [hcoord] at hjoin
    simp [centeredPairSites,ordinaryPlacedSites,add_assoc] <;>
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hjoin

/-- Exact complex two-mark polynomial expectation in the original
native Wilson finite-moment interface. It has no block-width parameter. -/
def nativeCenteredPairMoment (C : YM.Family g.core) (N p s : ℕ)
    (ι : Type) [Fintype ι] (r : ι → ℕ)
    (v : ∀ i, Fin (r i) → C.book.Token)
    (a : ι → ℂ) (x : ∀ i, Fin (r i) → YM.Lattice.Site (C.side N p)) : ℂ :=
  ∑ q : ι × ι, (conj (a q.1)*a q.2) *
    (wilsonFamily C).finiteMoment N p (centeredPairLabels C r v q)
      (centeredPairSites r x s q)

private theorem pairProduct_addCases {a b : ℕ} {X Y : Type*}
    (f : X → Y → ℂ) (u₁ : Fin a → X) (u₂ : Fin b → X)
    (w₁ : Fin a → Y) (w₂ : Fin b → Y) :
    (∏ i : Fin (a+b), f (Fin.addCases u₁ u₂ i) (Fin.addCases w₁ w₂ i)) =
      (∏ i, f (u₁ i) (w₁ i)) * (∏ i, f (u₂ i) (w₂ i)) := by
  rw [Fin.prod_univ_add] <;> simp

/-- The public real trace readout equals the real part of the centered
native correlation polynomial. The proof uses the actual integral and
Family.anchored, not an identification of finite and infinite volume. -/
theorem reflectedPairReal_eq_nativeCenteredMoment
    (C : YM.Family g.core) (hMade : C.Makes) (N p k a n : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
    (hL : (k+1)+(n+1)+(k+1)+(a+1) = ((cubeSides (C.side N p)) timeAxis).val)
    (ι : Type) [Fintype ι] (r : ι → ℕ)
    (v : ∀ i, Fin (r i) → C.book.Token)
    (w : ι → ℂ) (x : ∀ i, Fin (r i) → YM.Lattice.Site (C.side N p))
    (hReady : ∀ i j, C.ref (v i j).1 ≤ N)
    (hP : ∀ b W,
      F (nativeBlockData (s := cubeSides (C.side N p))
        (linearBlockTimes (l := C.side N p) k b)
        (linearBlockEnd (l := C.side N p) k b) W) =
      ∑ i, w i * ∏ j, C.seen (N := N) (p := p) (v i j) (ordinaryPlacedSites b (x i) j) W)
    (hR : ∀ b W,
      wilsonReflectedBlockMark k F
        (nativeBlockData (s := cubeSides (C.side N p))
          (linearBlockTimes (l := C.side N p) k b)
          (linearBlockEnd (l := C.side N p) k b) W) =
      ∑ i, conj (w i) * ∏ j, C.seen (N := N) (p := p)
        (C.book.reflectedToken YM.timeAxis (v i j)) (reflectedPlacedSites k b (x i) j) W) :
    wilsonPublicReflectedPairReal (wilsonFamily C) N p k a n F hL =
      (nativeCenteredPairMoment C N p (n+1) ι r v w x).re := by
  let s : ℕ := n+1
  let L := C.side N p
  let V (q : ι × ι) := centeredPairLabels C r v q
  let X (q : ι × ι) : Fin (r q.1+r q.2) → YM.Lattice.Site L :=
    Fin.addCases (reflectedPlacedSites k (0 : ZMod L.val) (x q.1))
      (ordinaryPlacedSites (((k+1)+s : ℕ) : ZMod L.val) (x q.2))
  let μ := wilsonLaw g L (C.beta N p) g.core.probHaar
  let G (q : ι × ι) (W : Configuration g L) :=
    ∏ j, C.seen (N := N) (p := p) (V q j) (X q j) W
  have hread (W : Configuration g L) :
      wilsonReflectedPairObservable k a n F hL W =
        ∑ q : ι × ι, (conj (w q.1)*w q.2) * G q W := by
    let P (b : ZMod L.val) (U : Configuration g L) :=
      ∑ i, w i * ∏ j, C.seen (N := N) (p := p) (v i j) (ordinaryPlacedSites b (x i) j) U
    let R (b : ZMod L.val) (U : Configuration g L) :=
      ∑ i, conj (w i) * ∏ j, C.seen (N := N) (p := p)
        (C.book.reflectedToken YM.timeAxis (v i j)) (reflectedPlacedSites k b (x i) j) U
    rw [reflectedPairObservable_eq_placedReads k a n F hL P R hP hR W]
    dsimp only [P,R]
    have hexpand (A B : ι → ℂ) :
        (∑ i, A i)*(∑ i, B i) = ∑ q : ι × ι, A q.1 * B q.2 := by
      simp only [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hexpand]
    apply Finset.sum_congr rfl
    intro q _
    dsimp only [G,V,X,centeredPairLabels]
    rw [pairProduct_addCases (fun (z : C.book.Token) (y : YM.Lattice.Site L) =>
      C.seen (N := N) (p := p) z y W)]
    ring
  have hi (q : ι × ι) : Integrable (G q) μ := by
    dsimp only [μ]
    rw [law_eq]
    exact C.integrableR (V q) (X q)
  have hcent (q : ι × ι) :
      (wilsonFamily C).finiteMoment N p (V q) (X q) =
        (wilsonFamily C).finiteMoment N p (V q) (centeredPairSites r x s q) := by
    have hV : C.sufficient N (V q) := by
      intro j
      refine Fin.addCases ?_ ?_ j
      · intro i
        simpa [V,centeredPairLabels,YM.Register.reflectedToken] using hReady q.1 i
      · intro i
        simpa [V,centeredPairLabels] using hReady q.2 i
    have ht := C.anchored hMade (V q) hV
      (transferJoinSite (s := cubeSides L) ((k+1 : ℕ) : ZMod L.val) 0)
      (centeredPairSites r x s q)
    rw [centeredPairSites_translate r x k s q] at ht
    simpa only [moment_eq,X] using ht
  change (∫ W, wilsonReflectedPairObservable k a n F hL W ∂μ).re =
    (∑ q : ι × ι, (conj (w q.1)*w q.2) *
      (wilsonFamily C).finiteMoment N p (V q) (centeredPairSites r x s q)).re
  apply congrArg Complex.re
  calc
    (∫ W, wilsonReflectedPairObservable k a n F hL W ∂μ) =
        ∫ W, ∑ q : ι × ι, (conj (w q.1)*w q.2) * G q W ∂μ :=
      integral_congr_ae (Eventually.of_forall hread)
    _ = ∑ q : ι × ι, (conj (w q.1)*w q.2) * (∫ W, G q W ∂μ) := by
      rw [integral_finsetSum Finset.univ (fun q _ => (hi q).const_mul _)]
      simp only [integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      exact congrArg (fun z : ℂ => (conj (w q.1)*w q.2)*z) (hcent q)

/-- All three readouts of the one actual sample, with the common
polynomial and precisely the three lattice gap lengths. -/
theorem anchoredSample_eq_nativeCenteredMoments
    (C : YM.Family g.core) (hMade : C.Makes) (N p : ℕ)
    (S : WilsonPublicAnchoredSample (wilsonFamily C) N p)
    (ι : Type) [Fintype ι] (r : ι → ℕ) (v : ∀ i, Fin (r i) → C.book.Token)
    (w : ι → ℂ) (x : ∀ i, Fin (r i) → YM.Lattice.Site (C.side N p))
    (hReady : ∀ i j, C.ref (v i j).1 ≤ N)
    (hP : ∀ b W,
      S.F (nativeBlockData (s := cubeSides (C.side N p))
        (linearBlockTimes (l := C.side N p) S.k b)
        (linearBlockEnd (l := C.side N p) S.k b) W) =
      ∑ i, w i * ∏ j, C.seen (N := N) (p := p) (v i j) (ordinaryPlacedSites b (x i) j) W)
    (hR : ∀ b W,
      wilsonReflectedBlockMark S.k S.F
        (nativeBlockData (s := cubeSides (C.side N p))
          (linearBlockTimes (l := C.side N p) S.k b)
          (linearBlockEnd (l := C.side N p) S.k b) W) =
      ∑ i, conj (w i) * ∏ j, C.seen (N := N) (p := p)
        (C.book.reflectedToken YM.timeAxis (v i j)) (reflectedPlacedSites S.k b (x i) j) W) :
    S.E0 = (nativeCenteredPairMoment C N p (S.n0+1) ι r v w x).re ∧
    S.E1 = (nativeCenteredPairMoment C N p (S.n0+S.n+1) ι r v w x).re ∧
    S.E2 = (nativeCenteredPairMoment C N p (S.n0+S.n+S.extra+1) ι r v w x).re := by
  exact ⟨reflectedPairReal_eq_nativeCenteredMoment C hMade N p S.k S.a0 S.n0 S.F S.hL0
      ι r v w x hReady hP hR,
    reflectedPairReal_eq_nativeCenteredMoment C hMade N p S.k S.a1 (S.n0+S.n) S.F S.hL1
      ι r v w x hReady hP hR,
    reflectedPairReal_eq_nativeCenteredMoment C hMade N p S.k S.a2 (S.n0+S.n+S.extra) S.F S.hL2
      ι r v w x hReady hP hR⟩

/-- Specialize the centered readout to the original public quadrature. -/
def nativePositiveSmearPair (C : YM.Family g.core) (N p s : ℕ)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ) : ℂ :=
  nativeCenteredPairMoment C N p s (PositiveSmearIndex C N p r)
    (fun i => r i.1) (fun i => v i.1) (positiveSmearCoeff C N p r test c) (fun i => i.2)

/-- The actual positive-time smeared sample has both the uniform
fourth-moment estimates and the exact, centered two-mark readouts.
All reference levels in the fixed palette fit eventually. -/
theorem nativePositiveSmear_centeredSamples (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
    (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
      ∀ i : Fin (r j), 0 < z i YM.timeAxis)
    (t u : ℝ) (T U : ℕ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htT : t ≤ (T:ℝ)) (huU : u ≤ (U:ℝ)) :
    ∃ K P : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, P ≤ (C.S.period p).val →
        ∃ S : WilsonPublicAnchoredSample (wilsonFamily C) N p,
          S.k+1 ≤ K*((wilsonFamily C).denominator N).val ∧
          ((S.n0+1 : ℕ):ℝ)*(wilsonFamily C).mesh N = 1 ∧
          dist ((S.n:ℝ)*(wilsonFamily C).mesh N) t ≤ (wilsonFamily C).mesh N ∧
          dist ((S.extra:ℝ)*(wilsonFamily C).mesh N) u ≤ (wilsonFamily C).mesh N ∧
          S.Q0 ≤ B ∧ S.Q1 ≤ B ∧ S.Q2 ≤ B ∧
          S.E0 = (nativePositiveSmearPair C N p (S.n0+1) r v test c).re ∧
          S.E1 = (nativePositiveSmearPair C N p (S.n0+S.n+1) r v test c).re ∧
          S.E2 = (nativePositiveSmearPair C N p (S.n0+S.n+S.extra+1) r v test c).re := by
  obtain ⟨K,P,B,hB,hS⟩ := nativePositiveSmear_commonSamples C hMade hReg hBounds r v test c
    hpos t u T U ht hu htT huU
  let R : ℕ := ∑ j : Fin m, ∑ i : Fin (r j), C.ref (v j i).1
  refine ⟨K,P,B,hB,?_⟩
  filter_upwards [hS,eventually_ge_atTop R] with N hN hR
  intro p hp
  obtain ⟨S,hk,ha,hn,he,hq0,hq1,hq2,hread⟩ := hN p hp
  let I := PositiveSmearIndex C N p r
  have hReady (i : I) (j : Fin (r i.1)) : C.ref (v i.1 j).1 ≤ N := by
    have h₁ : C.ref (v i.1 j).1 ≤ ∑ b : Fin (r i.1), C.ref (v i.1 b).1 :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (C.ref (v i.1 b).1)) (Finset.mem_univ j)
    have h₂ : (∑ b : Fin (r i.1), C.ref (v i.1 b).1) ≤ R :=
      Finset.single_le_sum (fun a _ => Nat.zero_le (∑ b : Fin (r a), C.ref (v a b).1))
        (Finset.mem_univ i.1)
    exact h₁.trans (h₂.trans hR)
  obtain ⟨h0,h1,h2⟩ := anchoredSample_eq_nativeCenteredMoments C hMade N p S I
    (fun i => r i.1) (fun i => v i.1) (positiveSmearCoeff C N p r test c) (fun i => i.2)
    hReady (fun b W => (hread b W).1) (fun b W => (hread b W).2)
  exact ⟨S,hk,ha,hn,he,hq0,hq1,hq2,h0,h1,h2⟩

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.reflectedPairCut_markStarts
#print axioms YangMills.WilsonNativeLocalization.reflectedPairObservable_eq_placedReads
#print axioms YangMills.WilsonNativeLocalization.centeredPairLabels
#print axioms YangMills.WilsonNativeLocalization.centeredPairSites
#print axioms YangMills.WilsonNativeLocalization.centeredPairSites_translate
#print axioms YangMills.WilsonNativeLocalization.nativeCenteredPairMoment
#print axioms YangMills.WilsonNativeLocalization.reflectedPairReal_eq_nativeCenteredMoment
#print axioms YangMills.WilsonNativeLocalization.anchoredSample_eq_nativeCenteredMoments
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmearPair
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmear_centeredSamples
