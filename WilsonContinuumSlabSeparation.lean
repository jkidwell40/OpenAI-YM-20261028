import WilsonContinuumWeightedPlacement

/-!
# Stage 9Z — Native circular separation of the actual four-mark slabs

Baseline e4dc201dfc1ce2df6d70f3c0910453fcc9392a01 (773 audit reports).

The existing native torus metric is invariant under both placement maps.
For distinct slabs, the time coordinate alone gives a lower bound when
both circular arcs between the insertions have at least m lattice units.
The four actual canonical cut starts are computed from the verified
eight-segment cut. No bound on the full spatial separation of mixed
quartets is postulated: within-word spacing plus physical gap margins
imply it, including across the final periodic cut.

The dense smeared-field approximation, physical slab and gap choices
along the actual dyadic family, mixed heat-pairing limits, and uniform
weak-coupling seed still require proof.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter MeasureTheory Function Set
open scoped BigOperators Topology Classical ComplexConjugate

variable {g : GaugeGroup}

/-- Literal time coordinates of the placed sites. -/
theorem ordinaryPlacedSites_time {l : ℕ+} {r : ℕ} (b : ZMod l.val)
    (x : Fin r → YM.Lattice.Site l) (j : Fin r) :
    ordinaryPlacedSites b x j YM.timeAxis = x j YM.timeAxis + b := by
  change @HAdd.hAdd (ZMod l.val) (ZMod l.val) (ZMod l.val) inferInstance
    (x j YM.timeAxis) ((transferJoinSite (s := cubeSides l) b 0) YM.timeAxis) = _
  have hjoin : ((transferJoinSite (s := cubeSides l) b 0) YM.timeAxis : ZMod l.val) = b :=
    transferJoinSite_time (s := cubeSides l) b 0
  exact congrArg (fun z : ZMod l.val => (x j YM.timeAxis : ZMod l.val) + z) hjoin

theorem reflectedPlacedSites_time {l : ℕ+} {r : ℕ} (k : ℕ) (b : ZMod l.val)
    (x : Fin r → YM.Lattice.Site l) (j : Fin r) :
    reflectedPlacedSites k b x j YM.timeAxis =
      b + ((k+1 : ℕ) : ZMod l.val) - x j YM.timeAxis := by
  change @HAdd.hAdd (ZMod l.val) (ZMod l.val) (ZMod l.val) inferInstance
    (-(x j YM.timeAxis : ZMod l.val))
    ((transferJoinSite (s := cubeSides l) (linearBlockEnd (l := l) k b) 0) YM.timeAxis) = _
  have hjoin : ((transferJoinSite (s := cubeSides l) (linearBlockEnd (l := l) k b) 0)
      YM.timeAxis : ZMod l.val) = linearBlockEnd (l := l) k b :=
    transferJoinSite_time (s := cubeSides l) (linearBlockEnd (l := l) k b) 0
  let t : ZMod l.val := x j YM.timeAxis
  have hcoord := congrArg (fun z : ZMod l.val => -t + z) hjoin
  refine hcoord.trans ?_
  change -t + (b + ((k+1 : ℕ) : ZMod l.val)) =
    b + ((k+1 : ℕ) : ZMod l.val) - t
  ring

-- Use unexpanded homogeneous Nat casts so that rewriting cannot
-- accidentally split a numeral-valued canonical start instead of the
-- covering-time expression on the right of the desired identity.
private theorem ordinaryPlacedSites_natTime {l : ℕ+} {r : ℕ}
    (s t : ℕ) (x : Fin r → YM.Lattice.Site l) (j : Fin r)
    (ht : x j YM.timeAxis = (t : ZMod l.val)) :
    ordinaryPlacedSites (s : ZMod l.val) x j YM.timeAxis =
      ((s+t : ℕ) : ZMod l.val) := by
  have hcoord : ordinaryPlacedSites (s : ZMod l.val) x j YM.timeAxis =
      (t : ZMod l.val) + (s : ZMod l.val) :=
    (ordinaryPlacedSites_time (s : ZMod l.val) x j).trans
      (congrArg (fun z : ZMod l.val => z + (s : ZMod l.val)) ht)
  exact hcoord.trans ((add_comm (t : ZMod l.val) (s : ZMod l.val)).trans
    (Nat.cast_add s t).symm)

private theorem reflectedPlacedSites_natTime {l : ℕ+} {r : ℕ}
    (k s t : ℕ) (x : Fin r → YM.Lattice.Site l) (j : Fin r)
    (ht : x j YM.timeAxis = (t : ZMod l.val)) (hle : t ≤ k+1) :
    reflectedPlacedSites k (s : ZMod l.val) x j YM.timeAxis =
      ((s+(k+1-t) : ℕ) : ZMod l.val) := by
  have hcoord : reflectedPlacedSites k (s : ZMod l.val) x j YM.timeAxis =
      (s : ZMod l.val) + ((k+1 : ℕ) : ZMod l.val) - (t : ZMod l.val) :=
    (reflectedPlacedSites_time k (s : ZMod l.val) x j).trans
      (congrArg (fun z : ZMod l.val => (s : ZMod l.val) +
        ((k+1 : ℕ) : ZMod l.val) - z) ht)
  have hcast : (((k+1-t : ℕ)) : ZMod l.val) =
      ((k+1 : ℕ) : ZMod l.val) - (t : ZMod l.val) :=
    Nat.cast_sub hle
  refine hcoord.trans ?_
  calc
    _ = (s : ZMod l.val) + (((k+1-t : ℕ)) : ZMod l.val) := by
      rw [hcast] <;> exact add_sub_assoc _ _ _
    _ = _ := (Nat.cast_add s (k+1-t)).symm

/-- Both placement maps preserve the actual native periodic metric.
This includes pairs at or across the centered-coordinate boundary. -/
theorem ordinaryPlacedSites_spaceout (C : YM.Family g.core) (N p : ℕ)
    {r : ℕ} (δ : ℝ) (b : ZMod (C.side N p).val)
    (x : Fin r → YM.Lattice.Site (C.side N p))
    (hx : YM.FullVolume.spaceout C δ (N,p) x) :
    YM.FullVolume.spaceout C δ (N,p) (ordinaryPlacedSites b x) := by
  intro i j hij
  change δ ≤ C.S.a N * (YM.Lattice.separation
    (ordinaryPlacedSites b x i) (ordinaryPlacedSites b x j) : ℝ)
  simpa only [ordinaryPlacedSites, YM.Lattice.separation_translate] using hx i j hij

theorem reflectedPlacedSites_spaceout (C : YM.Family g.core) (N p k : ℕ)
    {r : ℕ} (δ : ℝ) (b : ZMod (C.side N p).val)
    (x : Fin r → YM.Lattice.Site (C.side N p))
    (hx : YM.FullVolume.spaceout C δ (N,p) x) :
    YM.FullVolume.spaceout C δ (N,p) (reflectedPlacedSites k b x) := by
  intro i j hij
  change δ ≤ C.S.a N * (YM.Lattice.separation
    (reflectedPlacedSites k b x i) (reflectedPlacedSites k b x j) : ℝ)
  simpa only [reflectedPlacedSites, YM.Lattice.affine,
    YM.Lattice.separation_translate, YM.Lattice.separation_signed] using hx i j hij

/-- If the two directed arcs of the time circle have at least m lattice
units, the actual max-distance on the torus is at least m. The times
u and v are covering coordinates: neither needs to be centered. -/
theorem nativeSeparation_of_circularTimeMargin (C : YM.Family g.core)
    (N p m u v : ℕ) (δ : ℝ) (x y : YM.Lattice.Site (C.side N p))
    (hm : 0 < m) (hforward : u+m ≤ v)
    (hbackward : v+m ≤ u+(C.side N p).val)
    (hx : x YM.timeAxis = (u : ZMod (C.side N p).val))
    (hy : y YM.timeAxis = (v : ZMod (C.side N p).val))
    (hδ : δ ≤ C.S.a N * (m : ℝ)) :
    δ ≤ C.S.a N * (YM.Lattice.separation x y : ℝ) := by
  letI : NeZero (C.side N p).val := ⟨(C.side N p).pos.ne'⟩
  have huv : u ≤ v := by omega
  have hlt : v-u < (C.side N p).val := by omega
  have hdiff : (y-x) YM.timeAxis = ((v-u : ℕ) : ZMod (C.side N p).val) := by
    change y YM.timeAxis - x YM.timeAxis = _
    rw [hx,hy,Nat.cast_sub huv]
  have hc := YM.Lattice.component_le (y-x) YM.timeAxis
  change ((y-x) YM.timeAxis).valMinAbs.natAbs ≤ YM.Lattice.separation y x at hc
  rw [hdiff, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt hlt] at hc
  have hmin : m ≤ min (v-u) ((C.side N p).val-(v-u)) :=
    le_min (by omega) (by omega)
  have hdist : m ≤ YM.Lattice.separation y x := hmin.trans hc
  rw [YM.Lattice.separation_comm y x] at hdist
  have hdR : (m : ℝ) ≤ (YM.Lattice.separation x y : ℝ) := by exact_mod_cast hdist
  exact hδ.trans (mul_le_mul_of_nonneg_left hdR (C.S.a_pos N).le)

/-- Fin.addCases is the actual concatenation used by quartetSites:
within-piece and cross-piece separation imply separation of the union. -/
theorem addCases_spaceout (C : YM.Family g.core) (N p : ℕ) (δ : ℝ)
    {r s : ℕ} (x : Fin r → YM.Lattice.Site (C.side N p))
    (y : Fin s → YM.Lattice.Site (C.side N p))
    (hx : YM.FullVolume.spaceout C δ (N,p) x)
    (hy : YM.FullVolume.spaceout C δ (N,p) y)
    (hxy : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (x i) (y j) : ℝ)) :
    YM.FullVolume.spaceout C δ (N,p) (Fin.addCases x y) := by
  change ∀ i j : Fin (r+s), i ≠ j → δ ≤ C.S.a N *
    (YM.Lattice.separation (Fin.addCases x y i) (Fin.addCases x y j) : ℝ)
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b hab
      have hn : a ≠ b := fun he => hab (congrArg (Fin.castAdd s) he)
      simpa using hx a b hn
    · intro b _
      simpa using hxy a b
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b _
      have h := hxy b a
      rw [YM.Lattice.separation_comm (x b) (y a)] at h
      simpa using h
    · intro b hab
      have hn : a ≠ b := fun he => hab (congrArg (Fin.natAdd r) he)
      simpa using hy a b hn

/-- The four marked-block starts in the actual canonical eight-cut,
rather than four independently chosen placement coordinates. -/
theorem fourthCut_markStarts {l : ℕ+} (k n c d : ℕ)
    (F : WilsonOpenBlockData g (cubeSides l) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides l) timeAxis).val) :
    let e := wilsonFourthMomentCut k n c d F hL
    e.index ⟨0,0⟩ = (0 : ZMod l.val) ∧
    e.index ⟨2,0⟩ = (((k+1)+(n+1) : ℕ) : ZMod l.val) ∧
    e.index ⟨4,0⟩ = (((k+1)+(n+1)+(k+1)+(c+1) : ℕ) : ZMod l.val) ∧
    e.index ⟨6,0⟩ =
      (((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1) : ℕ) : ZMod l.val) := by
  dsimp only
  letI : NeZero l.val := ⟨Nat.ne_of_gt l.pos⟩
  have hoff (i : Fin 8) :
      (wilsonFourthMomentCut k n c d F hL).index ⟨i,0⟩ =
        ((∑ j : Fin i.val, ((wilsonFourthMomentBlocks k n c d F
          (Fin.castLE i.isLt.le j)).1+1) : ℕ) : ZMod l.val) := by
    unfold wilsonFourthMomentCut
    change transferEightCutTimeEquiv (fun j => (wilsonFourthMomentBlocks k n c d F j).1)
      l.val ((wilsonFourthMomentBlocks_length k n c d F).trans hL) ⟨i,0⟩ = _
    rw [transferEightCutTimeEquiv_apply] <;> simp
  -- Anchor at zero using the canonical cut. Compute every subsequent
  -- start from the already audited successor and boundary identities.
  let lengths : Fin 8 → ℕ := fun i => (wilsonFourthMomentBlocks k n c d F i).1
  let e : TransferEightCyclicCut (TransferTimeIndex (cubeSides l)) lengths :=
    wilsonFourthMomentCut k n c d F hL
  let start (i : Fin 8) : ZMod l.val := e.index ⟨i,0⟩
  change start 0 = 0 ∧
    start 2 = (((k+1)+(n+1) : ℕ) : ZMod l.val) ∧
    start 4 = (((k+1)+(n+1)+(k+1)+(c+1) : ℕ) : ZMod l.val) ∧
    start 6 = (((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1) : ℕ) : ZMod l.val)
  have hz : start 0 = 0 := by
    change (wilsonFourthMomentCut k n c d F hL).index ⟨0,0⟩ = (0 : ZMod l.val)
    rw [hoff 0] <;> simp
  have hstep (i : Fin 8) :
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
    simp only [Nat.cast_add, Nat.cast_one] <;> ring
  have h01 : start 1 = start 0 + ((k+1 : ℕ) : ZMod l.val) := hstep 0
  have h12 : start 2 = start 1 + ((n+1 : ℕ) : ZMod l.val) := hstep 1
  have h23 : start 3 = start 2 + ((k+1 : ℕ) : ZMod l.val) := hstep 2
  have h34 : start 4 = start 3 + ((c+1 : ℕ) : ZMod l.val) := hstep 3
  have h45 : start 5 = start 4 + ((k+1 : ℕ) : ZMod l.val) := hstep 4
  have h56 : start 6 = start 5 + ((n+1 : ℕ) : ZMod l.val) := hstep 5
  have h2 : start 2 = (((k+1)+(n+1) : ℕ) : ZMod l.val) := by
    simp only [h12,h01,hz,zero_add,← Nat.cast_add]
  have h4 : start 4 = (((k+1)+(n+1)+(k+1)+(c+1) : ℕ) : ZMod l.val) := by
    simp only [h34,h23,h2,← Nat.cast_add]
  have h6 : start 6 = (((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1) : ℕ) : ZMod l.val) := by
    simp only [h56,h45,h4,← Nat.cast_add]
  exact ⟨hz,h2,h4,h6⟩

-- This arithmetic lemma is deliberately independent of the field family.
-- It ensures the six arc-margin proofs do not inspect the large gauge context.
private theorem slabPairTimeMargins (L K m A B u v : ℕ)
    (hu0 : A ≤ u) (hu1 : u ≤ A+K) (hv0 : B ≤ v) (hv1 : v ≤ B+K)
    (hsep : A+K+m ≤ B) (hwrap : B+K+m ≤ A+L) :
    u+m ≤ v ∧ v+m ≤ u+L := by
  exact ⟨by omega, by omega⟩

private theorem fourthSlabStartMargins (k n c d m L : ℕ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = L)
    (hn : m ≤ n+1) (hc : m ≤ c+1) (hd : m ≤ d+1) :
    let K := k+1
    let S1 := (k+1)+(n+1)
    let S2 := (k+1)+(n+1)+(k+1)+(c+1)
    let S3 := (k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1)
    ((0+K+m ≤ S1) ∧ (S1+K+m ≤ 0+L)) ∧
    ((0+K+m ≤ S2) ∧ (S2+K+m ≤ 0+L)) ∧
    ((0+K+m ≤ S3) ∧ (S3+K+m ≤ 0+L)) ∧
    ((S1+K+m ≤ S2) ∧ (S2+K+m ≤ S1+L)) ∧
    ((S1+K+m ≤ S3) ∧ (S3+K+m ≤ S1+L)) ∧
    ((S2+K+m ≤ S3) ∧ (S3+K+m ≤ S2+L)) := by
  dsimp only
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩,
    ⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

-- Finite-index bookkeeping is proved for an arbitrary relation. No
-- gauge-group, lattice, metric, or dependent Wilson cut is in this context.
private theorem related_addCases {A : Type*} (R : A → A → Prop)
    (symm : ∀ a b, R a b → R b a) {r s : ℕ}
    (X : Fin r → A) (Y : Fin s → A)
    (hx : ∀ i j, i ≠ j → R (X i) (X j))
    (hy : ∀ i j, i ≠ j → R (Y i) (Y j))
    (hxy : ∀ i j, R (X i) (Y j)) :
    ∀ i j, i ≠ j → R (Fin.addCases X Y i) (Fin.addCases X Y j) := by
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b hab
      have hn : a ≠ b := fun e => hab (congrArg (Fin.castAdd s) e)
      simpa using hx a b hn
    · intro b _
      simpa using hxy a b
  · intro a j
    refine Fin.addCases ?_ ?_ j
    · intro b _
      simpa using symm (X b) (Y a) (hxy b a)
    · intro b hab
      have hn : a ≠ b := fun e => hab (congrArg (Fin.natAdd r) e)
      simpa using hy a b hn

private theorem related_crossAdd {A : Type*} (R : A → A → Prop)
    {r s t : ℕ} (X : Fin r → A) (Y : Fin s → A) (Z : Fin t → A)
    (hxy : ∀ i j, R (X i) (Y j)) (hxz : ∀ i j, R (X i) (Z j)) :
    ∀ i j, R (X i) (Fin.addCases Y Z j) := by
  intro i j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simpa using hxy i j
  · intro j
    simpa using hxz i j

private theorem related_fourCases {A : Type*} (R : A → A → Prop)
    (symm : ∀ a b, R a b → R b a) {r0 r1 r2 r3 : ℕ}
    (Y0 : Fin r0 → A) (Y1 : Fin r1 → A)
    (Y2 : Fin r2 → A) (Y3 : Fin r3 → A)
    (h0 : ∀ i j, i ≠ j → R (Y0 i) (Y0 j))
    (h1 : ∀ i j, i ≠ j → R (Y1 i) (Y1 j))
    (h2 : ∀ i j, i ≠ j → R (Y2 i) (Y2 j))
    (h3 : ∀ i j, i ≠ j → R (Y3 i) (Y3 j))
    (p01 : ∀ i j, R (Y0 i) (Y1 j))
    (p02 : ∀ i j, R (Y0 i) (Y2 j))
    (p03 : ∀ i j, R (Y0 i) (Y3 j))
    (p12 : ∀ i j, R (Y1 i) (Y2 j))
    (p13 : ∀ i j, R (Y1 i) (Y3 j))
    (p23 : ∀ i j, R (Y2 i) (Y3 j)) :
    ∀ i j, i ≠ j →
      R (Fin.addCases Y0 (Fin.addCases Y1 (Fin.addCases Y2 Y3)) i)
        (Fin.addCases Y0 (Fin.addCases Y1 (Fin.addCases Y2 Y3)) j) := by
  let Z23 : Fin (r2+r3) → A := Fin.addCases Y2 Y3
  let Z123 : Fin (r1+(r2+r3)) → A := Fin.addCases Y1 Z23
  have h23 : ∀ i j, i ≠ j → R (Z23 i) (Z23 j) :=
    related_addCases R symm Y2 Y3 h2 h3 p23
  have p1Z : ∀ i j, R (Y1 i) (Z23 j) :=
    related_crossAdd R Y1 Y2 Y3 p12 p13
  have h123 : ∀ i j, i ≠ j → R (Z123 i) (Z123 j) :=
    related_addCases R symm Y1 Z23 h1 h23 p1Z
  have p0Z : ∀ i j, R (Y0 i) (Z23 j) :=
    related_crossAdd R Y0 Y2 Y3 p02 p03
  have p0ZZ : ∀ i j, R (Y0 i) (Z123 j) :=
    related_crossAdd R Y0 Y1 Z23 p01 p0Z
  exact related_addCases R symm Y0 Z123 h0 h123 p0ZZ

-- Package the two actual geometric facts for a single placed word.
-- This is a proved helper, not an extra hypothesis on the Wilson family.
private structure NativeSlab (C : YM.Family g.core) (N p : ℕ) (δ : ℝ)
    (K s : ℕ) {r : ℕ} (Y : Fin r → YM.Lattice.Site (C.side N p)) : Prop where
  separate : YM.FullVolume.spaceout C δ (N,p) Y
  times : ∃ T : Fin r → ℕ,
    (∀ j, Y j YM.timeAxis = (T j : ZMod (C.side N p).val)) ∧
    (∀ j, s ≤ T j ∧ T j ≤ s+K)

private theorem ordinary_nativeSlab (C : YM.Family g.core) (N p k s : ℕ)
    (δ : ℝ) {r : ℕ} (b : ZMod (C.side N p).val)
    (X : Fin r → YM.Lattice.Site (C.side N p)) (t : Fin r → ℕ)
    (hb : b = (s : ZMod (C.side N p).val))
    (ht : ∀ j, X j YM.timeAxis = (t j : ZMod (C.side N p).val))
    (hk : ∀ j, t j ≤ k)
    (hs : YM.FullVolume.spaceout C δ (N,p) X) :
    NativeSlab C N p δ (k+1) s (ordinaryPlacedSites b X) := by
  subst b
  refine ⟨ordinaryPlacedSites_spaceout C N p δ _ X hs, ?_⟩
  refine ⟨fun j => s+t j, ?_, ?_⟩
  · intro j
    exact ordinaryPlacedSites_natTime s (t j) X j (ht j)
  · intro j
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left ((hk j).trans (Nat.le_succ k)) s⟩

private theorem reflected_nativeSlab (C : YM.Family g.core) (N p k s : ℕ)
    (δ : ℝ) {r : ℕ} (b : ZMod (C.side N p).val)
    (X : Fin r → YM.Lattice.Site (C.side N p)) (t : Fin r → ℕ)
    (hb : b = (s : ZMod (C.side N p).val))
    (ht : ∀ j, X j YM.timeAxis = (t j : ZMod (C.side N p).val))
    (hk : ∀ j, t j ≤ k)
    (hs : YM.FullVolume.spaceout C δ (N,p) X) :
    NativeSlab C N p δ (k+1) s (reflectedPlacedSites k b X) := by
  subst b
  refine ⟨reflectedPlacedSites_spaceout C N p k δ _ X hs, ?_⟩
  refine ⟨fun j => s+(k+1-t j), ?_, ?_⟩
  · intro j
    exact reflectedPlacedSites_natTime k s (t j) X j (ht j) ((hk j).trans (Nat.le_succ k))
  · intro j
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.sub_le _ _) s⟩

-- Cross-piece geometry uses two abstract site maps and covering times,
-- not a quartet index, block mark, or eight-cut proof.
private theorem nativeSlab_cross (C : YM.Family g.core) (N p K m s t : ℕ)
    (δ : ℝ) {r u : ℕ}
    (X : Fin r → YM.Lattice.Site (C.side N p))
    (Y : Fin u → YM.Lattice.Site (C.side N p))
    (hx : NativeSlab C N p δ K s X) (hy : NativeSlab C N p δ K t Y)
    (hm : 0 < m) (hδ : δ ≤ C.S.a N * (m : ℝ))
    (hforward : s+K+m ≤ t) (hbackward : t+K+m ≤ s+(C.side N p).val) :
    ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (X i) (Y j) : ℝ) := by
  obtain ⟨U,hU,hUb⟩ := hx.times
  obtain ⟨V,hV,hVb⟩ := hy.times
  intro i j
  obtain ⟨hf,hb⟩ := slabPairTimeMargins (C.side N p).val K m s t (U i) (V j)
    (hUb i).1 (hUb i).2 (hVb j).1 (hVb j).2 hforward hbackward
  exact nativeSeparation_of_circularTimeMargin C N p m (U i) (V j) δ (X i) (Y j)
    hm hf hb (hU i) (hV j) hδ

private theorem nativeRelation_symmetric (C : YM.Family g.core) (N p : ℕ)
    (δ : ℝ) (x y : YM.Lattice.Site (C.side N p))
    (h : δ ≤ C.S.a N * (YM.Lattice.separation x y : ℝ)) :
    δ ≤ C.S.a N * (YM.Lattice.separation y x : ℝ) := by
  rw [YM.Lattice.separation_comm y x]
  exact h

-- This theorem is abstract in the four site maps and their arities.
private theorem nativeSlabs_spaceout (C : YM.Family g.core) (N p k n c d m : ℕ)
    (δ : ℝ) {r0 r1 r2 r3 : ℕ}
    (Y0 : Fin r0 → YM.Lattice.Site (C.side N p))
    (Y1 : Fin r1 → YM.Lattice.Site (C.side N p))
    (Y2 : Fin r2 → YM.Lattice.Site (C.side N p))
    (Y3 : Fin r3 → YM.Lattice.Site (C.side N p))
    (h0 : NativeSlab C N p δ (k+1) 0 Y0)
    (h1 : NativeSlab C N p δ (k+1) ((k+1)+(n+1)) Y1)
    (h2 : NativeSlab C N p δ (k+1) ((k+1)+(n+1)+(k+1)+(c+1)) Y2)
    (h3 : NativeSlab C N p δ (k+1) ((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1)) Y3)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = (C.side N p).val)
    (hm : 0 < m) (hn : m ≤ n+1) (hc : m ≤ c+1) (hd : m ≤ d+1)
    (hδ : δ ≤ C.S.a N * (m : ℝ)) :
    YM.FullVolume.spaceout C δ (N,p)
      (Fin.addCases Y0 (Fin.addCases Y1 (Fin.addCases Y2 Y3))) := by
  let R : YM.Lattice.Site (C.side N p) → YM.Lattice.Site (C.side N p) → Prop :=
    fun x y => δ ≤ C.S.a N * (YM.Lattice.separation x y : ℝ)
  let K := k+1
  let S1 := (k+1)+(n+1)
  let S2 := (k+1)+(n+1)+(k+1)+(c+1)
  let S3 := (k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1)
  obtain ⟨g01,g02,g03,g12,g13,g23⟩ :=
    fourthSlabStartMargins k n c d m (C.side N p).val hL hn hc hd
  have p01 : ∀ i j, R (Y0 i) (Y1 j) :=
    nativeSlab_cross C N p K m 0 S1 δ Y0 Y1 h0 h1 hm hδ g01.1 g01.2
  have p02 : ∀ i j, R (Y0 i) (Y2 j) :=
    nativeSlab_cross C N p K m 0 S2 δ Y0 Y2 h0 h2 hm hδ g02.1 g02.2
  have p03 : ∀ i j, R (Y0 i) (Y3 j) :=
    nativeSlab_cross C N p K m 0 S3 δ Y0 Y3 h0 h3 hm hδ g03.1 g03.2
  have p12 : ∀ i j, R (Y1 i) (Y2 j) :=
    nativeSlab_cross C N p K m S1 S2 δ Y1 Y2 h1 h2 hm hδ g12.1 g12.2
  have p13 : ∀ i j, R (Y1 i) (Y3 j) :=
    nativeSlab_cross C N p K m S1 S3 δ Y1 Y3 h1 h3 hm hδ g13.1 g13.2
  have p23 : ∀ i j, R (Y2 i) (Y3 j) :=
    nativeSlab_cross C N p K m S2 S3 δ Y2 Y3 h2 h3 hm hδ g23.1 g23.2
  have hY0 : ∀ i j, i ≠ j → R (Y0 i) (Y0 j) := h0.separate
  have hY1 : ∀ i j, i ≠ j → R (Y1 i) (Y1 j) := h1.separate
  have hY2 : ∀ i j, i ≠ j → R (Y2 i) (Y2 j) := h2.separate
  have hY3 : ∀ i j, i ≠ j → R (Y3 i) (Y3 j) := h3.separate
  exact related_fourCases R (nativeRelation_symmetric C N p δ)
    Y0 Y1 Y2 Y3 hY0 hY1 hY2 hY3 p01 p02 p03 p12 p13 p23

-- Isolate the complex-coefficient implication from the gauge context:
-- every nonzero quartet coefficient has four nonzero factors.
private theorem quartetWeight_nonzero_factors {ι : Type} (a : ι → ℂ)
    (q : ι × ι × ι × ι) (hq : quartetWeight a q ≠ 0) :
    a q.1 ≠ 0 ∧ a q.2.1 ≠ 0 ∧ a q.2.2.1 ≠ 0 ∧ a q.2.2.2 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp [quartetWeight,h] at hq
  · intro h
    simp [quartetWeight,h] at hq
  · intro h
    simp [quartetWeight,h] at hq
  · intro h
    simp [quartetWeight,h] at hq

-- Independently of the eight-cut, four actual placed words with these
-- start coordinates and geometric margins have a separated union.
-- Keep the coordinates as variables throughout the elaboration.
set_option diagnostics true in
private theorem fourPlacedWords_spaceout (C : YM.Family g.core)
    (N p k n c d m : ℕ) (δ : ℝ) {r0 r1 r2 r3 : ℕ}
    (b0 b1 b2 b3 : ZMod (C.side N p).val)
    (X0 : Fin r0 → YM.Lattice.Site (C.side N p))
    (X1 : Fin r1 → YM.Lattice.Site (C.side N p))
    (X2 : Fin r2 → YM.Lattice.Site (C.side N p))
    (X3 : Fin r3 → YM.Lattice.Site (C.side N p))
    (T0 : Fin r0 → ℕ) (T1 : Fin r1 → ℕ)
    (T2 : Fin r2 → ℕ) (T3 : Fin r3 → ℕ)
    (hb0 : b0 = (0 : ZMod (C.side N p).val))
    (hb1 : b1 = (((k+1)+(n+1) : ℕ) : ZMod (C.side N p).val))
    (hb2 : b2 = (((k+1)+(n+1)+(k+1)+(c+1) : ℕ) : ZMod (C.side N p).val))
    (hb3 : b3 = (((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1) : ℕ) :
      ZMod (C.side N p).val))
    (ht0 : ∀ j, X0 j YM.timeAxis = (T0 j : ZMod (C.side N p).val))
    (ht1 : ∀ j, X1 j YM.timeAxis = (T1 j : ZMod (C.side N p).val))
    (ht2 : ∀ j, X2 j YM.timeAxis = (T2 j : ZMod (C.side N p).val))
    (ht3 : ∀ j, X3 j YM.timeAxis = (T3 j : ZMod (C.side N p).val))
    (hk0 : ∀ j, T0 j ≤ k) (hk1 : ∀ j, T1 j ≤ k)
    (hk2 : ∀ j, T2 j ≤ k) (hk3 : ∀ j, T3 j ≤ k)
    (hs0 : YM.FullVolume.spaceout C δ (N,p) X0)
    (hs1 : YM.FullVolume.spaceout C δ (N,p) X1)
    (hs2 : YM.FullVolume.spaceout C δ (N,p) X2)
    (hs3 : YM.FullVolume.spaceout C δ (N,p) X3)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = (C.side N p).val)
    (hm : 0 < m) (hn : m ≤ n+1) (hc : m ≤ c+1) (hd : m ≤ d+1)
    (hδ : δ ≤ C.S.a N * (m : ℝ)) :
    YM.FullVolume.spaceout C δ (N,p)
      (Fin.addCases (reflectedPlacedSites k b0 X0)
        (Fin.addCases (ordinaryPlacedSites b1 X1)
          (Fin.addCases (reflectedPlacedSites k b2 X2)
            (ordinaryPlacedSites b3 X3)))) := by
  let L := (C.side N p).val
  let S1 := (k+1)+(n+1)
  let S2 := (k+1)+(n+1)+(k+1)+(c+1)
  let S3 := (k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1)
  let Y0 : Fin r0 → YM.Lattice.Site (C.side N p) := reflectedPlacedSites k b0 X0
  let Y1 : Fin r1 → YM.Lattice.Site (C.side N p) := ordinaryPlacedSites b1 X1
  let Y2 : Fin r2 → YM.Lattice.Site (C.side N p) := reflectedPlacedSites k b2 X2
  let Y3 : Fin r3 → YM.Lattice.Site (C.side N p) := ordinaryPlacedSites b3 X3
  have hzero : ((0 : ℕ) : ZMod L) = 0 := Nat.cast_zero
  have h0 : NativeSlab C N p δ (k+1) 0 Y0 :=
    reflected_nativeSlab (g := g) C N p k 0 δ b0 X0 T0
      (hb0.trans hzero.symm) ht0 hk0 hs0
  have h1 : NativeSlab C N p δ (k+1) S1 Y1 :=
    ordinary_nativeSlab (g := g) C N p k S1 δ b1 X1 T1 hb1 ht1 hk1 hs1
  have h2 : NativeSlab C N p δ (k+1) S2 Y2 :=
    reflected_nativeSlab (g := g) C N p k S2 δ b2 X2 T2 hb2 ht2 hk2 hs2
  have h3 : NativeSlab C N p δ (k+1) S3 Y3 :=
    ordinary_nativeSlab (g := g) C N p k S3 δ b3 X3 T3 hb3 ht3 hk3 hs3
  exact nativeSlabs_spaceout (g := g) C N p k n c d m δ
    (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    Y0 Y1 Y2 Y3 h0 h1 h2 h3 hL hm hn hc hd hδ

-- The quartet index is introduced separately, still with abstract
-- ZMod starts. No dependent cut expression is unfolded in this lemma.
set_option diagnostics true in
private theorem quartetSites_spaceout_atStarts (C : YM.Family g.core)
    (N p k n c d m : ℕ) (δ : ℝ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = (C.side N p).val)
    (b0 b1 b2 b3 : ZMod (C.side N p).val)
    (hstarts : b0 = (0 : ZMod (C.side N p).val) ∧
      b1 = (((k+1)+(n+1) : ℕ) : ZMod (C.side N p).val) ∧
      b2 = (((k+1)+(n+1)+(k+1)+(c+1) : ℕ) : ZMod (C.side N p).val) ∧
      b3 = (((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1) : ℕ) :
        ZMod (C.side N p).val))
    {ι : Type} (r : ι → ℕ) (a : ι → ℂ)
    (x : ∀ i : ι, Fin (r i) → YM.Lattice.Site (C.side N p))
    (τ : ∀ i : ι, Fin (r i) → ℕ)
    (ht : ∀ i, a i ≠ 0 → ∀ j, x i j YM.timeAxis =
      (τ i j : ZMod (C.side N p).val))
    (hk : ∀ i, a i ≠ 0 → ∀ j, τ i j ≤ k)
    (hs : ∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i))
    (hm : 0 < m) (hn : m ≤ n+1) (hc : m ≤ c+1) (hd : m ≤ d+1)
    (hδ : δ ≤ C.S.a N * (m : ℝ)) :
    ∀ q : ι × ι × ι × ι, quartetWeight a q ≠ 0 →
      YM.FullVolume.spaceout C δ (N,p) (quartetSites r x k b0 b1 b2 b3 q) := by
  intro q hq
  obtain ⟨ha0,ha1,ha2,ha3⟩ := quartetWeight_nonzero_factors a q hq
  obtain ⟨hb0,hb1,hb2,hb3⟩ := hstarts
  unfold quartetSites
  exact fourPlacedWords_spaceout (g := g) C N p k n c d m δ
    (r0 := r q.1) (r1 := r q.2.1) (r2 := r q.2.2.1) (r3 := r q.2.2.2)
    b0 b1 b2 b3 (x q.1) (x q.2.1) (x q.2.2.1) (x q.2.2.2)
    (τ q.1) (τ q.2.1) (τ q.2.2.1) (τ q.2.2.2)
    hb0 hb1 hb2 hb3
    (ht q.1 ha0) (ht q.2.1 ha1) (ht q.2.2.1 ha2) (ht q.2.2.2 ha3)
    (hk q.1 ha0) (hk q.2.1 ha1) (hk q.2.2.1 ha2) (hk q.2.2.2 ha3)
    (hs q.1 ha0) (hs q.2.1 ha1) (hs q.2.2.1 ha2) (hs q.2.2.2 ha3)
    hL hm hn hc hd hδ

-- The remaining specialization uses the verified canonical starts, not
-- a re-elaboration of the individual slab constructions.
set_option diagnostics true in
set_option maxHeartbeats 6000000 in
/-- All nonzero quartet terms in the actual layout satisfy spaceout
if their individual words do, their reference sites fit into the
time slab [0,k], and all three distinct gap lengths have a positive
common physical lower bound. The wraparound gap d is essential. -/
theorem quartetSites_spaceout_of_timeGaps (C : YM.Family g.core)
    (N p k n c d m : ℕ) (δ : ℝ)
    (F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ)
    (hL : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) =
      ((cubeSides (C.side N p)) timeAxis).val)
    {ι : Type} (r : ι → ℕ) (a : ι → ℂ)
    (x : ∀ i : ι, Fin (r i) → YM.Lattice.Site (C.side N p))
    (τ : ∀ i : ι, Fin (r i) → ℕ)
    (ht : ∀ i, a i ≠ 0 → ∀ j, x i j YM.timeAxis =
      (τ i j : ZMod (C.side N p).val))
    (hk : ∀ i, a i ≠ 0 → ∀ j, τ i j ≤ k)
    (hs : ∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i))
    (hm : 0 < m) (hn : m ≤ n+1) (hc : m ≤ c+1) (hd : m ≤ d+1)
    (hδ : δ ≤ C.S.a N * (m : ℝ)) :
    let e := wilsonFourthMomentCut k n c d F hL
    ∀ q : ι × ι × ι × ι, quartetWeight a q ≠ 0 →
      YM.FullVolume.spaceout C δ (N,p)
        (quartetSites r x k (e.index ⟨0,0⟩) (e.index ⟨2,0⟩)
          (e.index ⟨4,0⟩) (e.index ⟨6,0⟩) q) := by
  let e := wilsonFourthMomentCut k n c d F hL
  let L := (C.side N p).val
  let b0 : ZMod L := e.index ⟨0,0⟩
  let b1 : ZMod L := e.index ⟨2,0⟩
  let b2 : ZMod L := e.index ⟨4,0⟩
  let b3 : ZMod L := e.index ⟨6,0⟩
  have hLnat : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = L := hL
  have hstarts : b0 = (0 : ZMod L) ∧
      b1 = (((k+1)+(n+1) : ℕ) : ZMod L) ∧
      b2 = (((k+1)+(n+1)+(k+1)+(c+1) : ℕ) : ZMod L) ∧
      b3 = (((k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1) : ℕ) : ZMod L) :=
    fourthCut_markStarts (g := g) (l := C.side N p) k n c d F hL
  exact quartetSites_spaceout_atStarts (g := g) C N p k n c d m δ
    hLnat b0 b1 b2 b3 hstarts (ι := ι) r a x τ ht hk hs hm hn hc hd hδ

/-- Actual uniform fourth-moment estimate with the cross-quartet
separation obligation discharged by within-word separation and
circular slab margins. The constant is chosen before cutoff, volume,
cut lengths and all weighted sums. -/
theorem fourthMoment_uniform_of_separatedSlabs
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
        ∀ (τ : ∀ i : ι, Fin (r (pat i)) → ℕ) (m : ℕ),
        (∀ i, a i ≠ 0 → ∀ j, x i j YM.timeAxis =
          (τ i j : ZMod (C.side N p).val)) →
        (∀ i, a i ≠ 0 → ∀ j, τ i j ≤ k) →
        (∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i)) →
        0 < m → m ≤ n+1 → m ≤ c+1 → m ≤ d+1 →
        δ ≤ C.S.a N * (m : ℝ) →
        wilsonPublicFourthMomentReal (wilsonFamily C) N p k n c d F hL ≤
          B * (∑ i, ‖a i‖)^4 := by
  obtain ⟨B,hB,hbound⟩ := fourthMoment_uniform_of_weightedPlacedMarks C h J r v δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with N hN
  intro p k n c d F hL ι _ pat a x hP hR τ m ht hk hs hm hn hc hd hδm
  exact hN p k n c d F hL ι pat a x hP hR
    (quartetSites_spaceout_of_timeGaps C N p k n c d m δ F hL
      (r ∘ pat) a x τ ht hk hs hm hn hc hd hδm)

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.ordinaryPlacedSites_time
#print axioms YangMills.WilsonNativeLocalization.reflectedPlacedSites_time
#print axioms YangMills.WilsonNativeLocalization.ordinaryPlacedSites_spaceout
#print axioms YangMills.WilsonNativeLocalization.reflectedPlacedSites_spaceout
#print axioms YangMills.WilsonNativeLocalization.nativeSeparation_of_circularTimeMargin
#print axioms YangMills.WilsonNativeLocalization.addCases_spaceout
#print axioms YangMills.WilsonNativeLocalization.fourthCut_markStarts
#print axioms YangMills.WilsonNativeLocalization.quartetSites_spaceout_of_timeGaps
#print axioms YangMills.WilsonNativeLocalization.fourthMoment_uniform_of_separatedSlabs
