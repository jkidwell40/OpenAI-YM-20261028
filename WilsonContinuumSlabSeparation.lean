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

-- Assemble the four separated pieces with abstract arities and site maps.
-- This avoids dependent elaboration of the actual eight-block cut while
-- applying the Fin.addCases elimination rules.
private theorem fourPieces_spaceout (C : YM.Family g.core) (N p : ℕ) (δ : ℝ)
    {r0 r1 r2 r3 : ℕ}
    (Y0 : Fin r0 → YM.Lattice.Site (C.side N p))
    (Y1 : Fin r1 → YM.Lattice.Site (C.side N p))
    (Y2 : Fin r2 → YM.Lattice.Site (C.side N p))
    (Y3 : Fin r3 → YM.Lattice.Site (C.side N p))
    (h0 : YM.FullVolume.spaceout C δ (N,p) Y0)
    (h1 : YM.FullVolume.spaceout C δ (N,p) Y1)
    (h2 : YM.FullVolume.spaceout C δ (N,p) Y2)
    (h3 : YM.FullVolume.spaceout C δ (N,p) Y3)
    (pair01 : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (Y0 i) (Y1 j) : ℝ))
    (pair02 : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (Y0 i) (Y2 j) : ℝ))
    (pair03 : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (Y0 i) (Y3 j) : ℝ))
    (pair12 : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (Y1 i) (Y2 j) : ℝ))
    (pair13 : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (Y1 i) (Y3 j) : ℝ))
    (pair23 : ∀ i j, δ ≤ C.S.a N * (YM.Lattice.separation (Y2 i) (Y3 j) : ℝ)) :
    YM.FullVolume.spaceout C δ (N,p)
      (Fin.addCases Y0 (Fin.addCases Y1 (Fin.addCases Y2 Y3))) := by
  have h23 := addCases_spaceout C N p δ Y2 Y3 h2 h3 pair23
  have h123 := addCases_spaceout C N p δ Y1 (Fin.addCases Y2 Y3) h1 h23 (by
    intro i j
    refine Fin.addCases ?_ ?_ j
    · intro j; simpa using pair12 i j
    · intro j; simpa using pair13 i j)
  exact addCases_spaceout C N p δ Y0 (Fin.addCases Y1 (Fin.addCases Y2 Y3))
    h0 h123 (by
      intro i j
      refine Fin.addCases ?_ ?_ j
      · intro j; simpa using pair01 i j
      · intro j
        refine Fin.addCases ?_ ?_ j
        · intro j; simpa using pair02 i j
        · intro j; simpa using pair03 i j)

set_option maxHeartbeats 12000000 in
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
  dsimp only
  intro q hq
  have ha0 : a q.1 ≠ 0 := by intro h; simp [quartetWeight,h] at hq
  have ha1 : a q.2.1 ≠ 0 := by intro h; simp [quartetWeight,h] at hq
  have ha2 : a q.2.2.1 ≠ 0 := by intro h; simp [quartetWeight,h] at hq
  have ha3 : a q.2.2.2 ≠ 0 := by intro h; simp [quartetWeight,h] at hq
  obtain ⟨hb0,hb1,hb2,hb3⟩ := fourthCut_markStarts k n c d F hL
  rw [hb0,hb1,hb2,hb3]
  clear hb0 hb1 hb2 hb3
  let L := (C.side N p).val
  let K := k+1
  let S1 := (k+1)+(n+1)
  let S2 := (k+1)+(n+1)+(k+1)+(c+1)
  let S3 := (k+1)+(n+1)+(k+1)+(c+1)+(k+1)+(n+1)
  have hLnat : 2*((k+1)+(n+1)+(k+1))+(c+1)+(d+1) = L := hL
  let Y0 := reflectedPlacedSites k (0 : ZMod L) (x q.1)
  let Y1 := ordinaryPlacedSites (S1 : ZMod L) (x q.2.1)
  let Y2 := reflectedPlacedSites k (S2 : ZMod L) (x q.2.2.1)
  let Y3 := ordinaryPlacedSites (S3 : ZMod L) (x q.2.2.2)
  have h0 := reflectedPlacedSites_spaceout C N p k δ (0 : ZMod L) _ (hs _ ha0)
  have h1 := ordinaryPlacedSites_spaceout C N p δ (S1 : ZMod L) _ (hs _ ha1)
  have h2 := reflectedPlacedSites_spaceout C N p k δ (S2 : ZMod L) _ (hs _ ha2)
  have h3 := ordinaryPlacedSites_spaceout C N p δ (S3 : ZMod L) _ (hs _ ha3)
  let T0 (j : Fin (r q.1)) := K-τ q.1 j
  let T1 (j : Fin (r q.2.1)) := S1+τ q.2.1 j
  let T2 (j : Fin (r q.2.2.1)) := S2+(K-τ q.2.2.1 j)
  let T3 (j : Fin (r q.2.2.2)) := S3+τ q.2.2.2 j
  have ht0 (j : Fin (r q.1)) : Y0 j YM.timeAxis = (T0 j : ZMod L) := by
    have hle : τ q.1 j ≤ k+1 := (hk _ ha0 j).trans (Nat.le_succ k)
    have htime := reflectedPlacedSites_natTime k 0 (τ q.1 j) (x q.1) j (ht _ ha0 j) hle
    simpa only [Nat.zero_add, Nat.cast_zero] using htime
  have ht1 (j : Fin (r q.2.1)) : Y1 j YM.timeAxis = (T1 j : ZMod L) :=
    ordinaryPlacedSites_natTime S1 (τ q.2.1 j) (x q.2.1) j (ht _ ha1 j)
  have ht2 (j : Fin (r q.2.2.1)) : Y2 j YM.timeAxis = (T2 j : ZMod L) :=
    reflectedPlacedSites_natTime k S2 (τ q.2.2.1 j) (x q.2.2.1) j
      (ht _ ha2 j) ((hk _ ha2 j).trans (Nat.le_succ k))
  have ht3 (j : Fin (r q.2.2.2)) : Y3 j YM.timeAxis = (T3 j : ZMod L) :=
    ordinaryPlacedSites_natTime S3 (τ q.2.2.2 j) (x q.2.2.2) j (ht _ ha3 j)
  have b0 (j : Fin (r q.1)) : T0 j ≤ 0+K := by
    rw [Nat.zero_add]
    exact Nat.sub_le _ _
  have b1 (j : Fin (r q.2.1)) : S1 ≤ T1 j ∧ T1 j ≤ S1+K :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left ((hk _ ha1 j).trans (Nat.le_succ k)) S1⟩
  have b2 (j : Fin (r q.2.2.1)) : S2 ≤ T2 j ∧ T2 j ≤ S2+K :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.sub_le _ _) S2⟩
  have b3 (j : Fin (r q.2.2.2)) : S3 ≤ T3 j ∧ T3 j ≤ S3+K :=
    ⟨Nat.le_add_right _ _, Nat.add_le_add_left ((hk _ ha3 j).trans (Nat.le_succ k)) S3⟩
  obtain ⟨g01,g02,g03,g12,g13,g23⟩ :=
    fourthSlabStartMargins k n c d m L hLnat hn hc hd
  have pair01 (i j) : δ ≤ C.S.a N * (YM.Lattice.separation (Y0 i) (Y1 j) : ℝ) := by
    have hgap := slabPairTimeMargins L K m 0 S1 (T0 i) (T1 j)
      (Nat.zero_le _) (b0 i) (b1 j).1 (b1 j).2 g01.1 g01.2
    exact nativeSeparation_of_circularTimeMargin C N p m (T0 i) (T1 j) δ _ _ hm
      hgap.1 hgap.2 (ht0 i) (ht1 j) hδ
  have pair02 (i j) : δ ≤ C.S.a N * (YM.Lattice.separation (Y0 i) (Y2 j) : ℝ) := by
    have hgap := slabPairTimeMargins L K m 0 S2 (T0 i) (T2 j)
      (Nat.zero_le _) (b0 i) (b2 j).1 (b2 j).2 g02.1 g02.2
    exact nativeSeparation_of_circularTimeMargin C N p m (T0 i) (T2 j) δ _ _ hm
      hgap.1 hgap.2 (ht0 i) (ht2 j) hδ
  have pair03 (i j) : δ ≤ C.S.a N * (YM.Lattice.separation (Y0 i) (Y3 j) : ℝ) := by
    have hgap := slabPairTimeMargins L K m 0 S3 (T0 i) (T3 j)
      (Nat.zero_le _) (b0 i) (b3 j).1 (b3 j).2 g03.1 g03.2
    exact nativeSeparation_of_circularTimeMargin C N p m (T0 i) (T3 j) δ _ _ hm
      hgap.1 hgap.2 (ht0 i) (ht3 j) hδ
  have pair12 (i j) : δ ≤ C.S.a N * (YM.Lattice.separation (Y1 i) (Y2 j) : ℝ) := by
    have hgap := slabPairTimeMargins L K m S1 S2 (T1 i) (T2 j)
      (b1 i).1 (b1 i).2 (b2 j).1 (b2 j).2 g12.1 g12.2
    exact nativeSeparation_of_circularTimeMargin C N p m (T1 i) (T2 j) δ _ _ hm
      hgap.1 hgap.2 (ht1 i) (ht2 j) hδ
  have pair13 (i j) : δ ≤ C.S.a N * (YM.Lattice.separation (Y1 i) (Y3 j) : ℝ) := by
    have hgap := slabPairTimeMargins L K m S1 S3 (T1 i) (T3 j)
      (b1 i).1 (b1 i).2 (b3 j).1 (b3 j).2 g13.1 g13.2
    exact nativeSeparation_of_circularTimeMargin C N p m (T1 i) (T3 j) δ _ _ hm
      hgap.1 hgap.2 (ht1 i) (ht3 j) hδ
  have pair23 (i j) : δ ≤ C.S.a N * (YM.Lattice.separation (Y2 i) (Y3 j) : ℝ) := by
    have hgap := slabPairTimeMargins L K m S2 S3 (T2 i) (T3 j)
      (b2 i).1 (b2 i).2 (b3 j).1 (b3 j).2 g23.1 g23.2
    exact nativeSeparation_of_circularTimeMargin C N p m (T2 i) (T3 j) δ _ _ hm
      hgap.1 hgap.2 (ht2 i) (ht3 j) hδ
  change YM.FullVolume.spaceout C δ (N,p)
    (Fin.addCases Y0 (Fin.addCases Y1 (Fin.addCases Y2 Y3)))
  exact fourPieces_spaceout C N p δ Y0 Y1 Y2 Y3 h0 h1 h2 h3
    pair01 pair02 pair03 pair12 pair13 pair23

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
