import WilsonTopologicalSeedObstruction

/-!
# Stage 9AJ — Actual periodic cube components and Peierls cover

Compilation candidate after verified Stage 9AI (commit 6151c8d688d).
Use only the two cube orientations containing coordinates (0,3).
Their closure laws already suffice to transport the (0,3) plane flux
in both transverse directions. The resulting component adjacency is
therefore adequate for the obstruction, even though it omits other cubes.

The principal goal is the concrete cover required by binaryPartition_peierls:
a twisted curl contains a connected closed mask of area at least l².
No abstract cover hypothesis is retained. The finite neighbor bound is
also made explicit. Counting all connected sets by size, the twisted
trace identity, and product-group Haar/action factorization are separate
remaining tasks. This file does not assert a completed obstruction.
-/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace YangMills
namespace TopologicalSeed
open MeasureTheory Filter
open scoped BigOperators

/-- The two transverse axes, with values 1 and 2. -/
def binaryTransAxis (j : Fin 2) : Axis := j.succ.castSucc

def binarySideFace0 (j : Fin 2) : Directions :=
  ⟨(0,binaryTransAxis j), by fin_cases j <;> decide⟩

def binarySideFaceT (j : Fin 2) : Directions :=
  ⟨(binaryTransAxis j,timeAxis), by fin_cases j <;> decide⟩

/-- Six oriented plaquette slots of the (0,r,3) cube. The sum uses slots
rather than a set, so coincident faces on degenerate tori are counted
with their correct multiplicity. -/
def binaryCubeOffset {l : ℕ} (j : Fin 2) : Fin 6 → BinarySite l :=
  ![0,binaryStep (binaryTransAxis j),0,binaryStep timeAxis,0,binaryStep 0]

def binaryCubeDirection (j : Fin 2) : Fin 6 → Directions :=
  ![binaryTimeFace,binaryTimeFace,binarySideFace0 j,binarySideFace0 j,
    binarySideFaceT j,binarySideFaceT j]

def binaryCubeFace {l : ℕ} (x : BinarySite l) (j : Fin 2) (i : Fin 6) :
    BinaryFace l :=
  (x + binaryCubeOffset j i,binaryCubeDirection j i)

def binaryCubeSum {l : ℕ} (B : BinaryFace l → ZMod 2)
    (x : BinarySite l) (j : Fin 2) : ZMod 2 :=
  ∑ i : Fin 6, B (binaryCubeFace x j i)

theorem binaryCubeSum_expand {l : ℕ} (B : BinaryFace l → ZMod 2)
    (x : BinarySite l) (j : Fin 2) :
    binaryCubeSum B x j =
      B (x,binaryTimeFace) +
      B (x+binaryStep (binaryTransAxis j),binaryTimeFace) +
      B (x,binarySideFace0 j) +
      B (x+binaryStep timeAxis,binarySideFace0 j) +
      B (x,binarySideFaceT j) +
      B (x+binaryStep 0,binarySideFaceT j) := by
  simp [binaryCubeSum, binaryCubeFace, binaryCubeOffset,
    binaryCubeDirection, Fin.sum_univ_succ] <;> abel

def binaryCubeClosed {l : ℕ} (B : BinaryFace l → ZMod 2) : Prop :=
  ∀ x : BinarySite l, ∀ j : Fin 2, binaryCubeSum B x j = 0

theorem binaryCubeClosed_add {l : ℕ} {B C : BinaryFace l → ZMod 2}
    (hB : binaryCubeClosed B) (hC : binaryCubeClosed C) :
    binaryCubeClosed (B+C) := by
  intro x j
  change (∑ i : Fin 6, (B (binaryCubeFace x j i) +
    C (binaryCubeFace x j i))) = 0
  rw [Finset.sum_add_distrib]
  change binaryCubeSum B x j + binaryCubeSum C x j = 0
  rw [hB x j, hC x j, add_zero]

/-- The cube boundary of an exact plaquette curl vanishes: every one of
the twelve links occurs twice. -/
theorem binaryCurl_cubeClosed {l : ℕ} (U : BinaryLink l → ZMod 2) :
    binaryCubeClosed (binaryCurl l U) := by
  intro x j
  rw [binaryCubeSum_expand]
  let r : Axis := binaryTransAxis j
  let e (i : Axis) : BinarySite l := binaryStep i
  let t : Axis := timeAxis
  change
    (U (x,0) + U (x+e 0,t) + U (x+e t,0) + U (x,t)) +
    (U (x+e r,0) + U (x+e r+e 0,t) + U (x+e r+e t,0) + U (x+e r,t)) +
    (U (x,0) + U (x+e 0,r) + U (x+e r,0) + U (x,r)) +
    (U (x+e t,0) + U (x+e t+e 0,r) + U (x+e t+e r,0) + U (x+e t,r)) +
    (U (x,r) + U (x+e r,t) + U (x+e t,r) + U (x,t)) +
    (U (x+e 0,r) + U (x+e 0+e r,t) + U (x+e 0+e t,r) + U (x+e 0,t)) = 0
  have hs (i k : Axis) : x+e i+e k = x+e k+e i := by abel
  rw [hs r 0, hs t 0, hs t r]
  have htwo : ∀ z : ZMod 2, z+z=0 := by decide
  calc
    _ = (U (x,0)+U (x,0)) +
        (U (x+e 0,t)+U (x+e 0,t)) +
        (U (x+e t,0)+U (x+e t,0)) +
        (U (x,t)+U (x,t)) +
        (U (x+e r,0)+U (x+e r,0)) +
        (U (x+e 0+e r,t)+U (x+e 0+e r,t)) +
        (U (x+e r+e t,0)+U (x+e r+e t,0)) +
        (U (x+e r,t)+U (x+e r,t)) +
        (U (x+e 0,r)+U (x+e 0,r)) +
        (U (x,r)+U (x,r)) +
        (U (x+e 0+e t,r)+U (x+e 0+e t,r)) +
        (U (x+e t,r)+U (x+e t,r)) := by abel
    _ = 0 := by simp [htwo]

theorem binaryCentralSeam_cubeClosed (l : ℕ) :
    binaryCubeClosed (binaryCentralSeam l) := by
  intro x j
  rw [binaryCubeSum_expand]
  have h0 : binarySideFace0 j ≠ binaryTimeFace := by fin_cases j <;> decide
  have hT : binarySideFaceT j ≠ binaryTimeFace := by fin_cases j <;> decide
  have hz0 (y : BinarySite l) :
      binaryCentralSeam l (y,binarySideFace0 j) = 0 := by
    simp [binaryCentralSeam,h0]
  have hzT (y : BinarySite l) :
      binaryCentralSeam l (y,binarySideFaceT j) = 0 := by
    simp [binaryCentralSeam,hT]
  have hs0 : ((x + binaryStep (l := l) (binaryTransAxis j)) : BinarySite l) 0 = x 0 := by
    fin_cases j <;> simp [binaryStep,binaryTransAxis,Pi.add_apply,Pi.single_apply]
  have hsT : ((x + binaryStep (l := l) (binaryTransAxis j)) : BinarySite l) timeAxis = x timeAxis := by
    fin_cases j <;>
      simp [binaryStep,binaryTransAxis,timeAxis,Pi.add_apply,Pi.single_apply]
  have hsame :
      binaryCentralSeam l (x+binaryStep (binaryTransAxis j),binaryTimeFace) =
        binaryCentralSeam l (x,binaryTimeFace) := by
    simp only [binaryCentralSeam, hs0, hsT]
  have htwo : ∀ z : ZMod 2, z+z=0 := by decide
  simp only [hsame, hz0, hzT, add_zero, htwo]

theorem binaryTwistedCurl_cubeClosed {l : ℕ} (U : BinaryLink l → ZMod 2) :
    binaryCubeClosed (binaryCentralSeam l+binaryCurl l U) :=
  binaryCubeClosed_add (binaryCentralSeam_cubeClosed l) (binaryCurl_cubeClosed U)

/-! ## Apply the previously verified flux-transport identity to actual cubes. -/

theorem binaryPlaneSite_step_trans0 {l : ℕ} (u v a b : ZMod l) :
    binaryPlaneSite u v a b+binaryStep (binaryTransAxis 0) =
      binaryPlaneSite u v (a+1) b := by
  funext i
  fin_cases i <;>
    simp [binaryPlaneSite,binaryStep,binaryTransAxis,Pi.add_apply,Pi.single_apply]

theorem binaryPlaneSite_step_trans1 {l : ℕ} (u v a b : ZMod l) :
    binaryPlaneSite u v a b+binaryStep (binaryTransAxis 1) =
      binaryPlaneSite u v a (b+1) := by
  funext i
  fin_cases i <;>
    simp [binaryPlaneSite,binaryStep,binaryTransAxis,Pi.add_apply,Pi.single_apply]

theorem binaryCubeClosed_flux_trans0 {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (hB : binaryCubeClosed B) (a b : ZMod l) :
    binaryPlaneFlux B a b = binaryPlaneFlux B (a+1) b := by
  apply binaryPlaneFlux_transport B a b (a+1) b
    (fun u v => B (binaryPlaneSite u v a b,binarySideFace0 0))
    (fun u v => B (binaryPlaneSite u v a b,binarySideFaceT 0))
  intro u v
  have hc := hB (binaryPlaneSite u v a b) 0
  rw [binaryCubeSum_expand, binaryPlaneSite_step_trans0,
    binaryPlaneSite_step_time, binaryPlaneSite_step_zero] at hc
  exact hc

theorem binaryCubeClosed_flux_trans1 {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (hB : binaryCubeClosed B) (a b : ZMod l) :
    binaryPlaneFlux B a b = binaryPlaneFlux B a (b+1) := by
  apply binaryPlaneFlux_transport B a b a (b+1)
    (fun u v => B (binaryPlaneSite u v a b,binarySideFace0 1))
    (fun u v => B (binaryPlaneSite u v a b,binarySideFaceT 1))
  intro u v
  have hc := hB (binaryPlaneSite u v a b) 1
  rw [binaryCubeSum_expand, binaryPlaneSite_step_trans1,
    binaryPlaneSite_step_time, binaryPlaneSite_step_zero] at hc
  exact hc

theorem binaryCubeClosed_area_lower {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (hB : binaryCubeClosed B)
    (hf : binaryPlaneFlux B 0 0 ≠ 0) :
    l^2 ≤ (Finset.univ.filter fun p : BinaryFace l => B p ≠ 0).card :=
  binaryFlux_area_of_translates B (binaryCubeClosed_flux_trans0 B hB)
    (binaryCubeClosed_flux_trans1 B hB) hf

/-! ## Cubical adjacency and its finite degree bound. -/

def binaryCoCube {l : ℕ} (p q : BinaryFace l) : Prop :=
  ∃ (x : BinarySite l) (j : Fin 2) (i k : Fin 6),
    p = binaryCubeFace x j i ∧ q = binaryCubeFace x j k

theorem binaryCoCube_symm {l : ℕ} {p q : BinaryFace l}
    (h : binaryCoCube p q) : binaryCoCube q p := by
  obtain ⟨x,j,i,k,hp,hq⟩ := h
  exact ⟨x,j,k,i,hq,hp⟩

def binaryCoCubeNeighbors {l : ℕ} [NeZero l] (p : BinaryFace l) :
    Finset (BinaryFace l) := by
  classical
  exact Finset.univ.filter fun q => binaryCoCube p q

/-- A coarse but absolute degree bound. A witness cube is reconstructed
from p's site, its orientation and its slot. There are only 2*6*6
possible orientation/slot/other-slot triples. This upper bound counts
self-adjacency too and does not require distinct cube slots. -/
theorem binaryCoCube_card_le {l : ℕ} [NeZero l] (p : BinaryFace l) :
    (binaryCoCubeNeighbors p).card ≤ 72 := by
  classical
  let E : Fin 2 × Fin 6 × Fin 6 → BinaryFace l := fun z =>
    binaryCubeFace (p.1-binaryCubeOffset z.1 z.2.1) z.1 z.2.2
  have hsub : binaryCoCubeNeighbors p ⊆
      Finset.univ.image E := by
    intro q hq
    unfold binaryCoCubeNeighbors at hq
    have hadj := (Finset.mem_filter.mp hq).2
    obtain ⟨x,j,i,k,hp,hq'⟩ := hadj
    have hx : p.1 = x+binaryCubeOffset j i := congrArg Prod.fst hp
    have hsite : p.1-binaryCubeOffset j i = x := by rw [hx, add_sub_cancel_right]
    refine Finset.mem_image.mpr ⟨(j,i,k),Finset.mem_univ _,?_⟩
    change binaryCubeFace (p.1-binaryCubeOffset j i) j k = q
    rw [hsite]
    exact hq'.symm
  calc
    _ ≤ (Finset.univ.image E).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin 2 × Fin 6 × Fin 6)).card :=
      Finset.card_image_le
    _ = 72 := by simp

/-! ## Connected occupied components. -/

def binaryActiveAdjacent {l : ℕ} (B : BinaryFace l → ZMod 2)
    (p q : BinaryFace l) : Prop :=
  B p ≠ 0 ∧ B q ≠ 0 ∧ binaryCoCube p q

def binaryComponent {l : ℕ} [NeZero l] (B : BinaryFace l → ZMod 2)
    (p : BinaryFace l) : Finset (BinaryFace l) := by
  classical
  exact Finset.univ.filter fun q => B q ≠ 0 ∧
    Relation.EqvGen (binaryActiveAdjacent B) p q

theorem binaryComponent_mem {l : ℕ} [NeZero l] (B : BinaryFace l → ZMod 2)
    (p q : BinaryFace l) :
    q ∈ binaryComponent B p ↔ B q ≠ 0 ∧
      Relation.EqvGen (binaryActiveAdjacent B) p q := by
  classical
  simp [binaryComponent]

theorem binaryComponent_self {l : ℕ} [NeZero l] {B : BinaryFace l → ZMod 2}
    {p : BinaryFace l} (hp : B p ≠ 0) : p ∈ binaryComponent B p :=
  (binaryComponent_mem B p p).mpr ⟨hp,Relation.EqvGen.refl p⟩

theorem binaryComponent_eq {l : ℕ} [NeZero l] {B : BinaryFace l → ZMod 2}
    {p q : BinaryFace l} (h : q ∈ binaryComponent B p) :
    binaryComponent B p = binaryComponent B q := by
  classical
  have hpq := ((binaryComponent_mem B p q).mp h).2
  ext z
  rw [binaryComponent_mem, binaryComponent_mem]
  constructor
  · rintro ⟨hz,hpz⟩
    exact ⟨hz,Relation.EqvGen.trans q p z (Relation.EqvGen.symm p q hpq) hpz⟩
  · rintro ⟨hz,hqz⟩
    exact ⟨hz,Relation.EqvGen.trans p q z hpq hqz⟩

theorem binaryComponent_adjacent_mem {l : ℕ} [NeZero l]
    {B : BinaryFace l → ZMod 2} {p a b : BinaryFace l}
    (ha : a ∈ binaryComponent B p) (hb : B b ≠ 0) (hab : binaryCoCube a b) :
    b ∈ binaryComponent B p := by
  obtain ⟨ha0,hpa⟩ := (binaryComponent_mem B p a).mp ha
  exact (binaryComponent_mem B p b).mpr
    ⟨hb,Relation.EqvGen.trans p a b hpa
      (Relation.EqvGen.rel a b ⟨ha0,hb,hab⟩)⟩

/-- The component mask has zero cube sum: all occupied faces of any
cube intersecting the component lie in that same component. -/
theorem binaryComponent_cubeClosed {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (hB : binaryCubeClosed B) (p : BinaryFace l) :
    binaryCubeClosed (binaryMask (binaryComponent B p)) := by
  classical
  intro x j
  by_cases hh : ∃ i : Fin 6, binaryCubeFace x j i ∈ binaryComponent B p
  · obtain ⟨i,hi⟩ := hh
    have he (k : Fin 6) :
        binaryMask (binaryComponent B p) (binaryCubeFace x j k) =
          B (binaryCubeFace x j k) := by
      by_cases hk : B (binaryCubeFace x j k) = 0
      · have hnot : binaryCubeFace x j k ∉ binaryComponent B p := by
          intro hm
          exact ((binaryComponent_mem B p _).mp hm).1 hk
        simp [binaryMask,hnot,hk]
      · have hm := binaryComponent_adjacent_mem hi hk
          (show binaryCoCube (binaryCubeFace x j i) (binaryCubeFace x j k)
            from ⟨x,j,i,k,rfl,rfl⟩)
        have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
        simp [binaryMask,hm,hone _ hk]
    unfold binaryCubeSum
    simp_rw [he]
    exact hB x j
  · have he (k : Fin 6) :
        binaryMask (binaryComponent B p) (binaryCubeFace x j k) = 0 := by
      have hnot : binaryCubeFace x j k ∉ binaryComponent B p :=
        fun hk => hh ⟨k,hk⟩
      simp [binaryMask,hnot]
    simp [binaryCubeSum,he]

/-- Connectedness in the cut formulation: any nonempty proper part of a
set has a cubical edge to its complement. This is the property needed
for a spanning-tree / bounded-neighbor exploration encoding. -/
def binaryCutConnected {l : ℕ} (S : Finset (BinaryFace l)) : Prop :=
  S.Nonempty ∧ ∀ T : Finset (BinaryFace l), T ⊆ S → T.Nonempty → T ≠ S →
    ∃ a ∈ T, ∃ b ∈ S, b ∉ T ∧ binaryCoCube a b

theorem binaryComponent_cutConnected {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (p : BinaryFace l) (hp : B p ≠ 0) :
    binaryCutConnected (binaryComponent B p) := by
  classical
  refine ⟨⟨p,binaryComponent_self hp⟩,?_⟩
  intro T hsub hT hne
  by_contra hcross
  have hstep (a b : BinaryFace l) (hab : binaryActiveAdjacent B a b) :
      a ∈ T ↔ b ∈ T := by
    constructor
    · intro ha
      by_contra hb
      have hbc := binaryComponent_adjacent_mem (hsub ha) hab.2.1 hab.2.2
      exact hcross ⟨a,ha,b,hbc,hb,hab.2.2⟩
    · intro hb
      by_contra ha
      have hba := binaryCoCube_symm hab.2.2
      have hac := binaryComponent_adjacent_mem (hsub hb) hab.1 hba
      exact hcross ⟨b,hb,a,hac,ha,hba⟩
  have hreach (a b : BinaryFace l)
      (h : Relation.EqvGen (binaryActiveAdjacent B) a b) : a ∈ T ↔ b ∈ T := by
    induction h with
    | rel a b hab => exact hstep a b hab
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨a,ha⟩ := hT
  have hpa := ((binaryComponent_mem B p a).mp (hsub ha)).2
  have hpT : p ∈ T := (hreach p a hpa).mpr ha
  apply hne
  ext b
  constructor
  · exact fun hb => hsub hb
  · intro hb
    exact (hreach p b ((binaryComponent_mem B p b).mp hb).2).mp hpT

/-! ## The component masks partition the original field. -/

def binaryComponentFamily {l : ℕ} [NeZero l] (B : BinaryFace l → ZMod 2) :
    Finset (Finset (BinaryFace l)) := by
  classical
  exact (Finset.univ.filter fun p => B p ≠ 0).image (binaryComponent B)

theorem binaryComponentFamily_mem {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (S : Finset (BinaryFace l)) :
    S ∈ binaryComponentFamily B ↔ ∃ p : BinaryFace l, B p ≠ 0 ∧
      S = binaryComponent B p := by
  classical
  unfold binaryComponentFamily
  constructor
  · intro h
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp h
    exact ⟨p,(Finset.mem_filter.mp hp).2,he.symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

theorem binaryComponentMask_sum {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (q : BinaryFace l) :
    (∑ S ∈ binaryComponentFamily B, binaryMask S q) = B q := by
  classical
  by_cases hq : B q = 0
  · rw [hq]
    apply Finset.sum_eq_zero
    intro S hS
    obtain ⟨p,_,rfl⟩ := (binaryComponentFamily_mem B S).mp hS
    have hnot : q ∉ binaryComponent B p := fun h =>
      ((binaryComponent_mem B p q).mp h).1 hq
    simp [binaryMask,hnot]
  · have hself := binaryComponent_self hq
    have hmem : binaryComponent B q ∈ binaryComponentFamily B :=
      (binaryComponentFamily_mem B _).mpr ⟨q,hq,rfl⟩
    have hone : ∀ z : ZMod 2, z ≠ 0 → z=1 := by decide
    calc
      _ = binaryMask (binaryComponent B q) q := by
        apply Finset.sum_eq_single (binaryComponent B q)
        · intro S hS hne
          obtain ⟨p,_,rfl⟩ := (binaryComponentFamily_mem B S).mp hS
          have hnot : q ∉ binaryComponent B p := fun h =>
            hne (binaryComponent_eq h)
          simp [binaryMask,hnot]
        · intro hnot
          exact (hnot hmem).elim
      _ = B q := by simp [binaryMask,hself,hone _ hq]

theorem binaryComponentFlux_sum {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (a b : ZMod l) :
    (∑ S ∈ binaryComponentFamily B, binaryPlaneFlux (binaryMask S) a b) =
      binaryPlaneFlux B a b := by
  classical
  unfold binaryPlaneFlux
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  exact binaryComponentMask_sum B _

theorem binaryComponent_exists_flux {l : ℕ} [NeZero l]
    (B : BinaryFace l → ZMod 2) (hf : binaryPlaneFlux B 0 0 ≠ 0) :
    ∃ S ∈ binaryComponentFamily B, binaryPlaneFlux (binaryMask S) 0 0 ≠ 0 := by
  classical
  by_contra! h
  have hz : (∑ S ∈ binaryComponentFamily B, binaryPlaneFlux (binaryMask S) 0 0) = 0 :=
    Finset.sum_eq_zero (fun S hS => h S hS)
  exact hf ((binaryComponentFlux_sum B 0 0).symm.trans hz)

theorem binaryMask_support {P : Type*} [Fintype P] (S : Finset P) :
    (Finset.univ.filter fun p : P => binaryMask S p ≠ 0) = S := by
  classical
  ext p
  by_cases hp : p ∈ S <;> simp [binaryMask,hp]

/-! ## Discharge the geometric cover premise for the actual twisted Wilson field. -/

def binaryPeierlsFamily (l : ℕ) [NeZero l] : Finset (Finset (BinaryFace l)) := by
  classical
  exact Finset.univ.filter fun S =>
    binaryCubeClosed (binaryMask S) ∧ binaryCutConnected S ∧ l^2 ≤ S.card

theorem binaryPeierlsFamily_size (l : ℕ) [NeZero l]
    (S : Finset (BinaryFace l)) (hS : S ∈ binaryPeierlsFamily l) :
    l^2 ≤ S.card := by
  classical
  unfold binaryPeierlsFamily at hS
  exact (Finset.mem_filter.mp hS).2.2.2

/-- For each actual twisted curl the occupied set contains a large
connected, closed mask from the fixed (configuration-independent) family.
No component existence, closure, flux, area or cover hypothesis remains. -/
theorem binaryPeierlsFamily_cover {l : ℕ} [NeZero l]
    (U : BinaryLink l → ZMod 2) :
    ∃ S ∈ binaryPeierlsFamily l,
      ∀ p ∈ S, (binaryCentralSeam l + binaryCurl l U) p ≠ 0 := by
  classical
  let B := binaryCentralSeam l+binaryCurl l U
  have hB : binaryCubeClosed B := binaryTwistedCurl_cubeClosed U
  have hf : binaryPlaneFlux B 0 0 ≠ 0 := by
    change binaryPlaneFlux (binaryCentralSeam l+binaryCurl l U) 0 0 ≠ 0
    rw [binaryTwistedCurl_flux]
    decide
  obtain ⟨S,hS,hflux⟩ := binaryComponent_exists_flux B hf
  obtain ⟨p,hp,he⟩ := (binaryComponentFamily_mem B S).mp hS
  subst S
  have hclosed := binaryComponent_cubeClosed B hB p
  have hconn := binaryComponent_cutConnected B p hp
  have harea := binaryCubeClosed_area_lower _ hclosed hflux
  rw [binaryMask_support] at harea
  refine ⟨binaryComponent B p, ?_, ?_⟩
  · unfold binaryPeierlsFamily
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hclosed,hconn,harea⟩
  · intro q hq
    exact ((binaryComponent_mem B p q).mp hq).1

/-- Specialize the verified erasure inequality with the actual cover.
Only the weighted enumeration of the explicit family remains. -/
theorem binaryPartition_peierls_actualCover {l : ℕ} [NeZero l]
    (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    binaryPartition (binaryCurl l) q (binaryCentralSeam l) ≤
      (∑ S ∈ binaryPeierlsFamily l, q ^ S.card) *
        binaryPartition (binaryCurl l) q 0 :=
  binaryPartition_peierls (binaryCurl l) q hq hq1 (binaryCentralSeam l)
    (binaryPeierlsFamily l) binaryPeierlsFamily_cover

end TopologicalSeed
end YangMills

#print axioms YangMills.TopologicalSeed.binaryCubeSum_expand
#print axioms YangMills.TopologicalSeed.binaryCubeClosed_add
#print axioms YangMills.TopologicalSeed.binaryCurl_cubeClosed
#print axioms YangMills.TopologicalSeed.binaryCentralSeam_cubeClosed
#print axioms YangMills.TopologicalSeed.binaryTwistedCurl_cubeClosed
#print axioms YangMills.TopologicalSeed.binaryPlaneSite_step_trans0
#print axioms YangMills.TopologicalSeed.binaryPlaneSite_step_trans1
#print axioms YangMills.TopologicalSeed.binaryCubeClosed_flux_trans0
#print axioms YangMills.TopologicalSeed.binaryCubeClosed_flux_trans1
#print axioms YangMills.TopologicalSeed.binaryCubeClosed_area_lower
#print axioms YangMills.TopologicalSeed.binaryCoCube_symm
#print axioms YangMills.TopologicalSeed.binaryCoCube_card_le
#print axioms YangMills.TopologicalSeed.binaryComponent_mem
#print axioms YangMills.TopologicalSeed.binaryComponent_self
#print axioms YangMills.TopologicalSeed.binaryComponent_eq
#print axioms YangMills.TopologicalSeed.binaryComponent_adjacent_mem
#print axioms YangMills.TopologicalSeed.binaryComponent_cubeClosed
#print axioms YangMills.TopologicalSeed.binaryComponent_cutConnected
#print axioms YangMills.TopologicalSeed.binaryComponentFamily_mem
#print axioms YangMills.TopologicalSeed.binaryComponentMask_sum
#print axioms YangMills.TopologicalSeed.binaryComponentFlux_sum
#print axioms YangMills.TopologicalSeed.binaryComponent_exists_flux
#print axioms YangMills.TopologicalSeed.binaryMask_support
#print axioms YangMills.TopologicalSeed.binaryPeierlsFamily_size
#print axioms YangMills.TopologicalSeed.binaryPeierlsFamily_cover
#print axioms YangMills.TopologicalSeed.binaryPartition_peierls_actualCover
