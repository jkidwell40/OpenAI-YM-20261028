import WilsonContinuumNativeLocalization

/-!
# Stage 9V — Finite stencil placement in the actual transfer blocks

Verified baseline fda08e8d5973bb8c95ccf943cfa31d56d4a0cee0 (740 reports).
Use the actual fixed integer stencil of each native token. A temporal
margin in lattice units implies Stage 9U's edge coverage, without
changing the footprint, the field or the measure.

The same reference mark is valid at every translated block and at
every reversed block, by exact native pull identities. The arithmetic
of the six common-period sample lengths is also explicit.

This is finite-cutoff geometry. It does not prove convergence to the
mixed OS heat pairing or uniform fourth moments, nor the seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open MeasureTheory
open scoped BigOperators Classical

section Geometry

variable {g : GaugeGroup} {l : ℕ+}

/-- Start layers of a literal forward block of k+1 links. -/
def linearBlockTimes (k : ℕ) (b : ZMod l.val) :
    Fin (k+1) → TransferTimeIndex (cubeSides l) :=
  fun j => b + (j.val : ZMod l.val)

def linearBlockEnd (k : ℕ) (b : ZMod l.val) :
    TransferTimeIndex (cubeSides l) := b + ((k+1 : ℕ) : ZMod l.val)

/-- The radius is fixed for a grade, independent of cutoff and period. -/
def stencilTimeRadius (C : YM.Family g.core) (d : ℕ) : ℕ :=
  (C.localSection d).stencil.sup
    (fun y => max (y YM.timeAxis).toNat (-y YM.timeAxis).toNat)

theorem stencilTimeRadius_bounds (C : YM.Family g.core) (d : ℕ)
    (y : YM.Lattice.Cover) (hy : y ∈ (C.localSection d).stencil) :
    -(stencilTimeRadius C d : ℤ) ≤ y YM.timeAxis ∧
      y YM.timeAxis ≤ (stencilTimeRadius C d : ℤ) := by
  have h : max (y YM.timeAxis).toNat (-y YM.timeAxis).toNat ≤ stencilTimeRadius C d :=
    Finset.le_sup (f := fun z => max (z YM.timeAxis).toNat (-z YM.timeAxis).toNat) hy
  have hp := (le_max_left (y YM.timeAxis).toNat (-y YM.timeAxis).toNat).trans h
  have hm := (le_max_right (y YM.timeAxis).toNat (-y YM.timeAxis).toNat).trans h
  omega

/-- The interior time-margin test implies coverage of the literal
native footprint. No assumption of an arbitrary edge predicate remains.
It is enough to place every stencil vertex in a stored start layer;
we deliberately leave the final endpoint available but unused here. -/
theorem stencilCovered_of_margin (C : YM.Family g.core)
    (N p k d : ℕ) (b : ZMod (C.side N p).val)
    (a : ℤ) (x : YM.Lattice.Site (C.side N p))
    (hx : x YM.timeAxis = b + (a : ZMod (C.side N p).val))
    (hlo : (stencilTimeRadius C d : ℤ) ≤ a)
    (hhi : a + (stencilTimeRadius C d : ℤ) ≤ (k : ℤ))
    (e : YM.Lattice.Edge (YM.Lattice.Site (C.side N p)))
    (he : e.1 ∈ (C.localSection d).footprint x) :
    EdgeCovered (s := cubeSides (C.side N p)) (linearBlockTimes (l := C.side N p) k b) (linearBlockEnd (l := C.side N p) k b) e := by
  unfold YM.Source.SectionData.footprint at he
  obtain ⟨y,hy,hye⟩ := Finset.mem_image.mp he
  obtain ⟨hyl,hyu⟩ := stencilTimeRadius_bounds C d y hy
  have h0 : 0 ≤ y YM.timeAxis + a := by omega
  have hmax : y YM.timeAxis + a ≤ (k : ℤ) := by omega
  let j : Fin (k+1) := ⟨(y YM.timeAxis+a).toNat, by omega⟩
  have hj : (j.val : ℤ) = y YM.timeAxis + a := Int.toNat_of_nonneg h0
  have ht : linearBlockTimes (l := C.side N p) k b j = e.1 timeAxis := by
    rw [← hye]
    change b + (j.val : ZMod (C.side N p).val) =
      (y YM.timeAxis : ZMod (C.side N p).val) + x YM.timeAxis
    rw [hx]
    calc
      _ = b + ((j.val : ℤ) : ZMod (C.side N p).val) := by simp
      _ = _ := by rw [hj, Int.cast_add]; ring
  unfold EdgeCovered
  split
  · exact ⟨j,ht⟩
  · exact Or.inr ⟨j,ht⟩

end Geometry

section SameMark
variable {g : GaugeGroup} {l : ℕ+}

/-- Native homogeneous time translation of the literal joined site. -/
theorem join_timeTranslate (t b : ZMod l.val) (x : TransferSpatialSite (cubeSides l)) :
    @HAdd.hAdd (YM.Lattice.Site l) (YM.Lattice.Site l) (YM.Lattice.Site l) inferInstance
      (transferJoinSite (s := cubeSides l) t x)
      (transferJoinSite (s := cubeSides l) b 0) =
    transferJoinSite (s := cubeSides l) (t+b) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (transferJoinSite (s := cubeSides l) t x) timeAxis +
      (transferJoinSite (s := cubeSides l) b 0) timeAxis =
      (transferJoinSite (s := cubeSides l) (t+b) x) timeAxis
    simp only [transferJoinSite_time]
    change (t+b : ZMod l.val) = t+b
    rfl
  · change @HAdd.hAdd (ZMod l.val) (ZMod l.val) (ZMod l.val) inferInstance
        ((transferJoinSite (s := cubeSides l) t x) j.castSucc)
        ((transferJoinSite (s := cubeSides l) b 0) j.castSucc) =
        (transferJoinSite (s := cubeSides l) (t+b) x) j.castSucc
    simp only [transferJoinSite_space, Pi.zero_apply]
    exact @add_zero (ZMod l.val) inferInstance (x j)

/-- Translation acts on exactly the data stored by the open block. -/
theorem linearBlockData_translate (k : ℕ) (b : ZMod l.val)
    (U : Configuration g l) :
    nativeBlockData (s := cubeSides (l)) (linearBlockTimes (l := l) k (0 : ZMod l.val)) (linearBlockEnd (l := l) k 0)
      (YM.Lattice.translate (transferJoinSite (s := cubeSides l) b 0) U) =
    nativeBlockData (s := cubeSides (l)) (linearBlockTimes (l := l) k b) (linearBlockEnd (l := l) k b) U := by
  have hS (t : ZMod l.val) :
      transferSpatialLayers (s := cubeSides l)
        (YM.Lattice.translate (transferJoinSite (s := cubeSides l) b 0) U) t =
      transferSpatialLayers (s := cubeSides l) U (t+b) := by
    funext e
    rcases e with ⟨x,i⟩
    unfold transferSpatialLayers YM.Lattice.translate
    rw [join_timeTranslate] <;> rfl
  have hT (t : ZMod l.val) :
      transferTemporalLayers (s := cubeSides l)
        (YM.Lattice.translate (transferJoinSite (s := cubeSides l) b 0) U) t =
      transferTemporalLayers (s := cubeSides l) U (t+b) := by
    funext x
    unfold transferTemporalLayers YM.Lattice.translate
    rw [join_timeTranslate] <;> rfl
  simp only [nativeBlockData, linearBlockTimes, linearBlockEnd, hS, hT, add_comm]
  let S : ZMod l.val → TransferSpatialLinks g (cubeSides l) :=
    fun t => transferSpatialLayers (s := cubeSides l) U t
  let T : ZMod l.val → TransferTemporalLinks g (cubeSides l) :=
    fun t => transferTemporalLayers (s := cubeSides l) U t
  have hz (t : ZMod l.val) : b + (t+0) = b+t :=
    congrArg (fun z : ZMod l.val => b+z) (add_zero t)
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg S (hz ((0 : Fin (k+1)).val : ZMod l.val))
    · exact congrArg S (hz ((k+1 : ℕ) : ZMod l.val))
  · apply Prod.ext
    · funext j
      exact congrArg S (hz (j.succ.val : ZMod l.val))
    · funext j
      exact congrArg T (hz (j.val : ZMod l.val))

/-- Reflection of a block based at zero into a block based at b is
the verified reversal of endpoints, internal slices and temporal links.
The reflection center uses b+k+1, not b+k. -/
theorem linearBlockData_reflect (k : ℕ) (b : ZMod l.val)
    (U : Configuration g l) :
    nativeBlockData (s := cubeSides (l)) (linearBlockTimes (l := l) k (0 : ZMod l.val)) (linearBlockEnd (l := l) k 0)
      (YM.Lattice.pull (YM.Signed.mirror YM.timeAxis)
        (transferJoinSite (s := cubeSides l) (linearBlockEnd (l := l) k b) 0) U) =
    transferReflectOpenBlock (fun H : TransferTemporalLinks g (cubeSides l) => H⁻¹) k
      (nativeBlockData (s := cubeSides (l)) (linearBlockTimes (l := l) k b) (linearBlockEnd (l := l) k b) U) := by
  simp only [nativeBlockData, transferReflectOpenBlock, transferReverseInternal,
    mirrorSpatialLayers, mirrorTemporalLayers, linearBlockTimes, linearBlockEnd, zero_add]
  let S : ZMod l.val → TransferSpatialLinks g (cubeSides l) :=
    fun t => transferSpatialLayers (s := cubeSides l) U t
  let T : ZMod l.val → TransferTemporalLinks g (cubeSides l) :=
    fun t => transferTemporalLayers (s := cubeSides l) U t
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg S (show b + ((k+1 : ℕ) : ZMod l.val) -
          ((0 : Fin (k+1)).val : ZMod l.val) =
          b + ((k+1 : ℕ) : ZMod l.val) by simp)
    · exact congrArg S (show b + ((k+1 : ℕ) : ZMod l.val) -
          ((k+1 : ℕ) : ZMod l.val) = b + ((0 : Fin (k+1)).val : ZMod l.val) by
          simp <;> ring)
  · apply Prod.ext
    · funext j
      have hj : (j.val+1)+ (j.rev.val+1) = k+1 := by
        simp only [Fin.val_rev]
        omega
      have hc := congrArg (fun z : ℕ => (z : ZMod l.val)) hj
      push_cast at hc
      have ht : b + ((k+1 : ℕ) : ZMod l.val) -
          (j.succ.val : ZMod l.val) = b + (j.rev.succ.val : ZMod l.val) := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at hc ⊢
        rw [← hc]
        ring
      exact congrArg S ht
    · funext j
      have hj : j.val + j.rev.val + 1 = k+1 := by
        simp only [Fin.val_rev]
        omega
      have hc := congrArg (fun z : ℕ => (z : ZMod l.val)) hj
      push_cast at hc
      have ht : b + ((k+1 : ℕ) : ZMod l.val) -
          (j.val : ZMod l.val) - 1 = b + (j.rev.val : ZMod l.val) := by
        simp only [Nat.cast_add, Nat.cast_one] at hc ⊢
        rw [← hc]
        ring
      exact congrArg (fun t : ZMod l.val => (T t)⁻¹) ht

/-- A single actual monomial mark works at every forward and reversed
placement of a block of the chosen length. The finite stencil margins
are explicit; no independent edge coverage assumption is required. -/
theorem nativeProduct_placedMarks (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (N p k r : ℕ) (v : Fin r → C.book.Token)
    (hv : ∀ j, C.ref (v j).1 ≤ N)
    (x : Fin r → YM.Lattice.Site (C.side N p)) (a : Fin r → ℤ)
    (hx : ∀ j, x j YM.timeAxis = (a j : ZMod (C.side N p).val))
    (hlo : ∀ j, (stencilTimeRadius C (v j).1 : ℤ) ≤ a j)
    (hhi : ∀ j, a j + (stencilTimeRadius C (v j).1 : ℤ) ≤ (k : ℤ)) :
    ∃ F : WilsonOpenBlockData g (cubeSides (C.side N p)) k → ℂ,
      Measurable F ∧ ∃ M : ℝ, 0 ≤ M ∧ (∀ q, ‖F q‖ ≤ M) ∧
      ∀ (b : ZMod (C.side N p).val) (U : Configuration g (C.side N p)),
        F (nativeBlockData (s := cubeSides (C.side N p)) (linearBlockTimes (l := C.side N p) k b) (linearBlockEnd (l := C.side N p) k b) U) =
          (∏ j, C.seen (N := N) (p := p) (v j)
            (@HAdd.hAdd (YM.Lattice.Site (C.side N p)) (YM.Lattice.Site (C.side N p))
              (YM.Lattice.Site (C.side N p)) inferInstance (x j)
              (transferJoinSite (s := cubeSides (C.side N p)) b 0)) U)
        ∧ wilsonReflectedBlockMark k F
            (nativeBlockData (s := cubeSides (C.side N p)) (linearBlockTimes (l := C.side N p) k b) (linearBlockEnd (l := C.side N p) k b) U) =
          ∏ j, C.seen (N := N) (p := p) (C.book.reflectedToken YM.timeAxis (v j))
            (YM.Lattice.affine (YM.Signed.mirror YM.timeAxis)
              (transferJoinSite (s := cubeSides (C.side N p)) (linearBlockEnd (l := C.side N p) k b) 0)
              (x j)) U := by
  have hCover : ∀ j (e : YM.Lattice.Edge (YM.Lattice.Site (C.side N p))),
      e.1 ∈ (C.localSection (v j).1).footprint (x j) →
      e.1 + YM.Lattice.step e.2 ∈ (C.localSection (v j).1).footprint (x j) →
      EdgeCovered (s := cubeSides (C.side N p)) (linearBlockTimes (l := C.side N p) k (0 : ZMod (C.side N p).val))
        (linearBlockEnd (l := C.side N p) k 0) e := by
    intro j e he _
    exact stencilCovered_of_margin C N p k (v j).1 0 (a j) (x j)
      (by rw [zero_add]; exact hx j) (hlo j) (hhi j) e he
  obtain ⟨F,hF,M,hM0,hM,hFread⟩ := nativeProduct_localizes C hReg N p k r v x
    (linearBlockTimes (l := C.side N p) k (0 : ZMod (C.side N p).val)) (linearBlockEnd (l := C.side N p) k 0) hCover
  refine ⟨F,hF,M,hM0,hM,?_⟩
  intro b U
  constructor
  · rw [← linearBlockData_translate (l := C.side N p) k b U, hFread]
    apply Finset.prod_congr rfl
    intro j _
    exact ((C.factory (v j).1 N p).cylinder_shift (C.localSection (v j).1)
      (v j).2 (x j) (transferJoinSite (s := cubeSides (C.side N p)) b 0) U).symm
  · unfold wilsonReflectedBlockMark transferReflectedMark
    rw [← linearBlockData_reflect (l := C.side N p) k b U, hFread]
    exact (reflectedProduct C hMade N p r v hv YM.timeAxis x
      (transferJoinSite (s := cubeSides (C.side N p)) (linearBlockEnd (l := C.side N p) k b) 0) U).symm

end SameMark

section ExistingCuts
variable {g : GaugeGroup} {l : ℕ+}

/-- A run of successor layers has the literal time coordinate b+j
on the native periodic lattice. -/
theorem successiveTimes_linear (k : ℕ) (σ : Fin (k+1) → ZMod l.val)
    (h : ∀ j : Fin k, σ j.succ = σ j.castSucc + 1) :
    ∀ j, σ j = linearBlockTimes (l := l) k (σ 0) j := by
  intro j
  refine Fin.induction ?_ (fun i ih => ?_) j
  · simp [linearBlockTimes]
  · rw [h i, ih]
    simp only [linearBlockTimes, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] <;> ring

/-- The actual four-block cycle is a literal placement, including its
wraparound endpoint. -/
theorem fourCutData_linear (lengths : Fin 4 → ℕ)
    (e : TransferCyclicCut (TransferTimeIndex (cubeSides l)) lengths)
    (i : Fin 4) (U : Configuration g l) :
    transferPeriodicBlockData lengths e.index
      (transferSpatialLayers (s := cubeSides l) U,transferTemporalLayers (s := cubeSides l) U) i =
    nativeBlockData (s := cubeSides (l)) (linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩))
      (linearBlockEnd (l := l) (lengths i) (e.index ⟨i,0⟩)) U := by
  have ht : (fun j : Fin (lengths i+1) => e.index ⟨i,j⟩) =
      linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩) :=
    funext (successiveTimes_linear (l := l) (lengths i) _ (e.internal i))
  have hb : e.index ⟨i+1,0⟩ = linearBlockEnd (l := l) (lengths i) (e.index ⟨i,0⟩) := by
    rw [e.boundary, show e.index ⟨i,Fin.last (lengths i)⟩ =
      linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩) (Fin.last (lengths i)) from congrFun ht _]
    let b : ZMod l.val := e.index ⟨i,0⟩
    change b + (lengths i : ZMod l.val) + 1 =
      b + ((lengths i+1 : ℕ) : ZMod l.val)
    simp only [Nat.cast_add, Nat.cast_one] <;> ring
  rw [periodicBlockData_native, ht, hb]

/-- The actual eight-block cycle used by all three fourth moments has
the same literal placement rule. -/
theorem eightCutData_linear (lengths : Fin 8 → ℕ)
    (e : TransferEightCyclicCut (TransferTimeIndex (cubeSides l)) lengths)
    (i : Fin 8) (U : Configuration g l) :
    transferEightPeriodicBlockData lengths e.index
      (transferSpatialLayers (s := cubeSides l) U,transferTemporalLayers (s := cubeSides l) U) i =
    nativeBlockData (s := cubeSides (l)) (linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩))
      (linearBlockEnd (l := l) (lengths i) (e.index ⟨i,0⟩)) U := by
  have ht : (fun j : Fin (lengths i+1) => e.index ⟨i,j⟩) =
      linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩) :=
    funext (successiveTimes_linear (l := l) (lengths i) _ (e.internal i))
  have hb : e.index ⟨i+1,0⟩ = linearBlockEnd (l := l) (lengths i) (e.index ⟨i,0⟩) := by
    rw [e.boundary, show e.index ⟨i,Fin.last (lengths i)⟩ =
      linearBlockTimes (l := l) (lengths i) (e.index ⟨i,0⟩) (Fin.last (lengths i)) from congrFun ht _]
    let b : ZMod l.val := e.index ⟨i,0⟩
    change b + (lengths i : ZMod l.val) + 1 =
      b + ((lengths i+1 : ℕ) : ZMod l.val)
    simp only [Nat.cast_add, Nat.cast_one] <;> ring
  change nativeBlockData (s := cubeSides (l)) (fun j => e.index ⟨i,j⟩) (e.index ⟨i+1,0⟩) U = _
  rw [ht, hb]

end ExistingCuts

/-- The original sample record can be populated with all six exact
period identities whenever the longest four-mark arrangement fits.
The unused gap lengths are computed as the remainders (minus one). -/
def anchoredSample_of_margin {g : GaugeGroup} (C : WilsonFamily g) (N p k n0 n extra c : ℕ)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M)
    (hfit : 2*((k+1)+(n0+n+extra+1)+(k+1))+(c+1)+1 ≤
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val) :
    WilsonPublicAnchoredSample C N p := by
  let L := ((cubeSides (C.period p*C.denominator N)) timeAxis).val
  change 2*((k+1)+(n0+n+extra+1)+(k+1))+(c+1)+1 ≤ L at hfit
  refine {
    k := k
    n0 := n0
    n := n
    extra := extra
    c := c
    a0 := L-((k+1)+(n0+1)+(k+1)+1)
    a1 := L-((k+1)+(n0+n+1)+(k+1)+1)
    a2 := L-((k+1)+(n0+n+extra+1)+(k+1)+1)
    d0 := L-(2*((k+1)+(n0+1)+(k+1))+(c+1)+1)
    d1 := L-(2*((k+1)+(n0+n+1)+(k+1))+(c+1)+1)
    d2 := L-(2*((k+1)+(n0+n+extra+1)+(k+1))+(c+1)+1)
    F := F
    hF := hF
    M := M
    hM0 := hM0
    hM := hM
    hL0 := ?_
    hL1 := ?_
    hL2 := ?_
    hfour0 := ?_
    hfour1 := ?_
    hfour2 := ?_ } <;>
      change _ = L <;> omega

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.stencilTimeRadius_bounds
#print axioms YangMills.WilsonNativeLocalization.stencilCovered_of_margin
#print axioms YangMills.WilsonNativeLocalization.join_timeTranslate
#print axioms YangMills.WilsonNativeLocalization.linearBlockData_translate
#print axioms YangMills.WilsonNativeLocalization.linearBlockData_reflect
#print axioms YangMills.WilsonNativeLocalization.nativeProduct_placedMarks
#print axioms YangMills.WilsonNativeLocalization.successiveTimes_linear
#print axioms YangMills.WilsonNativeLocalization.fourCutData_linear
#print axioms YangMills.WilsonNativeLocalization.eightCutData_linear
#print axioms YangMills.WilsonNativeLocalization.anchoredSample_of_margin
