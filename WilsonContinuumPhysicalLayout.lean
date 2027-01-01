import WilsonContinuumSlabSeparation

/-!
# Stage 9AA — Common physical-time layout for the actual anchored samples

Verified baseline 9498ba944c68e3c2ed6cecc53ceaf4f55144c814 (782 audit reports).

The lattice mesh is the reciprocal of the actual positive integer
denominator D. Use D links for the unit anchor and the inter-pair gap,
and floor(t D), floor(u D) for the two additional elapsed times.
For a block with k+1 ≤ K D, sufficiently large physical period provides
one common sample with all six exact period identities and at least D
links in each of the three remaining circular four-mark gaps.

The physical-volume threshold is independent of the cutoff; the mesh
error vanishes by the actual strictly increasing denominator. Apply
9Z's uniform bound three times to the same sample and weighted mark.
This removes the choice of admissible physical time gaps. It does not
establish dense test realization, convergence of the two-mark values
to mixed OS heat pairings, or the weak-coupling seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter MeasureTheory
open scoped Topology BigOperators Classical ComplexConjugate

variable {g : GaugeGroup}

/-- Rounding a nonnegative physical duration down at mesh 1/D
has error at most one mesh unit. -/
theorem physicalFloor_distance (D : ℕ) (hD : 0 < D) (t : ℝ) (ht : 0 ≤ t) :
    dist ((Nat.floor (t*(D:ℝ)) : ℝ)*(D:ℝ)⁻¹) t ≤ (D:ℝ)⁻¹ := by
  have hd : (0 : ℝ) < (D:ℝ) := by exact_mod_cast hD
  let n : ℕ := Nat.floor (t*(D:ℝ))
  have hlo : (n:ℝ) ≤ t*(D:ℝ) := Nat.floor_le (mul_nonneg ht hd.le)
  have hhi : t*(D:ℝ) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hcancel : t*(D:ℝ)*(D:ℝ)⁻¹ = t := by
    rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
  have h1 := mul_le_mul_of_nonneg_right hlo (inv_nonneg.mpr hd.le)
  have h2 := mul_lt_mul_of_pos_right hhi (inv_pos.mpr hd)
  rw [hcancel] at h1
  rw [hcancel,add_mul,one_mul] at h2
  change dist ((n:ℝ)*(D:ℝ)⁻¹) t ≤ (D:ℝ)⁻¹
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h1)]
  linarith only [h2]

/-- A single physical volume threshold fits all three four-mark
arrangements with at least one physical unit of residual wrap gap.
K,T,U are cutoff-independent integer upper bounds, not lattice lengths. -/
theorem physicalAnchored_fit (C : WilsonFamily g) (N p k K T U : ℕ)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htT : t ≤ (T:ℝ)) (huU : u ≤ (U:ℝ))
    (hk : k+1 ≤ K*(C.denominator N).val)
    (hP : 4*K+2*T+2*U+4 ≤ (C.period p).val) :
    let D := (C.denominator N).val
    2*((k+1)+(D-1+Nat.floor (t*(D:ℝ))+Nat.floor (u*(D:ℝ))+1)+(k+1))+
      (D-1+1)+D ≤ ((cubeSides (C.period p*C.denominator N)) timeAxis).val := by
  dsimp only
  let D := (C.denominator N).val
  let P := (C.period p).val
  let n := Nat.floor (t*(D:ℝ))
  let e := Nat.floor (u*(D:ℝ))
  have hd := (C.denominator N).pos
  have hdR : (0:ℝ) < (D:ℝ) := by exact_mod_cast hd
  have hnR : (n:ℝ) ≤ (T:ℝ)*(D:ℝ) :=
    (Nat.floor_le (mul_nonneg ht hdR.le)).trans
      (mul_le_mul_of_nonneg_right htT hdR.le)
  have heR : (e:ℝ) ≤ (U:ℝ)*(D:ℝ) :=
    (Nat.floor_le (mul_nonneg hu hdR.le)).trans
      (mul_le_mul_of_nonneg_right huU hdR.le)
  have hn : n ≤ T*D := by exact_mod_cast hnR
  have he : e ≤ U*D := by exact_mod_cast heR
  have hk' : k+1 ≤ K*D := hk
  have hP' : 4*K+2*T+2*U+4 ≤ P := hP
  change 2*((k+1)+(D-1+n+e+1)+(k+1))+(D-1+1)+D ≤ P*D
  calc
    _ ≤ 2*(K*D+(D+T*D+U*D)+K*D)+D+D := by omega
    _ = (4*K+2*T+2*U+4)*D := by ring
    _ ≤ P*D := Nat.mul_le_mul_right D hP'

/-- An actual common-cutoff sample formed by the existing exact
period-identity constructor; no new mark or measure is substituted. -/
def physicalAnchoredSample (C : WilsonFamily g) (N p k K T U : ℕ)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htT : t ≤ (T:ℝ)) (huU : u ≤ (U:ℝ))
    (hk : k+1 ≤ K*(C.denominator N).val)
    (hP : 4*K+2*T+2*U+4 ≤ (C.period p).val)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M) :
    WilsonPublicAnchoredSample C N p := by
  let D := (C.denominator N).val
  let n := Nat.floor (t*(D:ℝ))
  let e := Nat.floor (u*(D:ℝ))
  have hd : 0 < D := (C.denominator N).pos
  have hfit : 2*((k+1)+(D-1+n+e+1)+(k+1))+(D-1+1)+D ≤
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val :=
    physicalAnchored_fit C N p k K T U t u ht hu htT huU hk hP
  have hfit1 : 2*((k+1)+(D-1+n+e+1)+(k+1))+(D-1+1)+1 ≤
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val := by omega
  exact anchoredSample_of_margin C N p k (D-1) n e (D-1) F hF M hM0 hM hfit1

/-- The physical anchor is exactly one, both rounding errors are at
most the actual mesh, and every relevant circular gap is ≥ D. -/
theorem physicalAnchoredSample_margins (C : WilsonFamily g) (N p k K T U : ℕ)
    (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htT : t ≤ (T:ℝ)) (huU : u ≤ (U:ℝ))
    (hk : k+1 ≤ K*(C.denominator N).val)
    (hP : 4*K+2*T+2*U+4 ≤ (C.period p).val)
    (F : WilsonOpenBlockData g (cubeSides (C.period p*C.denominator N)) k → ℂ)
    (hF : Measurable F) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ q, ‖F q‖ ≤ M) :
    let S := physicalAnchoredSample C N p k K T U t u ht hu htT huU hk hP F hF M hM0 hM
    let D := (C.denominator N).val
    ((S.n0+1 : ℕ):ℝ)*C.mesh N = 1 ∧
    dist ((S.n:ℝ)*C.mesh N) t ≤ C.mesh N ∧
    dist ((S.extra:ℝ)*C.mesh N) u ≤ C.mesh N ∧
    D ≤ S.n0+1 ∧ D ≤ S.c+1 ∧
    D ≤ S.d0+1 ∧ D ≤ S.d1+1 ∧ D ≤ S.d2+1 := by
  let S := physicalAnchoredSample C N p k K T U t u ht hu htT huU hk hP F hF M hM0 hM
  let D := (C.denominator N).val
  let n := Nat.floor (t*(D:ℝ))
  let e := Nat.floor (u*(D:ℝ))
  have hd : 0 < D := (C.denominator N).pos
  have hdR : (0:ℝ) < (D:ℝ) := by exact_mod_cast hd
  have hS_k : S.k = k := rfl
  have hS_n0 : S.n0 = D-1 := rfl
  have hS_n : S.n = n := rfl
  have hS_e : S.extra = e := rfl
  have hS_c : S.c = D-1 := rfl
  have hfit : 2*((k+1)+(D-1+n+e+1)+(k+1))+(D-1+1)+D ≤
      ((cubeSides (C.period p*C.denominator N)) timeAxis).val :=
    physicalAnchored_fit C N p k K T U t u ht hu htT huU hk hP
  have hl0 := S.hfour0
  have hl1 := S.hfour1
  have hl2 := S.hfour2
  rw [hS_k,hS_n0,hS_c] at hl0
  rw [hS_k,hS_n0,hS_n,hS_c] at hl1
  rw [hS_k,hS_n0,hS_n,hS_e,hS_c] at hl2
  have hanchor : ((S.n0+1 : ℕ):ℝ)*C.mesh N = 1 := by
    rw [hS_n0, Nat.sub_add_cancel (show 1 ≤ D by omega)]
    change (D:ℝ)*(D:ℝ)⁻¹ = 1
    exact mul_inv_cancel₀ hdR.ne'
  have hn : dist ((S.n:ℝ)*C.mesh N) t ≤ C.mesh N := by
    rw [hS_n]
    exact physicalFloor_distance D hd t ht
  have he : dist ((S.extra:ℝ)*C.mesh N) u ≤ C.mesh N := by
    rw [hS_e]
    exact physicalFloor_distance D hd u hu
  have hm0 : D ≤ S.n0+1 := by rw [hS_n0]; omega
  have hmc : D ≤ S.c+1 := by rw [hS_c]; omega
  have hd0 : D ≤ S.d0+1 := by omega
  have hd1 : D ≤ S.d1+1 := by omega
  have hd2 : D ≤ S.d2+1 := by omega
  exact ⟨hanchor,hn,he,hm0,hmc,hd0,hd1,hd2⟩

/-- Simultaneous large-volume and fine-mesh conditions are eventually
available along the actual increasing public order. No additional
geometric coverage or convergence hypothesis on the order is used. -/
theorem physicalAnchored_eventual_geometry (C : WilsonFamily g)
    (order : ℕ → ℕ) (horder : StrictMono order)
    (K T U : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ start floor : ℕ, ∀ j N : ℕ, start ≤ j → floor ≤ N →
      4*K+2*T+2*U+4 ≤ (C.period (order j)).val ∧ C.mesh N ≤ ε := by
  obtain ⟨b,hb⟩ := exists_nat_ge (1/ε)
  refine ⟨4*K+2*T+2*U+4,b,?_⟩
  intro j N hj hN
  have hper : j ≤ (C.period (order j)).val :=
    (wilsonStrictNat_ge_index order horder j).trans
      (wilsonStrictNat_ge_index (fun i => (C.period i).val) C.periodStrict (order j))
  have hden : N+1 ≤ (C.denominator N).val := wilsonDenominator_ge_succ C N
  have hD : (0:ℝ) < ((C.denominator N).val:ℝ) := by
    exact_mod_cast (C.denominator N).pos
  have hbD : (b:ℝ) ≤ ((C.denominator N).val:ℝ) := by
    exact_mod_cast (show b ≤ (C.denominator N).val by omega)
  have hmul := (div_le_iff₀ hε).mp (hb.trans hbD)
  refine ⟨hj.trans hper,?_⟩
  rw [WilsonFamily.mesh, inv_eq_one_div]
  exact (div_le_iff₀ hD).2 (by simpa only [mul_comm] using hmul)

/-- The actual native physical length of D links is exactly one.
Thus any common separation radius at most one is permitted for
the three physical circular layouts above. -/
theorem nativeMesh_denominator_unit (C : YM.Family g.core) (N : ℕ) :
    C.S.a N * (((wilsonFamily C).denominator N).val : ℝ) = 1 := by
  let D := ((wilsonFamily C).denominator N).val
  have hd : (0:ℝ) < (D:ℝ) := by
    exact_mod_cast ((wilsonFamily C).denominator N).pos
  change (D:ℝ)⁻¹ * (D:ℝ) = 1
  exact inv_mul_cancel₀ hd.ne'

/-- One uniform fourth-moment constant controls Q0,Q1,Q2 of the
very same public sample. The physical layout above supplies all
five gap bounds with m = its actual mesh denominator. The mark
and all weighted words must be the same for all three cuts. -/
theorem fourthMoments_uniform_of_commonSample
    (C : YM.Family g.core) (h : YM.FullVolume.FixedBounds C)
    (J : Type) [Fintype J] (r : J → ℕ)
    (v : ∀ j : J, Fin (r j) → C.book.Token) (δ : ℝ) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℕ,
        ∀ S : WilsonPublicAnchoredSample (wilsonFamily C) N p,
        ∀ (ι : Type) [Fintype ι] (pat : ι → J) (a : ι → ℂ)
        (x : ∀ i : ι, Fin (r (pat i)) → YM.Lattice.Site (C.side N p)),
        (∀ b U,
          S.F (nativeBlockData (s := cubeSides (C.side N p))
            (linearBlockTimes (l := C.side N p) S.k b)
            (linearBlockEnd (l := C.side N p) S.k b) U) =
            ∑ i, a i * ∏ j, C.seen (N := N) (p := p) (v (pat i) j)
              (ordinaryPlacedSites b (x i) j) U) →
        (∀ b U,
          wilsonReflectedBlockMark S.k S.F
            (nativeBlockData (s := cubeSides (C.side N p))
              (linearBlockTimes (l := C.side N p) S.k b)
              (linearBlockEnd (l := C.side N p) S.k b) U) =
            ∑ i, conj (a i) * ∏ j, C.seen (N := N) (p := p)
              (C.book.reflectedToken YM.timeAxis (v (pat i) j))
              (reflectedPlacedSites S.k b (x i) j) U) →
        ∀ (τ : ∀ i : ι, Fin (r (pat i)) → ℕ) (m : ℕ),
        (∀ i, a i ≠ 0 → ∀ j, x i j YM.timeAxis =
          (τ i j : ZMod (C.side N p).val)) →
        (∀ i, a i ≠ 0 → ∀ j, τ i j ≤ S.k) →
        (∀ i, a i ≠ 0 → YM.FullVolume.spaceout C δ (N,p) (x i)) →
        0 < m → m ≤ S.n0+1 → m ≤ S.c+1 →
        m ≤ S.d0+1 → m ≤ S.d1+1 → m ≤ S.d2+1 →
        δ ≤ C.S.a N * (m : ℝ) →
        S.Q0 ≤ B*(∑ i, ‖a i‖)^4 ∧
        S.Q1 ≤ B*(∑ i, ‖a i‖)^4 ∧
        S.Q2 ≤ B*(∑ i, ‖a i‖)^4 := by
  obtain ⟨B,hB,hbound⟩ := fourthMoment_uniform_of_separatedSlabs C h J r v δ hδ
  refine ⟨B,hB,?_⟩
  filter_upwards [hbound] with N hN
  intro p S ι _ pat a x hP hR τ m ht hk hs hm hn hc hd0 hd1 hd2 hδm
  have hn1 : m ≤ S.n0+S.n+1 := by omega
  have hn2 : m ≤ S.n0+S.n+S.extra+1 := by omega
  refine ⟨?_,?_,?_⟩
  · exact hN p S.k S.n0 S.c S.d0 S.F S.hfour0
      ι pat a x hP hR τ m ht hk hs hm hn hc hd0 hδm
  · exact hN p S.k (S.n0+S.n) S.c S.d1 S.F S.hfour1
      ι pat a x hP hR τ m ht hk hs hm hn1 hc hd1 hδm
  · exact hN p S.k (S.n0+S.n+S.extra) S.c S.d2 S.F S.hfour2
      ι pat a x hP hR τ m ht hk hs hm hn2 hc hd2 hδm

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.physicalFloor_distance
#print axioms YangMills.WilsonNativeLocalization.physicalAnchored_fit
#print axioms YangMills.WilsonNativeLocalization.physicalAnchoredSample
#print axioms YangMills.WilsonNativeLocalization.physicalAnchoredSample_margins
#print axioms YangMills.WilsonNativeLocalization.physicalAnchored_eventual_geometry
#print axioms YangMills.WilsonNativeLocalization.nativeMesh_denominator_unit
#print axioms YangMills.WilsonNativeLocalization.fourthMoments_uniform_of_commonSample
