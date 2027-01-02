import WilsonContinuumJointSum

/-!
# Stage 9AF — Exact integer-time samples and mixed joint-smear limits

Verified baseline a2e75dc3007757f736a05a48555a265bee0a1c7c (838 reports).

The actual mesh is the reciprocal of an integer. Thus all three lattice
gaps at integer physical times can be realized exactly by the existing
physical sample construction, without moving-test convergence.
Use the same fixed positive-time palette, common fourth-moment bound,
and original public joint-smear quadratures. The continuum inequality
is conditional only on the numerical seed and the already supplied
construction regularity, bounds, and ordered public hierarchy.

This is not point-word identification or a proof of the seed.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter MeasureTheory Set
open scoped Topology BigOperators Classical ComplexConjugate
variable {g : GaugeGroup}

/-- Specialize the actual positive-smear construction to integer
physical delays. Expose exact lengths of the chosen witness (the older
existence theorem only exposed a rounding bound). The proof reuses
the same geometric, mark, and moment theorems as Stage 9AB/9AC. -/
theorem nativePositiveSmear_integerSamples (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
    (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
      ∀ i : Fin (r j), 0 < z i YM.timeAxis)
    (t u : ℕ) :
    ∃ K P : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, P ≤ (C.S.period p).val →
        ∃ S : WilsonPublicAnchoredSample (wilsonFamily C) N p,
          S.k+1 ≤ K*((wilsonFamily C).denominator N).val ∧
          S.n0+1 = ((wilsonFamily C).denominator N).val ∧
          S.n = t*((wilsonFamily C).denominator N).val ∧
          S.extra = u*((wilsonFamily C).denominator N).val ∧
          S.Q0 ≤ B ∧ S.Q1 ≤ B ∧ S.Q2 ≤ B ∧
          S.E0 = (nativePositiveSmearPair C N p
            ((wilsonFamily C).denominator N).val r v test c).re ∧
          S.E1 = (nativePositiveSmearPair C N p
            ((1+t)*((wilsonFamily C).denominator N).val) r v test c).re ∧
          S.E2 = (nativePositiveSmearPair C N p
            ((1+t+u)*((wilsonFamily C).denominator N).val) r v test c).re := by
  choose K P N₀ δ A hδ hA hweight hgeom using
    fun j : Fin m => nativePositiveSmear_geometry C (v j) (test j) (hpos j)
  let Kall : ℕ := 1 + ∑ j, K j
  let Pall : ℕ := (∑ j, P j) + (4*Kall+2*t+2*u+4)
  let Nall : ℕ := ∑ j, N₀ j
  let L : ℝ := 1 + ∑ j, (δ j)⁻¹
  let d : ℝ := 1/L
  have hsum : 0 ≤ ∑ j, (δ j)⁻¹ :=
    Finset.sum_nonneg (fun j _ => inv_nonneg.mpr (hδ j).le)
  have hL : 0 < L := by dsimp [L]; linarith
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : d ≤ 1 := by
    unfold d
    apply (div_le_iff₀ hL).2
    dsimp [L]
    linarith
  have hdd (j : Fin m) : d ≤ δ j := by
    have h1 : (δ j)⁻¹ ≤ ∑ i, (δ i)⁻¹ :=
      Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hδ i).le) (Finset.mem_univ j)
    have h2 : (δ j)⁻¹ ≤ L := by dsimp [L]; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (hδ j).le
    rw [inv_mul_cancel₀ (hδ j).ne'] at h3
    exact (div_le_iff₀ hL).2 (by simpa [mul_comm] using h3)
  let Aall : ℝ := ∑ j, ‖c j‖*A j
  have hAall : 0 ≤ Aall := Finset.sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (hA j))
  obtain ⟨B,hB,hbound⟩ := fourthMoments_uniform_of_commonSample C hBounds (Fin m) r v d hd
  let R : ℕ := ∑ j : Fin m, ∑ i : Fin (r j), C.ref (v j i).1
  refine ⟨Kall,Pall,B*Aall^4,by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop Nall,eventually_ge_atTop R] with N hN hNall hR
  intro p hPall
  let D : ℕ := ((wilsonFamily C).denominator N).val
  let k : ℕ := Kall*D-1
  have hD : 0 < D := ((wilsonFamily C).denominator N).pos
  have hK : 0 < Kall := by dsimp [Kall]; omega
  have hKD : 0 < Kall*D := Nat.mul_pos hK hD
  have hk : k+1 = Kall*D := by dsimp [k]; omega
  have hPfit : 4*Kall+2*t+2*u+4 ≤ ((wilsonFamily C).period p).val := by
    change 4*Kall+2*t+2*u+4 ≤ (C.S.period p).val
    dsimp [Pall] at hPall
    omega
  let I := PositiveSmearIndex C N p r
  let a : I → ℂ := positiveSmearCoeff C N p r test c
  let x (i : I) := i.2
  let τ (i : I) (j : Fin (r i.1)) : ℤ := ZMod.valMinAbs (x i j YM.timeAxis)
  have hdata (i : I) (hi : a i ≠ 0) :
      YM.FullVolume.spaceout C d (N,p) (x i) ∧
      ∀ j : Fin (r i.1), C.ref (v i.1 j).1 ≤ N ∧
        (stencilTimeRadius C (v i.1 j).1 : ℤ) ≤ τ i j ∧
        τ i j + (stencilTimeRadius C (v i.1 j).1 : ℤ) ≤ (k:ℤ) := by
    have hW : publicSmearWeight (wilsonFamily C) N p (test i.1) (x i) ≠ 0 := by
      intro hzero
      apply hi
      change c i.1 * publicSmearWeight (wilsonFamily C) N p (test i.1) (x i) = 0
      rw [hzero,mul_zero]
    have hNsum : N₀ i.1 ≤ Nall :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i.1)
    have hPsum : P i.1 ≤ ∑ j, P j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i.1)
    have hP' : P i.1 ≤ (C.S.period p).val := by dsimp [Pall] at hPall; omega
    have hKsum : K i.1 ≤ ∑ j, K j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i.1)
    have hK' : K i.1 ≤ Kall := by dsimp [Kall]; omega
    have hfit : K i.1 * D ≤ k+1 := by rw [hk]; exact Nat.mul_le_mul_right D hK'
    obtain ⟨hs,hj⟩ := hgeom i.1 N p k (hNsum.trans hNall) hP' hfit (x i) hW
    refine ⟨?_,hj⟩
    intro q w hqw
    exact (hdd i.1).trans (hs q w hqw)
  have hcast (i : I) (j : Fin (r i.1)) :
      x i j YM.timeAxis = (τ i j : ZMod (C.side N p).val) := by
    exact (ZMod.coe_valMinAbs (x i j YM.timeAxis)).symm
  obtain ⟨F,hF,M,hM0,hM,hread⟩ := nativeWeighted_placedMarks C hMade hReg N p k I
    (fun i => r i.1) (fun i => v i.1) a x τ
    (fun i hi j => ((hdata i hi).2 j).1) (fun i _ j => hcast i j)
    (fun i hi j => ((hdata i hi).2 j).2.1) (fun i hi j => ((hdata i hi).2 j).2.2)
  let S := physicalAnchoredSample (wilsonFamily C) N p k Kall t u (t:ℝ) (u:ℝ)
    (by positivity) (by positivity) le_rfl le_rfl hk.le hPfit F hF M hM0 hM
  obtain ⟨ha,hn,he,hn0,hc,hd0,hd1',hd2⟩ :=
    physicalAnchoredSample_margins (wilsonFamily C) N p k Kall t u (t:ℝ) (u:ℝ)
      (by positivity) (by positivity) le_rfl le_rfl hk.le hPfit F hF M hM0 hM
  have hnat (i : I) (hi : a i ≠ 0) (j : Fin (r i.1)) :
      0 ≤ τ i j ∧ τ i j ≤ (k:ℤ) := by
    have hl := ((hdata i hi).2 j).2.1
    have hh := ((hdata i hi).2 j).2.2
    omega
  let σ (i : I) (j : Fin (r i.1)) : ℕ := (τ i j).toNat
  have hσ (i : I) (hi : a i ≠ 0) (j : Fin (r i.1)) :
      x i j YM.timeAxis = (σ i j : ZMod (C.side N p).val) := by
    rw [hcast i j]
    have hcast' : (σ i j : ℤ) = τ i j := Int.toNat_of_nonneg (hnat i hi j).1
    rw [← hcast',Int.cast_natCast]
  have hσk (i : I) (hi : a i ≠ 0) (j : Fin (r i.1)) : σ i j ≤ S.k := by
    change (τ i j).toNat ≤ k
    have hh := (hnat i hi j).2
    omega
  have hdMesh : d ≤ C.S.a N * (D:ℝ) := by
    change d ≤ C.S.a N * (((wilsonFamily C).denominator N).val:ℝ)
    rw [nativeMesh_denominator_unit C N]
    exact hd1
  obtain ⟨hq0,hq1,hq2⟩ := hN p S I (fun i => i.1) a x
    (fun b W => (hread b W).1) (fun b W => (hread b W).2) σ D
    hσ hσk (fun i hi => (hdata i hi).1) hD hn0 hc hd0 hd1' hd2 hdMesh
  have hmass : (∑ i : I, ‖a i‖) ≤ Aall := by
    change (∑ i : PositiveSmearIndex C N p r, ‖positiveSmearCoeff C N p r test c i‖) ≤ Aall
    rw [Fintype.sum_sigma]
    unfold Aall
    apply Finset.sum_le_sum
    intro j _
    simp only [positiveSmearCoeff,norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hweight j N p) (norm_nonneg _)
  have hmass4 : (∑ i : I, ‖a i‖)^4 ≤ Aall^4 :=
    pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => norm_nonneg _)) hmass _
  have hlast := mul_le_mul_of_nonneg_left hmass4 hB
  have hReady (i : I) (j : Fin (r i.1)) : C.ref (v i.1 j).1 ≤ N := by
    have h₁ : C.ref (v i.1 j).1 ≤ ∑ b : Fin (r i.1), C.ref (v i.1 b).1 :=
      Finset.single_le_sum (fun b _ => Nat.zero_le (C.ref (v i.1 b).1)) (Finset.mem_univ j)
    have h₂ : (∑ b : Fin (r i.1), C.ref (v i.1 b).1) ≤ R :=
      Finset.single_le_sum (fun a _ => Nat.zero_le (∑ b : Fin (r a), C.ref (v a b).1))
        (Finset.mem_univ i.1)
    exact h₁.trans (h₂.trans hR)
  obtain ⟨h0,h1,h2⟩ := anchoredSample_eq_nativeCenteredMoments C hMade N p S I
    (fun i => r i.1) (fun i => v i.1) a x
    hReady (fun b W => (hread b W).1) (fun b W => (hread b W).2)
  have haExact : S.n0+1 = D := by
    change D-1+1 = D
    omega
  have hnExact : S.n = t*D := by
    change Nat.floor ((t:ℝ)*(D:ℝ)) = t*D
    rw [← Nat.cast_mul, Nat.floor_natCast]
  have heExact : S.extra = u*D := by
    change Nat.floor ((u:ℝ)*(D:ℝ)) = u*D
    rw [← Nat.cast_mul, Nat.floor_natCast]
  have hs1 : S.n0+S.n+1 = (1+t)*D := by
    rw [hnExact,Nat.add_mul,one_mul]
    omega
  have hs2 : S.n0+S.n+S.extra+1 = (1+t+u)*D := by
    rw [hnExact,heExact,Nat.add_mul,Nat.add_mul,one_mul]
    omega
  rw [haExact] at h0
  rw [hs1] at h1
  rw [hs2] at h2
  exact ⟨S,hk.le,haExact,hnExact,heExact,hq0.trans hlast,hq1.trans hlast,hq2.trans hlast,h0,h1,h2⟩

/-- An integer physical delay is exactly represented at EVERY cutoff. -/
theorem nativeIntegerDelay_mesh (C : YM.Family g.core) (N q : ℕ) :
    ((q*((wilsonFamily C).denominator N).val : ℕ) : ℝ)*C.S.a N = (q:ℝ) := by
  calc
    _ = (q:ℝ)*(C.S.a N * (((wilsonFamily C).denominator N).val:ℝ)) := by
      push_cast <;> ring
    _ = _ := by rw [nativeMesh_denominator_unit,mul_one]

/-- A fixed original public joint test at an integer physical delay. -/
def nativeIntegerJointSmear (C : YM.Family g.core) {a b : ℕ}
    (v : Fin a → C.book.Token) (w : Fin b → C.book.Token)
    (f : WilsonFamily.SeparatedTest a) (h : WilsonFamily.SeparatedTest b)
    (hf : ∀ x : Points a, x ∈ tsupport f → ∀ i, 0 < x i YM.timeAxis)
    (hh : ∀ y : Points b, y ∈ tsupport h → ∀ i, 0 < y i YM.timeAxis)
    (q : ℕ) : WilsonFixedPublicSmear (wilsonFamily C) :=
  ⟨a+b, Fin.addCases (fun i => C.book.reflectedToken YM.timeAxis (v i)) w,
    jointSeparatedTest f h (q:ℝ) (by positivity) hf hh⟩

/-- No moving-test comparison is needed: the joint test is the same
fixed continuum test at every cutoff. -/
theorem nativePositiveSmearPair_integer_eq_jointSmears (C : YM.Family g.core)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
    (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
      ∀ i : Fin (r j), 0 < z i YM.timeAxis)
    (q : ℕ) :
    ∃ P : ℕ, ∀ N p : ℕ, P ≤ (C.S.period p).val →
      nativePositiveSmearPair C N p (q*((wilsonFamily C).denominator N).val) r v test c =
        ∑ i : Fin m, ∑ j : Fin m, (conj (c i)*c j) *
          (nativeIntegerJointSmear C (v i) (v j) (test i) (test j)
            (hpos i) (hpos j) q).eval N p := by
  obtain ⟨P,hP⟩ := nativePositiveSmearPair_eq_jointSmears C r v test c hpos
    (q:ℝ) (by positivity)
  refine ⟨P,?_⟩
  intro N p hp
  have he := nativeIntegerDelay_mesh C N q
  have hq : 0 ≤ ((q*((wilsonFamily C).denominator N).val : ℕ):ℝ)*C.S.a N := by
    rw [he]
    positivity
  have h := hP N p (q*((wilsonFamily C).denominator N).val) hp hq he.le
  simpa only [nativeIntegerJointSmear, WilsonFixedPublicSmear.eval, he] using h

/-- The original unselected public mixed joint-smear readout; not a
selected phase nor a presumed transfer-operator limit. -/
def nativeIntegerSmearLimit (C : YM.Family g.core)
    (T : Hierarchy (wilsonFamily C))
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
    (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
      ∀ i : Fin (r j), 0 < z i YM.timeAxis)
    (q : ℕ) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, (conj (c i)*c j) *
    (nativeIntegerJointSmear C (v i) (v j) (test i) (test j)
      (hpos i) (hpos j) q).mixedLimit T).re

/-- One diagonal sequence realizes all three exact integer-time
readouts, with the common moment bound and any requested cutoff
floor. This lemma is independent of the seed. -/
theorem nativeIntegerSmear_diagonal (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C)
    (T : Hierarchy (wilsonFamily C)) (order : ℕ → ℕ)
    (hOrder : StrictMono order) (hP : T.Properties order)
    {m : ℕ} (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
    (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
    (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
      ∀ i : Fin (r j), 0 < z i YM.timeAxis)
    (t u N₀ : ℕ) :
    ∃ (cutoff target : ℕ → ℕ)
      (S : (i : ℕ) → WilsonPublicAnchoredSample (wilsonFamily C)
        (cutoff i) (order (target i))) (B : ℝ),
      (∀ i, N₀ ≤ cutoff i) ∧
      Tendsto cutoff atTop atTop ∧ Tendsto target atTop atTop ∧
      Tendsto (fun i => ((((wilsonFamily C).period (order (target i))).val:ℕ):ℝ)) atTop atTop ∧
      (∀ i, ((S i).n:ℝ)*(wilsonFamily C).mesh (cutoff i) = (t:ℝ)) ∧
      Tendsto (fun i => (S i).E0) atTop
        (𝓝 (nativeIntegerSmearLimit C T r v test c hpos 1)) ∧
      Tendsto (fun i => (S i).E1) atTop
        (𝓝 (nativeIntegerSmearLimit C T r v test c hpos (1+t))) ∧
      Tendsto (fun i => (S i).E2) atTop
        (𝓝 (nativeIntegerSmearLimit C T r v test c hpos (1+t+u))) ∧
      ∀ i, (S i).Q0 ≤ B ∧ (S i).Q1 ≤ B ∧ (S i).Q2 ≤ B := by
  obtain ⟨K,P,B,hB,hSample⟩ := nativePositiveSmear_integerSamples C hMade hReg hBounds
    r v test c hpos t u
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.1 hSample
  let q : Fin 3 → ℕ := ![1,1+t,1+t+u]
  choose L hL using fun j : Fin 3 =>
    nativePositiveSmearPair_integer_eq_jointSmears C r v test c hpos (q j)
  let start : ℕ := P + ∑ j : Fin 3, L j
  let I := Fin 3 × Fin m × Fin m
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let J : I → WilsonFixedPublicSmear (wilsonFamily C) := fun i =>
    nativeIntegerJointSmear C (v i.2.1) (v i.2.2) (test i.2.1) (test i.2.2)
      (hpos i.2.1) (hpos i.2.2) (q i.1)
  let tests : Fin (Fintype.card I) → WilsonFixedPublicSmear (wilsonFamily C) :=
    fun i => J (e.symm i)
  obtain ⟨cutoff,target,hStart,hIndex,hCut,hFloor,hC,hT,hconv⟩ :=
    wilsonPublicSmear_simultaneous_diagonal T order hP (Fintype.card I) tests
      start (max N₀ N₁) (fun _ => 0)
  have hLarge (i : ℕ) : start ≤ (C.S.period (order (target i))).val := by
    have h := (hStart i).trans (wilsonStrictNat_ge_index order hOrder (target i))
    exact h.trans (wilsonStrictNat_ge_index
      (fun p => ((wilsonFamily C).period p).val) (wilsonFamily C).periodStrict (order (target i)))
  have hPlarge (i : ℕ) : P ≤ (C.S.period (order (target i))).val := by
    have hi := hLarge i
    dsimp [start] at hi
    omega
  have hLlarge (j : Fin 3) (i : ℕ) : L j ≤ (C.S.period (order (target i))).val := by
    have hj : L j ≤ ∑ l : Fin 3, L l :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (L l)) (Finset.mem_univ j)
    have hi := hLarge i
    dsimp [start] at hi
    omega
  have hSamples (i : ℕ) := hN₁ (cutoff i) ((le_max_right N₀ N₁).trans (hCut i))
    (order (target i)) (hPlarge i)
  choose S hk ha hn he hQ0 hQ1 hQ2 hE0 hE1 hE2 using hSamples
  have hJoint (j : Fin 3) (i k : Fin m) :
      Tendsto (fun n => (J (j,i,k)).eval (cutoff n) (order (target n)))
        atTop (𝓝 ((J (j,i,k)).mixedLimit T)) := by
    simpa only [tests,Equiv.symm_apply_apply] using hconv (e (j,i,k))
  have hRead (j : Fin 3) :
      Tendsto (fun n => (nativePositiveSmearPair C (cutoff n) (order (target n))
        (q j*((wilsonFamily C).denominator (cutoff n)).val) r v test c).re)
        atTop (𝓝 (nativeIntegerSmearLimit C T r v test c hpos (q j))) := by
    let z : ℕ → (Fin m → Fin m → ℂ) :=
      fun n i k => (J (j,i,k)).eval (cutoff n) (order (target n))
    let lim : Fin m → Fin m → ℂ := fun i k => (J (j,i,k)).mixedLimit T
    have hz : Tendsto z atTop (𝓝 lim) := by
      apply tendsto_pi_nhds.2
      intro i
      apply tendsto_pi_nhds.2
      intro k
      exact hJoint j i k
    let R : (Fin m → Fin m → ℂ) → ℝ := fun Z =>
      (∑ i : Fin m, ∑ k : Fin m, (conj (c i)*c k)*Z i k).re
    have hCont : Continuous R := by
      unfold R
      apply Complex.continuous_re.comp
      have hcoord (i k : Fin m) :
          Continuous (fun Z : Fin m → Fin m → ℂ => Z i k) :=
        (continuous_apply k).comp (continuous_apply i)
      exact continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun k _ =>
        continuous_const.mul (hcoord i k)))
    have hc : ContinuousAt R lim := hCont.continuousAt
    have hReal := hc.tendsto.comp hz
    have hEq (n : ℕ) := hL j (cutoff n) (order (target n)) (hLlarge j n)
    have hEqFun :
        (fun n => (nativePositiveSmearPair C (cutoff n) (order (target n))
          (q j*((wilsonFamily C).denominator (cutoff n)).val) r v test c).re) =
        (fun n => (∑ i : Fin m, ∑ k : Fin m, (conj (c i)*c k) *
          (J (j,i,k)).eval (cutoff n) (order (target n))).re) := by
      funext n
      exact congrArg Complex.re (hEq n)
    rw [hEqFun]
    exact hReal
  refine ⟨cutoff,target,S,B,fun i => (le_max_left N₀ N₁).trans (hCut i),hC,hT,
    wilsonPublicPeriod_tendsto_atTop _ order target hOrder hT,?_,?_,?_,?_,
    fun i => ⟨hQ0 i,hQ1 i,hQ2 i⟩⟩
  · intro i
    rw [hn i]
    exact nativeIntegerDelay_mesh C (cutoff i) t
  · have h := hRead (0 : Fin 3)
    have hq0 : q 0 = 1 := rfl
    rw [hq0] at h
    simp only [one_mul] at h
    simpa only [← hE0] using h
  · have h := hRead (1 : Fin 3)
    have hq1 : q 1 = 1+t := rfl
    rw [hq1] at h
    simpa only [← hE1] using h
  · have h := hRead (2 : Fin 3)
    have hq2 : q 2 = 1+t+u := rfl
    rw [hq2] at h
    simpa only [← hE2] using h

/-- The actual mixed separated-smear inequality conditional on the
one-scale estimate. Thermal errors vanish for each fixed palette and
pair of integer delays. The surviving prefactor is exactly the anchor
readout; in particular it does NOT depend on the decay time. -/
theorem nativeIntegerSmear_decay_of_seed (C : YM.Family g.core)
    (hMade : C.Makes) (hReg : WilsonRegularity (wilsonFamily C))
    (hBounds : YM.FullVolume.FixedBounds C)
    (T : Hierarchy (wilsonFamily C)) (order : ℕ → ℕ)
    (hOrder : StrictMono order) (hP : T.Properties order)
    (hSeed : WilsonDyadicSmallDefect (wilsonFamily C) order) :
    ∃ rate : ℝ, 0 < rate ∧
      ∀ (m : ℕ) (r : Fin m → ℕ) (v : ∀ j, Fin (r j) → C.book.Token)
        (test : ∀ j, WilsonFamily.SeparatedTest (r j)) (c : Fin m → ℂ)
        (hpos : ∀ j (z : Points (r j)), z ∈ tsupport (test j) →
          ∀ i : Fin (r j), 0 < z i YM.timeAxis) (t u : ℕ),
      nativeIntegerSmearLimit C T r v test c hpos (1+t) -
        nativeIntegerSmearLimit C T r v test c hpos (1+t+u) ≤
        nativeIntegerSmearLimit C T r v test c hpos 1 * Real.exp (-rate*(t:ℝ)) := by
  obtain ⟨base,hperiod,Ns,hseed⟩ := hSeed
  obtain ⟨Nb,hβ⟩ := wilsonBeta_eventualNonneg_of_regularity (wilsonFamily C) order hReg
  let rate := wilsonTransferSeedRate base
  have hr : 0 < rate := wilsonTransferSeedRate_pos base
  refine ⟨rate,hr,?_⟩
  intro m r v test c hpos t u
  obtain ⟨cutoff,target,S,B,hN,_,_,hL,ht,hA,hX,hY,hQ⟩ :=
    nativeIntegerSmear_diagonal C hMade hReg hBounds T order hOrder hP r v test c hpos
      t u (max Ns Nb)
  let L : ℕ → ℝ := fun i => (((wilsonFamily C).period (order (target i))).val:ℝ)
  let error : ℕ → ℝ := fun i => Real.exp (-rate*L i/2)*(1+B)
  have herror : Tendsto error atTop (𝓝 0) :=
    wilsonPublicThermalEnvelope_tendsto_zero rate hr L hL B
  have htend : Tendsto (fun i => ((S i).n:ℝ)*(wilsonFamily C).mesh (cutoff i))
      atTop (𝓝 (t:ℝ)) := by
    have heq : (fun i => ((S i).n:ℝ)*(wilsonFamily C).mesh (cutoff i)) =
        (fun _ : ℕ => (t:ℝ)) := funext ht
    rw [heq]
    exact tendsto_const_nhds
  have hb (i : ℕ) : (S i).E1-(S i).E2 ≤
      ((S i).E0+error i)*Real.exp (-rate*(((S i).n:ℝ)*(wilsonFamily C).mesh (cutoff i)))+
        error i+error i := by
    obtain ⟨j,hj⟩ := hperiod (target i)
    obtain ⟨h0,h1,h2⟩ := hQ i
    exact (S i).anchored_le_of_seed base j
      (hβ (cutoff i) ((le_max_right Ns Nb).trans (hN i)) (target i)) hj
      (hseed (cutoff i) ((le_max_left Ns Nb).trans (hN i)) (target i)) B h0 h1 h2
  exact wilsonPublicAnchored_limit rate (t:ℝ) _ _ _
    (fun i => (S i).E0) (fun i => (S i).E1) (fun i => (S i).E2)
    (fun i => ((S i).n:ℝ)*(wilsonFamily C).mesh (cutoff i)) error
    hA hX hY htend herror hb

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmear_integerSamples
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerDelay_mesh
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerJointSmear
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmearPair_integer_eq_jointSmears
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerSmearLimit
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerSmear_diagonal
#print axioms YangMills.WilsonNativeLocalization.nativeIntegerSmear_decay_of_seed
