import WilsonContinuumPhysicalLayout

/-!
# Stage 9AB — Actual localized positive-time smeared polynomials

Verified Stage 9AA baseline dc1c92bec05ea6cef3347329cedcea3901da8e4c
(789 standard-only audit reports).

For a fixed finite palette of original separated tests supported strictly
inside positive Euclidean time, compactness gives a positive time margin.
The integer stencil radii and reference thresholds are fixed before
refining the mesh. Choose one physical block width for the entire palette.
Use the actual public quadrature (not an arbitrary block observable) to
construct one bounded measurable mark, its exact reflected readout, and
one common physical sample. Its three fourth moments are bounded
uniformly in cutoff and large volume.

This does not assert that the positive-time smeared states are dense in
the native OS space, or identify the limits of the two-mark values.
Neither the weak-coupling seed nor the mass gap is proved.
-/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section

namespace YangMills
namespace WilsonNativeLocalization
open Filter MeasureTheory Set
open scoped Topology BigOperators Classical ComplexConjugate

variable {g : GaugeGroup}

/-- Strictly positive time on the compact support gives one strictly
positive physical distance from the time-zero plane for every slot. -/
theorem publicTest_positiveTime_margin {n : ℕ}
    (test : WilsonFamily.SeparatedTest n)
    (hpos : ∀ z : Points n, z ∈ tsupport test → ∀ i : Fin n, 0 < z i YM.timeAxis) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ z : Points n, z ∈ tsupport test → ∀ i : Fin n, ε ≤ z i YM.timeAxis := by
  have hslot (i : Fin n) : ∃ d : ℝ, 0 < d ∧
      ∀ z : Points n, z ∈ tsupport test → d ≤ z i YM.timeAxis := by
    by_cases he : (tsupport test).Nonempty
    · have hf : Continuous (fun z : Points n => z i YM.timeAxis) := by fun_prop
      obtain ⟨z,hz,hmin⟩ := test.hasCompactSupport.exists_isMinOn he hf.continuousOn
      exact ⟨z i YM.timeAxis,hpos z hz i,fun w hw => hmin hw⟩
    · exact ⟨1,by norm_num,fun z hz => (he ⟨z,hz⟩).elim⟩
  choose d hd hdist using hslot
  let L : ℝ := 1 + ∑ i : Fin n, (d i)⁻¹
  have hsum : 0 ≤ ∑ i : Fin n, (d i)⁻¹ :=
    Finset.sum_nonneg (fun i _ => inv_nonneg.mpr (hd i).le)
  have hL : 0 < L := by dsimp [L]; linarith
  refine ⟨1/L,by positivity,?_⟩
  intro z hz i
  have h1 : (d i)⁻¹ ≤ ∑ j : Fin n, (d j)⁻¹ :=
    Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hd j).le) (Finset.mem_univ i)
  have h2 : (d i)⁻¹ ≤ L := by dsimp [L]; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (hd i).le
  rw [inv_mul_cancel₀ (hd i).ne'] at h3
  exact ((div_le_iff₀ hL).2 (by simpa [mul_comm] using h3)).trans (hdist i z hz)

/-- Stencil coverage and within-word separation for the original
quadrature, uniformly beyond a cutoff and a physical volume threshold.
The same estimates work inside any larger forward block. -/
theorem nativePositiveSmear_geometry (C : YM.Family g.core) {r : ℕ}
    (v : Fin r → C.book.Token) (test : WilsonFamily.SeparatedTest r)
    (hpos : ∀ z : Points r, z ∈ tsupport test → ∀ j : Fin r, 0 < z j YM.timeAxis) :
    ∃ K P N₀ : ℕ, ∃ δ A : ℝ,
      0 < δ ∧ 0 ≤ A ∧
      (∀ N p : ℕ, (∑ x, ‖publicSmearWeight (wilsonFamily C) N p test x‖) ≤ A) ∧
      ∀ N p k : ℕ, N₀ ≤ N → P ≤ (C.S.period p).val →
        K*((wilsonFamily C).denominator N).val ≤ k+1 →
        ∀ x : Fin r → YM.Lattice.Site (C.side N p),
          publicSmearWeight (wilsonFamily C) N p test x ≠ 0 →
          YM.FullVolume.spaceout C δ (N,p) x ∧
          ∀ j : Fin r,
            C.ref (v j).1 ≤ N ∧
            (stencilTimeRadius C (v j).1 : ℤ) ≤ ZMod.valMinAbs (x j YM.timeAxis) ∧
            ZMod.valMinAbs (x j YM.timeAxis) + (stencilTimeRadius C (v j).1 : ℤ) ≤ (k : ℤ) := by
  obtain ⟨ε,hε,hmargin⟩ := publicTest_positiveTime_margin test hpos
  obtain ⟨R,M,hM,hbox,hamp⟩ := publicTest_uniformBox test
  obtain ⟨δ,Rsep,hδ,hsep⟩ := nativeSmearWeight_spaceout_largeVolume C test
  obtain ⟨A,hA,hweight⟩ := publicSmearWeight_uniform (wilsonFamily C) test
  let L : ℕ := 1 + ∑ j : Fin r, (C.ref (v j).1 + stencilTimeRadius C (v j).1)
  obtain ⟨b,hb⟩ := exists_nat_ge ((L:ℝ)/ε)
  refine ⟨R+1,4*Rsep+1,b+L,δ,A,hδ,hA,hweight,?_⟩
  intro N p k hN hP hk x hx
  let D : ℕ := ((wilsonFamily C).denominator N).val
  have hd : 0 < D := ((wilsonFamily C).denominator N).pos
  have hdR : (0:ℝ) < (D:ℝ) := by exact_mod_cast hd
  have hden : N+1 ≤ D := wilsonDenominator_ge_succ (wilsonFamily C) N
  have hbD : (b:ℝ) ≤ (D:ℝ) := by exact_mod_cast (show b ≤ D by omega)
  have hεD : (L:ℝ) ≤ ε*(D:ℝ) := by
    have h := (div_le_iff₀ hε).mp (hb.trans hbD)
    simpa only [mul_comm] using h
  have hPnat : 4*Rsep < (C.S.period p).val := by omega
  have hPR : 4*(Rsep:ℝ) < ((C.S.period p).val:ℝ) := by exact_mod_cast hPnat
  refine ⟨hsep N p hPR x hx,?_⟩
  intro j
  have hsum : C.ref (v j).1 + stencilTimeRadius C (v j).1 ≤
      ∑ i : Fin r, (C.ref (v i).1 + stencilTimeRadius C (v i).1) :=
    Finset.single_le_sum
      (fun (i : Fin r) _ => Nat.zero_le (C.ref (v i).1 + stencilTimeRadius C (v i).1))
      (Finset.mem_univ j)
  have href : C.ref (v j).1 ≤ N := by dsimp [L] at hN; omega
  have hrad : stencilTimeRadius C (v j).1 + 1 ≤ L := by dsimp [L]; omega
  let z : Points r := WithLp.toLp 2 (fun i => (wilsonFamily C).place N p (x i))
  have ht : test z ≠ 0 := by
    intro hz
    apply hx
    unfold publicSmearWeight
    change _ * test z = 0
    rw [hz,mul_zero]
  let a : ℤ := ZMod.valMinAbs (x j YM.timeAxis)
  have hlo := hmargin z (subset_closure ht) j
  have hhi := (abs_le.mp (hbox z ht j YM.timeAxis)).2
  change ε ≤ (D:ℝ)⁻¹ * (a:ℝ) at hlo
  change (D:ℝ)⁻¹ * (a:ℝ) ≤ (R:ℝ) at hhi
  have hcancel : (D:ℝ)⁻¹ * (a:ℝ) * D = (a:ℝ) := by
    field_simp [hdR.ne'] <;> ring
  have hlow := mul_le_mul_of_nonneg_right hlo hdR.le
  have hhigh := mul_le_mul_of_nonneg_right hhi hdR.le
  rw [hcancel] at hlow hhigh
  have hlowI : (L:ℤ) ≤ a := by
    exact_mod_cast (hεD.trans hlow)
  have hhighI : a ≤ ((R*D:ℕ):ℤ) := by exact_mod_cast hhigh
  have hk' : (R+1)*D ≤ k+1 := hk
  have hk'' : R*D+D ≤ k+1 := by simpa only [Nat.add_mul,one_mul] using hk'
  have hradD : stencilTimeRadius C (v j).1 + 1 ≤ D := by omega
  refine ⟨href,?_,?_⟩
  · change (stencilTimeRadius C (v j).1 : ℤ) ≤ a
    omega
  · change a + (stencilTimeRadius C (v j).1 : ℤ) ≤ (k:ℤ)
    omega

/-- The quadrature indices vary with refinement, but the palette is fixed. -/
abbrev PositiveSmearIndex (C : YM.Family g.core) (N p : ℕ)
    {m : ℕ} (r : Fin m → ℕ) :=
  Σ j : Fin m, Fin (r j) → YM.Lattice.Site (C.side N p)

/-- The coefficient is exactly the normalized original public quadrature
weight multiplied by the chosen fixed polynomial coefficient. -/
def positiveSmearCoeff (C : YM.Family g.core) (N p : ℕ)
    {m : ℕ} (r : Fin m → ℕ) (test : ∀ j, WilsonFamily.SeparatedTest (r j))
    (c : Fin m → ℂ) (i : PositiveSmearIndex C N p r) : ℂ :=
  c i.1 * publicSmearWeight (wilsonFamily C) N p (test i.1) i.2

/-- One genuine sample for every sufficiently fine cutoff and sufficiently
large physical volume, for a specified fixed positive-time polynomial.
The readouts are exact, and the common fourth-moment bound is numerical
and independent of cutoff and period. No arbitrary coverage, mark
boundedness, spacing, weight, or fourth-moment premise is needed. -/
theorem nativePositiveSmear_commonSamples (C : YM.Family g.core)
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
          ∀ (b : ZMod (C.side N p).val) (W : Configuration g (C.side N p)),
            S.F (nativeBlockData (s := cubeSides (C.side N p))
              (linearBlockTimes (l := C.side N p) S.k b)
              (linearBlockEnd (l := C.side N p) S.k b) W) =
              ∑ i : PositiveSmearIndex C N p r, positiveSmearCoeff C N p r test c i *
                ∏ j, C.seen (N := N) (p := p) (v i.1 j) (ordinaryPlacedSites b i.2 j) W ∧
            wilsonReflectedBlockMark S.k S.F
              (nativeBlockData (s := cubeSides (C.side N p))
                (linearBlockTimes (l := C.side N p) S.k b)
                (linearBlockEnd (l := C.side N p) S.k b) W) =
              ∑ i : PositiveSmearIndex C N p r, conj (positiveSmearCoeff C N p r test c i) *
                ∏ j, C.seen (N := N) (p := p)
                  (C.book.reflectedToken YM.timeAxis (v i.1 j))
                  (reflectedPlacedSites S.k b i.2 j) W := by
  choose K P N₀ δ A hδ hA hweight hgeom using
    fun j : Fin m => nativePositiveSmear_geometry C (v j) (test j) (hpos j)
  let Kall : ℕ := 1 + ∑ j, K j
  let Pall : ℕ := (∑ j, P j) + (4*Kall+2*T+2*U+4)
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
  refine ⟨Kall,Pall,B*Aall^4,by positivity,?_⟩
  filter_upwards [hbound,eventually_ge_atTop Nall] with N hN hNall
  intro p hPall
  let D : ℕ := ((wilsonFamily C).denominator N).val
  let k : ℕ := Kall*D-1
  have hD : 0 < D := ((wilsonFamily C).denominator N).pos
  have hK : 0 < Kall := by dsimp [Kall]; omega
  have hKD : 0 < Kall*D := Nat.mul_pos hK hD
  have hk : k+1 = Kall*D := by dsimp [k]; omega
  have hPfit : 4*Kall+2*T+2*U+4 ≤ ((wilsonFamily C).period p).val := by
    change 4*Kall+2*T+2*U+4 ≤ (C.S.period p).val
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
  let S := physicalAnchoredSample (wilsonFamily C) N p k Kall T U t u ht hu htT huU
    hk.le hPfit F hF M hM0 hM
  obtain ⟨ha,hn,he,hn0,hc,hd0,hd1',hd2⟩ :=
    physicalAnchoredSample_margins (wilsonFamily C) N p k Kall T U t u ht hu htT huU
      hk.le hPfit F hF M hM0 hM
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
  refine ⟨S,hk.le,ha,hn,he,hq0.trans hlast,hq1.trans hlast,hq2.trans hlast,?_⟩
  intro b W
  exact hread b W

end WilsonNativeLocalization
end YangMills

#print axioms YangMills.WilsonNativeLocalization.publicTest_positiveTime_margin
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmear_geometry
#print axioms YangMills.WilsonNativeLocalization.PositiveSmearIndex
#print axioms YangMills.WilsonNativeLocalization.positiveSmearCoeff
#print axioms YangMills.WilsonNativeLocalization.nativePositiveSmear_commonSamples
