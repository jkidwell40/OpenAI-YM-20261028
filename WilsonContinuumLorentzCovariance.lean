import WilsonContinuumSpectralBridge

/-!
# Stage 9A — Joint spectral covariance from the public Wightman data

COMPILATION CANDIDATE following verified Stage 9, commit
3471e951023ffd834cc197c77066673c28a579c7 (405 axiom audits).

Derive the actual joint diagonal-measure transformation rule from the
Poincare product coordinates, unitary state action and uniqueness of
finite measures by characteristic functions. The Euclidean Fourier
pairing in PublicTheory entails an ADJOINT on the momentum map; it
cannot silently be replaced by the same spacetime transformation.
We prove closure under that adjoint using spatial parity conjugation
of the inverse, preserving the precise public proper Lorentz predicate.

Also derive countable boost coverage from pointwise boost existence by
second countability. The latter geometric existence theorem, analytic
spectral realization, and the uniform weak-coupling seed remain open.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 7000000

noncomputable section

namespace YangMills
open MeasureTheory Set
open scoped Topology BigOperators InnerProductSpace

/-! ## The exact public proper Lorentz transformations -/

/-- Spatial parity: keep time and reverse all three spatial coordinates.
Used only as a conjugating involution, not as a proper Lorentz transform. -/
def continuumParity : Spacetime →L[ℝ] Spacetime :=
  (show Spacetime →ₗ[ℝ] Spacetime from
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = timeAxis then x i else -x i)
      map_add' := by
        intro x y
        ext i
        change (if i = timeAxis then (x+y) i else -(x+y) i) =
          (if i = timeAxis then x i else -x i) + (if i = timeAxis then y i else -y i)
        by_cases hi : i = timeAxis <;> simp [hi, PiLp.add_apply] <;> ring
      map_smul' := by
        intro a x
        ext i
        change (if i = timeAxis then (a • x) i else -(a • x) i) =
          a * (if i = timeAxis then x i else -x i)
        by_cases hi : i = timeAxis <;> simp [hi, PiLp.smul_apply] }).toContinuousLinearMap

theorem continuumParity_apply (x : Spacetime) (i : Axis) :
    continuumParity x i = if i = timeAxis then x i else -x i := rfl

theorem continuumParity_involution (x : Spacetime) :
    continuumParity (continuumParity x) = x := by
  ext i
  by_cases hi : i = timeAxis <;> simp [continuumParity_apply, hi]

theorem continuumParity_time (x : Spacetime) :
    time (continuumParity x) = time x := by
  simp [time, continuumParity_apply]

theorem continuumParity_spatial (x : Spacetime) :
    spatial (continuumParity x) = -spatial x := by
  ext i
  change continuumParity x i.castSucc = -x i.castSucc
  rw [continuumParity_apply, if_neg (Fin.castSucc_ne_last i)]

theorem continuumParity_square (x : Spacetime) :
    minkowskiSquare (continuumParity x) = minkowskiSquare x := by
  simp [minkowskiSquare, continuumParity_time, continuumParity_spatial]

theorem continuumParity_cone (x : Spacetime) :
    continuumParity x ∈ forwardCone ↔ x ∈ forwardCone := by
  simp [forwardCone, continuumParity_time, continuumParity_spatial]

/-- The Minkowski bilinear form is represented by spatial parity in the
public Euclidean inner product used by characteristic functions. -/
theorem continuumParity_inner_comm (x y : Spacetime) :
    inner ℝ x (continuumParity y) = inner ℝ y (continuumParity x) := by
  simp only [PiLp.inner_apply]
  change (∑ i : Axis, continuumParity y i * x i) =
    ∑ i : Axis, continuumParity x i * y i
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = timeAxis <;> simp only [continuumParity_apply, hi, if_true, if_false] <;> ring

theorem continuumParity_quadratic (x : Spacetime) :
    inner ℝ x (continuumParity x) = minkowskiSquare x := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
  change (∑ i : SpaceAxis, continuumParity x i.castSucc * x i.castSucc) +
      continuumParity x timeAxis * x timeAxis = minkowskiSquare x
  have hsp : (∑ i : SpaceAxis, continuumParity x i.castSucc * x i.castSucc) =
      -(∑ i : SpaceAxis, (spatial x i)^2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [continuumParity_apply, if_neg (Fin.castSucc_ne_last i)]
    change -x i.castSucc * x i.castSucc = -(x i.castSucc)^2
    ring
  rw [hsp, continuumParity_apply, if_pos rfl, minkowskiSquare,
    EuclideanSpace.real_norm_sq_eq]
  unfold time
  ring

theorem continuumLorentz_bilinear (A : ProperLorentz) (x y : Spacetime) :
    inner ℝ (A.val.val x) (continuumParity (A.val.val y)) =
      inner ℝ x (continuumParity y) := by
  have hp (u v : Spacetime) : minkowskiSquare (u+v) =
      minkowskiSquare u + minkowskiSquare v + 2 * inner ℝ u (continuumParity v) := by
    simp only [← continuumParity_quadratic, map_add, inner_add_left, inner_add_right]
    rw [continuumParity_inner_comm v u]
    ring
  have h := hp (A.val.val x) (A.val.val y)
  rw [← map_add, A.property.2.1, A.property.2.1, A.property.2.1] at h
  linarith only [h, hp x y]

/-- Multiplying by the inverse unit on either side is the identity as a
map, with no matrix-coordinate identification needed. -/
theorem continuumLorentz_inverse_apply (A : ProperLorentz) (x : Spacetime) :
    A.val.val (A.val.inv x) = x ∧ A.val.inv (A.val.val x) = x := by
  have h₁ := congrArg (fun u : (Spacetime →L[ℝ] Spacetime)ˣ => u.val x)
    (mul_inv_cancel A.val)
  have h₂ := congrArg (fun u : (Spacetime →L[ℝ] Spacetime)ˣ => u.val x)
    (inv_mul_cancel A.val)
  exact ⟨h₁,h₂⟩

def continuumLorentzInverse (A : ProperLorentz) : ProperLorentz := by
  refine ⟨A.val⁻¹, ?_, ?_, ?_⟩
  · have he : A.val.val.toLinearMap * A.val.inv.toLinearMap = 1 := by
      apply LinearMap.ext
      intro x
      exact (continuumLorentz_inverse_apply A x).1
    have hd : LinearMap.det (A.val.val.toLinearMap * A.val.inv.toLinearMap) =
        LinearMap.det (1 : Spacetime →ₗ[ℝ] Spacetime) :=
      congrArg (fun f : Spacetime →ₗ[ℝ] Spacetime => LinearMap.det f) he
    simp only [map_mul, map_one, A.property.1, one_mul] at hd
    exact hd
  · intro x
    have h := A.property.2.1 (A.val.inv x)
    rw [(continuumLorentz_inverse_apply A x).1] at h
    exact h.symm
  · intro x
    have h := A.property.2.2 (A.val.inv x)
    rw [(continuumLorentz_inverse_apply A x).1] at h
    exact h.symm

def continuumParityUnit : (Spacetime →L[ℝ] Spacetime)ˣ :=
  ⟨continuumParity, continuumParity,
    ContinuousLinearMap.ext fun x => continuumParity_involution x,
    ContinuousLinearMap.ext fun x => continuumParity_involution x⟩

/-- In the EUCLIDEAN Fourier pairing the adjoint is spatial parity
conjugation of the inverse Lorentz map. -/
theorem continuumLorentz_adjoint_apply (A : ProperLorentz) (y : Spacetime) :
    A.val.val.adjoint y = continuumParity (A.val.inv (continuumParity y)) := by
  apply ext_inner_left ℝ
  intro x
  calc
    inner ℝ x (A.val.val.adjoint y) = inner ℝ (A.val.val x) y :=
      A.val.val.adjoint_inner_right x y
    _ = inner ℝ (A.val.val x) (continuumParity (continuumParity y)) := by
      rw [continuumParity_involution]
    _ = inner ℝ (A.val.val x)
        (continuumParity (A.val.val (A.val.inv (continuumParity y)))) := by
      rw [(continuumLorentz_inverse_apply A (continuumParity y)).1]
    _ = inner ℝ x (continuumParity (A.val.inv (continuumParity y))) :=
      continuumLorentz_bilinear A x (A.val.inv (continuumParity y))

/-- Adjoint closure of the EXACT public proper, time-oriented Lorentz
type. Parity by itself need not have determinant one. Its determinant
cancels because it appears twice and squares to the identity. -/
def continuumLorentzAdjoint (A : ProperLorentz) : ProperLorentz := by
  let B := continuumLorentzInverse A
  refine ⟨continuumParityUnit * B.val * continuumParityUnit, ?_, ?_, ?_⟩
  · change LinearMap.det
      (continuumParity.toLinearMap * B.val.val.toLinearMap * continuumParity.toLinearMap) = 1
    rw [map_mul, map_mul, B.property.1, mul_one]
    have h : continuumParity.toLinearMap * continuumParity.toLinearMap = 1 := by
      apply LinearMap.ext
      intro x
      exact continuumParity_involution x
    rw [← map_mul, h, map_one]
  · intro x
    change minkowskiSquare (continuumParity (B.val.val (continuumParity x))) = minkowskiSquare x
    rw [continuumParity_square, B.property.2.1, continuumParity_square]
  · intro x
    change continuumParity (B.val.val (continuumParity x)) ∈ forwardCone ↔ x ∈ forwardCone
    rw [continuumParity_cone, B.property.2.2, continuumParity_cone]

theorem continuumLorentzAdjoint_apply (A : ProperLorentz) (x : Spacetime) :
    (continuumLorentzAdjoint A).val.val x = A.val.val.adjoint x := by
  change continuumParity (A.val.inv (continuumParity x)) = _
  exact (continuumLorentz_adjoint_apply A x).symm

/-! ## Actual Wightman joint spectral covariance -/

def continuumPureLorentz {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (A : ProperLorentz) : W.poincare.Symmetry :=
  W.poincare.coordinates.symm (A,0)

theorem continuumPureLorentz_coordinates {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (A : ProperLorentz) :
    W.poincare.coordinates (continuumPureLorentz W A) = (A,0) :=
  W.poincare.coordinates.apply_symm_apply _

/-- The public affine productCoordinates forces the exact intertwining
relation between pure translations and pure Lorentz actions. -/
theorem continuumPureLorentz_intertwining {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (A : ProperLorentz) (x : Spacetime) (v : H.carrier) :
    W.poincare.onStates (continuumPureLorentz W A) (W.translations.operator x v) =
    W.translations.operator (A.val.val x)
      (W.poincare.onStates (continuumPureLorentz W A) v) := by
  let P := W.poincare
  let g := continuumPureLorentz W A
  have hg : P.coordinates g = (A,0) := continuumPureLorentz_coordinates W A
  have he : g * P.pureTranslation x = P.pureTranslation (A.val.val x) * g := by
    apply P.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(P.productCoordinates g (P.pureTranslation x)).1,
        (P.productCoordinates (P.pureTranslation (A.val.val x)) g).1,
        hg, (P.translationCoordinates x).1, (P.translationCoordinates (A.val.val x)).1]
      simp
    · rw [(P.productCoordinates g (P.pureTranslation x)).2,
        (P.productCoordinates (P.pureTranslation (A.val.val x)) g).2,
        hg, (P.translationCoordinates x).2, (P.translationCoordinates (A.val.val x)).2,
        (P.translationCoordinates (A.val.val x)).1]
      simp
  have h := congrArg (fun s : P.Symmetry => P.onStates s v) he
  simp only [P.composition, ContinuousLinearMap.comp_apply] at h
  change W.poincare.onStates g (W.poincare.onStates
      (W.poincare.pureTranslation x) v) =
    W.poincare.onStates (W.poincare.pureTranslation (A.val.val x))
      (W.poincare.onStates g v) at h
  simpa only [W.translationCompatibility] using h

theorem continuumPureLorentz_surjective {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (A : ProperLorentz) :
    Function.Surjective (W.poincare.onStates (continuumPureLorentz W A)) := by
  let P := W.poincare
  let g := continuumPureLorentz W A
  let h := continuumPureLorentz W (continuumLorentzInverse A)
  have hg : P.coordinates g = (A,0) := continuumPureLorentz_coordinates W A
  have hh : P.coordinates h = (continuumLorentzInverse A,0) :=
    continuumPureLorentz_coordinates W (continuumLorentzInverse A)
  have he : g*h = 1 := by
    apply P.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(P.productCoordinates g h).1, hg, hh, P.identityCoordinates.1]
      change A.val * A.val⁻¹ = 1
      exact mul_inv_cancel _
    · rw [(P.productCoordinates g h).2, hg, hh, P.identityCoordinates.2]
      simp
  intro v
  refine ⟨P.onStates h v, ?_⟩
  change P.onStates g (P.onStates h v) = v
  have e := congrArg (fun s : P.Symmetry => P.onStates s v) he
  rw [P.composition, ContinuousLinearMap.comp_apply, P.identity] at e
  exact e

/-- Characteristic functions push forward by the real adjoint. This
uses the actual finite measures bundled in the public PVM. -/
theorem continuumCharFun_map_adjoint (μ : Measure Spacetime)
    (A : Spacetime →L[ℝ] Spacetime) (x : Spacetime) :
    charFun (μ.map A.adjoint) x = charFun μ (A x) := by
  rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [A.adjoint_inner_left]

/-- The exact diagonal measure identity is obtained by Fourier
uniqueness, not posited as a separate spectral covariance axiom. -/
theorem continuumPureLorentz_diagonal_map {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hW : W.W0) (A : ProperLorentz) (v : H.carrier) :
    (W.energyMomentum.diagonal (W.poincare.onStates (continuumPureLorentz W A) v)).map
      A.val.val.adjoint = W.energyMomentum.diagonal v := by
  let g := continuumPureLorentz W A
  let U : H.carrier →ₗᵢ[ℂ] H.carrier :=
    { toLinearMap := (W.poincare.onStates g).toLinearMap
      norm_map' := W.poincare.unitary g }
  apply Measure.ext_of_charFun
  funext x
  rw [continuumCharFun_map_adjoint, hW.spectralRepresentation, hW.spectralRepresentation]
  rw [← continuumPureLorentz_intertwining W A x v]
  exact U.inner_map_map v (W.translations.operator x v)

/-- Covariance of joint spectral null sets under adjoints, using
surjectivity of the state action and the verified PVM-zero criteria. -/
theorem continuumJointNull_adjoint {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hW : W.W0) (A : ProperLorentz)
    (s : Set Spacetime) (hs : MeasurableSet s)
    (hzero : W.energyMomentum.projection s = 0) :
    W.energyMomentum.projection (A.val.val.adjoint ⁻¹' s) = 0 := by
  have hmeas : Measurable (A.val.val.adjoint : Spacetime → Spacetime) :=
    A.val.val.adjoint.continuous.measurable
  apply continuumProjection_zero_of_dense_diagonal_zero W.energyMomentum _
    (hs.preimage hmeas) Set.univ dense_univ
  intro v _
  obtain ⟨w,hw⟩ := continuumPureLorentz_surjective W A v
  have hmap := continuumPureLorentz_diagonal_map W hW A w
  rw [hw] at hmap
  have hμ := continuumDiagonal_zero_of_projection_zero W.energyMomentum s hs hzero w
  rw [← hmap, Measure.map_apply hmeas hs] at hμ
  exact hμ

/-- The full Stage 9 covariance hypothesis is a theorem of W0 together
with the public unitary Poincare structure. -/
theorem continuumJointNullCovariance_of_W0 {H : HilbertSpace} {L : FieldLabels}
    (W : WightmanTheory H L) (hW : W.W0) : ContinuumJointNullCovariance W := by
  intro A s hs hzero
  have he : (continuumLorentzAdjoint A).val.val = A.val.val.adjoint := by
    apply ContinuousLinearMap.ext
    exact continuumLorentzAdjoint_apply A
  have h := continuumJointNull_adjoint W hW (continuumLorentzAdjoint A) s hs hzero
  rw [he, ContinuousLinearMap.adjoint_adjoint] at h
  exact h

/-! ## Countable coverage follows from pointwise proper boosts -/

/-- Only pointwise boost existence is geometric. The countability
requirement already follows from continuity and second countability of
the actual public Spacetime. Empty index sets are handled by extending
the enumeration to all natural numbers using the identity. -/
theorem continuumLowMassBoostCover_of_pointwise (δ : ℝ)
    (h : ∀ p : Spacetime, p ∈ forwardCone → 0 < time p →
      minkowskiSquare p < δ^2 →
      ∃ A : ProperLorentz, 0 < time (A.val.val p) ∧ time (A.val.val p) < δ) :
    ContinuumLowMassBoostCover δ := by
  classical
  let U : ProperLorentz → Set Spacetime :=
    fun A => {p | 0 < time (A.val.val p) ∧ time (A.val.val p) < δ}
  have hopen (A : ProperLorentz) : IsOpen (U A) := by
    have hc : Continuous (fun p : Spacetime => time (A.val.val p)) :=
      continuumTime_continuous.comp A.val.val.continuous
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  obtain ⟨S,hS,hUnion⟩ := TopologicalSpace.isOpen_iUnion_countable U hopen
  haveI : Nonempty ProperLorentz := ⟨⟨1, by simp, by intro p; rfl, by intro p; rfl⟩⟩
  obtain ⟨f,hf⟩ := Set.countable_iff_exists_subset_range.mp hS
  refine ⟨f, ?_⟩
  intro p hp ht hm
  obtain ⟨A,hA⟩ := h p hp ht hm
  have hu : p ∈ ⋃ A, U A := Set.mem_iUnion.mpr ⟨A,hA⟩
  rw [← hUnion] at hu
  obtain ⟨B,hB⟩ := Set.mem_iUnion.mp hu
  obtain ⟨hBS,hBp⟩ := Set.mem_iUnion.mp hB
  obtain ⟨n,hn⟩ := hf hBS
  refine ⟨n, ?_⟩
  change p ∈ U (f n)
  simpa only [hn] using hBp

/-- The reduced main bridge: spectral covariance is proved, not assumed;
only pointwise Lorentz geometry remains on the geometric side. -/
theorem continuumMassGap_of_oneScale_realization_pointwiseBoost
    {g : GaugeGroup} {C : WilsonFamily g}
    (T : Hierarchy C) (order : ℕ → ℕ) (hP : T.Properties order)
    (hH : OneScaleDefectBound C order)
    (hβ : ∃ Nβ : ℕ, ∀ N : ℕ, Nβ ≤ N → ∀ k : ℕ, 0 ≤ C.beta N (order k))
    (hR : ContinuumSpectralRealization T order)
    (hBoost : ∀ δ : ℝ, 0 < δ → ∀ p : Spacetime, p ∈ forwardCone → 0 < time p →
      minkowskiSquare p < δ^2 →
      ∃ A : ProperLorentz, 0 < time (A.val.val p) ∧ time (A.val.val p) < δ) :
    T.HasMassGap :=
  continuumMassGap_of_oneScale_realization T order hP hH hβ hR
    (continuumJointNullCovariance_of_W0 T.theory hP.reconstruction.axioms.w0)
    (fun δ hδ => continuumLowMassBoostCover_of_pointwise δ (hBoost δ hδ))

end YangMills

#print axioms YangMills.continuumParity
#print axioms YangMills.continuumParity_apply
#print axioms YangMills.continuumParity_involution
#print axioms YangMills.continuumParity_time
#print axioms YangMills.continuumParity_spatial
#print axioms YangMills.continuumParity_square
#print axioms YangMills.continuumParity_cone
#print axioms YangMills.continuumParity_inner_comm
#print axioms YangMills.continuumParity_quadratic
#print axioms YangMills.continuumLorentz_bilinear
#print axioms YangMills.continuumLorentz_inverse_apply
#print axioms YangMills.continuumLorentzInverse
#print axioms YangMills.continuumParityUnit
#print axioms YangMills.continuumLorentz_adjoint_apply
#print axioms YangMills.continuumLorentzAdjoint
#print axioms YangMills.continuumLorentzAdjoint_apply
#print axioms YangMills.continuumPureLorentz
#print axioms YangMills.continuumPureLorentz_coordinates
#print axioms YangMills.continuumPureLorentz_intertwining
#print axioms YangMills.continuumPureLorentz_surjective
#print axioms YangMills.continuumCharFun_map_adjoint
#print axioms YangMills.continuumPureLorentz_diagonal_map
#print axioms YangMills.continuumJointNull_adjoint
#print axioms YangMills.continuumJointNullCovariance_of_W0
#print axioms YangMills.continuumLowMassBoostCover_of_pointwise
#print axioms YangMills.continuumMassGap_of_oneScale_realization_pointwiseBoost
