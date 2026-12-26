import WilsonTransferTemporalDoubling

/-!
# Stage 8.7E — Exact axis permutation invariance of the Wilson partition function

COMPILATION CANDIDATE. The upstream temporal doubling checkpoint passed
295 axiom audits at commit 1691ae3544505b64322e7d656a711ab220698f2e.

All four axes may be permuted, including time. The side lengths follow
the permutation, link variables are reindexed bijectively, and the real
trace of a reversed plaquette is unchanged. The product Haar measure is
preserved. No spatial doubling or small-defect claim is assumed here.
The coupling and the Wilson family are unchanged throughout.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius

/-! ## Exact coordinate and link permutations -/

/-- The new axis i has the length of the old axis e i. -/
def axisPermutedSides (s : RectangularSides) (e : Equiv.Perm Axis) :
    RectangularSides := fun i => s (e i)

/-- Dependent coordinate permutation: no change in the cyclic coordinate type. -/
def axisPermutationSiteEquiv (s : RectangularSides) (e : Equiv.Perm Axis) :
    RectangularSite s ≃ RectangularSite (axisPermutedSides s e) :=
  (Equiv.piCongrLeft (fun i : Axis => ZMod (s i).val) e).symm

@[simp] theorem axisPermutationSiteEquiv_apply (s : RectangularSides)
    (e : Equiv.Perm Axis) (x : RectangularSite s) (i : Axis) :
    axisPermutationSiteEquiv s e x i = x (e i) := rfl

/-- Permuting a positively oriented step gives a positively oriented step
along the corresponding new axis. -/
theorem axisPermutationSiteEquiv_step (s : RectangularSides)
    (e : Equiv.Perm Axis) (x : RectangularSite s) (i : Axis) :
    axisPermutationSiteEquiv s e (x + Pi.single (e i) 1) =
      axisPermutationSiteEquiv s e x + Pi.single i 1 := by
  funext j
  simp only [axisPermutationSiteEquiv_apply, Pi.add_apply]
  by_cases h : j = i
  · subst j
    simp <;> with_unfolding_all rfl
  · have h' : e j ≠ e i := fun hh => h (e.injective hh)
    have h'' : i ≠ j := Ne.symm h
    have h''' : e i ≠ e j := Ne.symm h'
    simp [Pi.single_apply, h, h', h'', h''']

/-- Old link indices map to new link indices. -/
def axisPermutationLinkEquiv (s : RectangularSides) (e : Equiv.Perm Axis) :
    (RectangularSite s × Axis) ≃ (RectangularSite (axisPermutedSides s e) × Axis) :=
  (axisPermutationSiteEquiv s e).prodCongr e.symm

/-- The induced measurable equivalence of all link configurations. -/
def axisPermutationConfigurationEquiv (g : GaugeGroup) (s : RectangularSides)
    (e : Equiv.Perm Axis) :
    RectangularConfiguration g s ≃ᵐ RectangularConfiguration g (axisPermutedSides s e) :=
  MeasurableEquiv.piCongrLeft
    (fun _ : RectangularSite (axisPermutedSides s e) × Axis => g.image)
    (axisPermutationLinkEquiv s e)

@[simp] theorem axisPermutationConfigurationEquiv_at {g : GaugeGroup}
    (s : RectangularSides) (e : Equiv.Perm Axis)
    (U : RectangularConfiguration g s) (x : RectangularSite s) (i : Axis) :
    axisPermutationConfigurationEquiv g s e U (axisPermutationSiteEquiv s e x, i) =
      U (x, e i) := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply (axisPermutationLinkEquiv s e)
    (β := fun _ : RectangularSite (axisPermutedSides s e) × Axis => g.image)
    U (x, e i)
  change axisPermutationConfigurationEquiv g s e U
    (axisPermutationSiteEquiv s e x, e.symm (e i)) = U (x, e i) at h
  simpa only [Equiv.symm_apply_apply] using h

/-- The ordered plaquette word itself is transported by the permutation. -/
theorem rectangularPlaquette_axisPermute {g : GaugeGroup} (s : RectangularSides)
    (e : Equiv.Perm Axis) (U : RectangularConfiguration g s)
    (x : RectangularSite s) (i j : Axis) :
    rectangularPlaquette (axisPermutationConfigurationEquiv g s e U)
      (axisPermutationSiteEquiv s e x) i j =
    rectangularPlaquette U x (e i) (e j) := by
  unfold rectangularPlaquette
  rw [← axisPermutationSiteEquiv_step s e x i,
    ← axisPermutationSiteEquiv_step s e x j]
  simp only [axisPermutationConfigurationEquiv_at]

/-! ## The oriented-pair convention and reversal of plaquettes -/

/-- Swapping the two plaquette directions reverses the based loop. -/
theorem rectangularPlaquette_axisSwap {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (x : RectangularSite s) (i j : Axis) :
    rectangularPlaquette U x j i = (rectangularPlaquette U x i j)⁻¹ := by
  unfold rectangularPlaquette
  simp only [mul_inv_rev, inv_inv, mul_assoc]

private theorem axisPermutationTrace_inv {g : GaugeGroup} (u : g.image) :
    (u⁻¹).val.val.trace.re = u.val.val.trace.re := by
  change (Matrix.trace (Matrix.conjTranspose u.val.val)).re = u.val.val.trace.re
  rw [Matrix.trace_conjTranspose] <;> rfl

/-- One actual Wilson plaquette energy term; this is exactly the summand
used by rectangularWilsonEnergy, without changing its normalization. -/
def rectangularAxisPairEnergy {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (x : RectangularSite s) (i j : Axis) : ℝ :=
  1 - ((rectangularPlaquette U x i j).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

theorem rectangularAxisPairEnergy_swap {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (x : RectangularSite s) (i j : Axis) :
    rectangularAxisPairEnergy U x j i = rectangularAxisPairEnergy U x i j := by
  unfold rectangularAxisPairEnergy
  rw [rectangularPlaquette_axisSwap, axisPermutationTrace_inv]

theorem rectangularAxisPairEnergy_axisPermute {g : GaugeGroup} (s : RectangularSides)
    (e : Equiv.Perm Axis) (U : RectangularConfiguration g s)
    (x : RectangularSite s) (i j : Axis) :
    rectangularAxisPairEnergy (axisPermutationConfigurationEquiv g s e U)
      (axisPermutationSiteEquiv s e x) i j =
    rectangularAxisPairEnergy U x (e i) (e j) := by
  simp only [rectangularAxisPairEnergy, rectangularPlaquette_axisPermute]

/-- Transport an increasing direction pair, restoring increasing order
if the axis permutation reverses it. -/
def axisPermutationDirectionMap (e : Equiv.Perm Axis) (d : Directions) : Directions :=
  if h : e d.val.1 < e d.val.2 then ⟨(e d.val.1, e d.val.2), h⟩ else
    ⟨(e d.val.2, e d.val.1), lt_of_le_of_ne (le_of_not_gt h)
      (fun heq => (ne_of_lt d.property) (e.injective heq.symm))⟩

theorem axisPermutationDirectionMap_inverse (e : Equiv.Perm Axis) (d : Directions) :
    axisPermutationDirectionMap e.symm (axisPermutationDirectionMap e d) = d := by
  rcases d with ⟨⟨i,j⟩, hij⟩
  change i < j at hij
  by_cases h : e i < e j
  · simp [axisPermutationDirectionMap, h, hij]
  · have hji : ¬ j < i := not_lt_of_ge hij.le
    simp [axisPermutationDirectionMap, h, hij, hji]

/-- The six increasing axis pairs are permuted bijectively, not counted twice. -/
def axisPermutationDirectionEquiv (e : Equiv.Perm Axis) : Directions ≃ Directions where
  toFun := axisPermutationDirectionMap e
  invFun := axisPermutationDirectionMap e.symm
  left_inv := axisPermutationDirectionMap_inverse e
  right_inv := by
    intro d
    simpa only [Equiv.symm_symm] using axisPermutationDirectionMap_inverse e.symm d

theorem rectangularAxisPairEnergy_sortedPermute {g : GaugeGroup}
    (s : RectangularSides) (e : Equiv.Perm Axis)
    (U : RectangularConfiguration g s) (x : RectangularSite s) (d : Directions) :
    rectangularAxisPairEnergy (axisPermutationConfigurationEquiv g s e U)
      (axisPermutationSiteEquiv s e x) d.val.1 d.val.2 =
    rectangularAxisPairEnergy U x (axisPermutationDirectionEquiv e d).val.1
      (axisPermutationDirectionEquiv e d).val.2 := by
  rw [rectangularAxisPairEnergy_axisPermute]
  change rectangularAxisPairEnergy U x (e d.val.1) (e d.val.2) =
    rectangularAxisPairEnergy U x (axisPermutationDirectionMap e d).val.1
      (axisPermutationDirectionMap e d).val.2
  by_cases h : e d.val.1 < e d.val.2
  · simp [axisPermutationDirectionMap, h]
  · simpa [axisPermutationDirectionMap, h] using
      (rectangularAxisPairEnergy_swap U x (e d.val.1) (e d.val.2)).symm

/-! ## Exact Wilson action and Haar product invariance -/

theorem rectangularWilsonEnergy_axisPermute {g : GaugeGroup} (s : RectangularSides)
    (e : Equiv.Perm Axis) (U : RectangularConfiguration g s) :
    rectangularWilsonEnergy (axisPermutationConfigurationEquiv g s e U) =
      rectangularWilsonEnergy U := by
  classical
  let E : (RectangularSite (axisPermutedSides s e) × Directions) ≃
      (RectangularSite s × Directions) :=
    (axisPermutationSiteEquiv s e).symm.prodCongr (axisPermutationDirectionEquiv e)
  let f : RectangularSite s × Directions → ℝ :=
    fun q => rectangularAxisPairEnergy U q.1 q.2.val.1 q.2.val.2
  change (∑ q : RectangularSite (axisPermutedSides s e) × Directions,
    rectangularAxisPairEnergy (axisPermutationConfigurationEquiv g s e U)
      q.1 q.2.val.1 q.2.val.2) = ∑ q : RectangularSite s × Directions, f q
  calc
    _ = ∑ q : RectangularSite (axisPermutedSides s e) × Directions, f (E q) := by
      apply Finset.sum_congr rfl
      rintro ⟨y,d⟩ _
      obtain ⟨x,rfl⟩ := (axisPermutationSiteEquiv s e).surjective y
      change rectangularAxisPairEnergy (axisPermutationConfigurationEquiv g s e U)
        (axisPermutationSiteEquiv s e x) d.val.1 d.val.2 =
        rectangularAxisPairEnergy U
          ((axisPermutationSiteEquiv s e).symm (axisPermutationSiteEquiv s e x))
          (axisPermutationDirectionEquiv e d).val.1 (axisPermutationDirectionEquiv e d).val.2
      rw [Equiv.symm_apply_apply]
      exact rectangularAxisPairEnergy_sortedPermute s e U x d
    _ = _ := E.sum_comp f

/-- The normalized product Haar measure, not merely its total mass,
is preserved by the full link-coordinate reindexing. -/
theorem axisPermutationConfiguration_measurePreserving {g : GaugeGroup}
    (C : WilsonFamily g) (s : RectangularSides) (e : Equiv.Perm Axis) :
    MeasurePreserving (axisPermutationConfigurationEquiv g s e)
      (Measure.pi (fun _ : RectangularSite s × Axis => C.haar))
      (Measure.pi (fun _ : RectangularSite (axisPermutedSides s e) × Axis => C.haar)) := by
  classical
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : IsFiniteMeasure C.haar := inferInstance
  letI : SigmaFinite C.haar := IsFiniteMeasure.toSigmaFinite C.haar
  exact measurePreserving_piCongrLeft
    (fun _ : RectangularSite (axisPermutedSides s e) × Axis => C.haar)
    (axisPermutationLinkEquiv s e)

/-- Exact partition-function invariance at any coupling, including the
nonnegative couplings used by the temporal doubling argument. -/
theorem rectangularWilsonPartition_axisPermute {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (e : Equiv.Perm Axis) :
    rectangularWilsonPartition C N p (axisPermutedSides s e) =
      rectangularWilsonPartition C N p s := by
  classical
  let f : RectangularConfiguration g (axisPermutedSides s e) → ℝ :=
    fun U => Real.exp (-(C.beta N p) * rectangularWilsonEnergy U)
  have h := axisPermutationConfiguration_measurePreserving C s e
  unfold rectangularWilsonPartition
  calc
    _ = ∫ U : RectangularConfiguration g s,
        f (axisPermutationConfigurationEquiv g s e U)
        ∂(Measure.pi (fun _ : RectangularSite s × Axis => C.haar)) :=
      (h.integral_comp' f).symm
    _ = _ := by simp only [f, rectangularWilsonEnergy_axisPermute]

end YangMills

#print axioms YangMills.axisPermutedSides
#print axioms YangMills.axisPermutationSiteEquiv
#print axioms YangMills.axisPermutationSiteEquiv_apply
#print axioms YangMills.axisPermutationSiteEquiv_step
#print axioms YangMills.axisPermutationLinkEquiv
#print axioms YangMills.axisPermutationConfigurationEquiv
#print axioms YangMills.axisPermutationConfigurationEquiv_at
#print axioms YangMills.rectangularPlaquette_axisPermute
#print axioms YangMills.rectangularPlaquette_axisSwap
#print axioms YangMills.rectangularAxisPairEnergy
#print axioms YangMills.rectangularAxisPairEnergy_swap
#print axioms YangMills.rectangularAxisPairEnergy_axisPermute
#print axioms YangMills.axisPermutationDirectionMap
#print axioms YangMills.axisPermutationDirectionMap_inverse
#print axioms YangMills.axisPermutationDirectionEquiv
#print axioms YangMills.rectangularAxisPairEnergy_sortedPermute
#print axioms YangMills.rectangularWilsonEnergy_axisPermute
#print axioms YangMills.axisPermutationConfiguration_measurePreserving
#print axioms YangMills.rectangularWilsonPartition_axisPermute
