import WilsonTransferSlices

/-!
# Stage 8.2C: time-slice locality of the original rectangular Wilson action

COMPILATION CANDIDATE. The decomposition works without transfer-operator
positivity, a trace formula, or any assumption on bare beta.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open scoped BigOperators Matrix.Norms.Frobenius

/-- The same plaquette cost already used by `rectangularWilsonEnergy`. -/
def rectangularPlaquetteCost {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s)
    (p : RectangularSite s × Directions) : ℝ :=
  1 - ((rectangularPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
      ((g.n + 1 : ℕ) : ℝ)

/-- Magnetic plaquettes based at time t (both directions spatial). -/
def rectangularMagneticSlice {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (t : TransferTimeIndex s) : ℝ :=
  ∑ p : RectangularSite s × Directions,
    if p.1 timeAxis = t ∧ p.2.val.2 ≠ timeAxis
    then rectangularPlaquetteCost U p else 0

/-- Electric plaquettes based at time t (second direction is time). -/
def rectangularElectricSlice {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (t : TransferTimeIndex s) : ℝ :=
  ∑ p : RectangularSite s × Directions,
    if p.1 timeAxis = t ∧ p.2.val.2 = timeAxis
    then rectangularPlaquetteCost U p else 0

/-- Exact time decomposition of the rectangular Wilson energy. -/
theorem rectangularWilsonEnergy_timeSlices {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) :
    rectangularWilsonEnergy U =
      ∑ t : TransferTimeIndex s,
        (rectangularMagneticSlice U t + rectangularElectricSlice U t) := by
  classical
  have hsplit (t : TransferTimeIndex s) :
      rectangularMagneticSlice U t + rectangularElectricSlice U t =
        ∑ p : RectangularSite s × Directions,
          if p.1 timeAxis = t then rectangularPlaquetteCost U p else 0 := by
    unfold rectangularMagneticSlice rectangularElectricSlice
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    by_cases ht : p.1 timeAxis = t
    · by_cases hd : p.2.val.2 = timeAxis
      · simp [ht, hd]
      · simp [ht, hd]
    · simp [ht]
  calc
    rectangularWilsonEnergy U =
        ∑ p : RectangularSite s × Directions, rectangularPlaquetteCost U p := rfl
    _ = ∑ t : TransferTimeIndex s,
        ∑ p : RectangularSite s × Directions,
          if p.1 timeAxis = t then rectangularPlaquetteCost U p else 0 := by
      have hsum :
          (∑ t : TransferTimeIndex s,
            ∑ p : RectangularSite s × Directions,
              if p.1 timeAxis = t then rectangularPlaquetteCost U p else 0) =
            ∑ p : RectangularSite s × Directions, rectangularPlaquetteCost U p := by
        rw [Finset.sum_comm]
        simp
      exact hsum.symm
    _ = ∑ t : TransferTimeIndex s,
        (rectangularMagneticSlice U t + rectangularElectricSlice U t) := by
      apply Finset.sum_congr rfl
      intro t _
      exact (hsplit t).symm

/-- Exact one-step Boltzmann weight before integrating temporal links. -/
def rectangularSliceWeight {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (β : ℝ)
    (t : TransferTimeIndex s) : ℝ :=
  Real.exp (-β * (rectangularMagneticSlice U t + rectangularElectricSlice U t))

/-- Factorization of the original Wilson Boltzmann weight into adjacent-time
    slice weights. Not yet a Hilbert-space transfer operator statement. -/
theorem rectangularBoltzmann_timeProduct {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (β : ℝ) :
    Real.exp (-β * rectangularWilsonEnergy U) =
      ∏ t : TransferTimeIndex s, rectangularSliceWeight U β t := by
  rw [rectangularWilsonEnergy_timeSlices]
  simp only [rectangularSliceWeight, Finset.mul_sum, Real.exp_sum]

/-- Exact, gauge-independent adjacency premise for all links of one time layer. -/
def rectangularLayerAgreement {g : GaugeGroup} {s : RectangularSides}
    (U V : RectangularConfiguration g s) (t : TransferTimeIndex s) : Prop :=
  ∀ (x : RectangularSite s) (i : Axis), x timeAxis = t → U (x, i) = V (x, i)

/-- Moving one lattice step changes time by either zero or one. -/
theorem rectangularStep_time {s : RectangularSides}
    (x : RectangularSite s) (i : Axis) :
    (x + Pi.single i 1 : RectangularSite s) timeAxis = x timeAxis ∨
      (x + Pi.single i 1 : RectangularSite s) timeAxis = x timeAxis + 1 := by
  by_cases h : i = timeAxis
  · subst i
    right
    simp only [Pi.add_apply, Pi.single_eq_same]
  · left
    have h' : timeAxis ≠ i := fun hi => h (Eq.symm hi)
    simp only [Pi.add_apply, Pi.single_eq_of_ne h', add_zero]

/-- Every plaquette based at time t depends only on links on time layers
    t and t+1 (addition is periodic). This is the finite-range Markov fact. -/
theorem rectangularPlaquette_local {g : GaugeGroup} {s : RectangularSides}
    (U V : RectangularConfiguration g s) (t : TransferTimeIndex s)
    (h0 : rectangularLayerAgreement U V t)
    (h1 : rectangularLayerAgreement U V (t + 1))
    (x : RectangularSite s) (i j : Axis) (hx : x timeAxis = t) :
    rectangularPlaquette U x i j = rectangularPlaquette V x i j := by
  have hxi : U (x + Pi.single i 1, j) = V (x + Pi.single i 1, j) := by
    rcases rectangularStep_time x i with h | h
    · exact h0 _ _ (h.trans hx)
    · exact h1 _ _ (h.trans (congrArg (fun v => v + 1) hx))
  have hxj : U (x + Pi.single j 1, i) = V (x + Pi.single j 1, i) := by
    rcases rectangularStep_time x j with h | h
    · exact h0 _ _ (h.trans hx)
    · exact h1 _ _ (h.trans (congrArg (fun v => v + 1) hx))
  unfold rectangularPlaquette
  rw [h0 x i hx, hxi, hxj, h0 x j hx]

/-- Both kinds of time-slice energy depend only on adjacent link layers. -/
theorem rectangularPlaquetteCost_local {g : GaugeGroup} {s : RectangularSides}
    (U V : RectangularConfiguration g s) (t : TransferTimeIndex s)
    (h0 : rectangularLayerAgreement U V t)
    (h1 : rectangularLayerAgreement U V (t + 1))
    (p : RectangularSite s × Directions)
    (hp : p.1 timeAxis = t) :
    rectangularPlaquetteCost U p = rectangularPlaquetteCost V p := by
  unfold rectangularPlaquetteCost
  rw [rectangularPlaquette_local U V t h0 h1 p.1 p.2.val.1 p.2.val.2 hp]

theorem rectangularMagneticSlice_local {g : GaugeGroup} {s : RectangularSides}
    (U V : RectangularConfiguration g s) (t : TransferTimeIndex s)
    (h0 : rectangularLayerAgreement U V t)
    (h1 : rectangularLayerAgreement U V (t + 1)) :
    rectangularMagneticSlice U t = rectangularMagneticSlice V t := by
  unfold rectangularMagneticSlice
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 timeAxis = t ∧ p.2.val.2 ≠ timeAxis
  · simp only [if_pos hp]
    exact rectangularPlaquetteCost_local U V t h0 h1 p hp.1
  · simp [hp]

theorem rectangularElectricSlice_local {g : GaugeGroup} {s : RectangularSides}
    (U V : RectangularConfiguration g s) (t : TransferTimeIndex s)
    (h0 : rectangularLayerAgreement U V t)
    (h1 : rectangularLayerAgreement U V (t + 1)) :
    rectangularElectricSlice U t = rectangularElectricSlice V t := by
  unfold rectangularElectricSlice
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 timeAxis = t ∧ p.2.val.2 = timeAxis
  · simp only [if_pos hp]
    exact rectangularPlaquetteCost_local U V t h0 h1 p hp.1
  · simp [hp]

end YangMills

#check @YangMills.rectangularWilsonEnergy_timeSlices
#check @YangMills.rectangularBoltzmann_timeProduct
#check @YangMills.rectangularPlaquette_local
#print axioms YangMills.rectangularWilsonEnergy_timeSlices
#print axioms YangMills.rectangularBoltzmann_timeProduct
#print axioms YangMills.rectangularStep_time
#print axioms YangMills.rectangularPlaquette_local
#print axioms YangMills.rectangularPlaquetteCost_local
#print axioms YangMills.rectangularMagneticSlice_local
#print axioms YangMills.rectangularElectricSlice_local
