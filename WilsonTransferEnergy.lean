import WilsonTransferKernel
import WilsonTransferAction

/-!
# Stage 8.3: exact kernel-energy correspondence and periodic raw product

COMPILATION CANDIDATE. Extends the verified Stage 8.2 modules without
altering their definitions. No assumptions about beta, Haar disintegration,
operator positivity, trace class, a gap, or a continuum limit are added.

The two plaquette index classes are reindexed bijectively. The periodic
time shift then proves that splitting magnetic energy in half does not
change the total action.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open scoped BigOperators Matrix.Norms.Frobenius

/-- Both directions of a magnetic plaquette are spatial. -/
def transferSpatialDirectionEmbed (d : TransferSpatialDirections) : Directions :=
  ⟨(d.val.1.castSucc, d.val.2.castSucc), by
    exact d.property⟩

/-- The temporal plaquette is ordered (spatial direction, time). -/
def transferTemporalDirectionEmbed (i : SpaceAxis) : Directions :=
  ⟨(i.castSucc, timeAxis), by
    change i.val < 3
    exact i.isLt⟩

private theorem transferCastSucc_inj :
    Function.Injective (fun i : SpaceAxis => i.castSucc) := by
  intro i j h
  apply Fin.ext
  exact congrArg (fun q : Axis => q.val) h

/-- An axis other than the final axis is the embedding of a spatial axis. -/
private theorem transferAxis_exists_spatial (a : Axis) (h : a ≠ timeAxis) :
    ∃ i : SpaceAxis, i.castSucc = a := by
  revert h
  refine Fin.lastCases ?_ ?_ a
  · intro h
    exact False.elim (h rfl)
  · intro i _
    exact ⟨i, rfl⟩

/-- In an ordered plaquette pair the first axis cannot be the final axis. -/
private theorem transferDirection_first_ne_time (d : Directions) :
    d.val.1 ≠ timeAxis := by
  intro h
  have hlt := d.property
  rw [h] at hlt
  change 3 < d.val.2.val at hlt
  have hbound : d.val.2.val < 4 := d.val.2.isLt
  omega

theorem transferSpatialDirectionEmbed_injective :
    Function.Injective transferSpatialDirectionEmbed := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext
  · apply transferCastSucc_inj
    exact congrArg (fun d : Directions => d.val.1) h
  · apply transferCastSucc_inj
    exact congrArg (fun d : Directions => d.val.2) h

theorem transferSpatialDirectionEmbed_surj (d : Directions)
    (hd : d.val.2 ≠ timeAxis) :
    ∃ q : TransferSpatialDirections, transferSpatialDirectionEmbed q = d := by
  obtain ⟨i, hi⟩ := transferAxis_exists_spatial d.val.1
    (transferDirection_first_ne_time d)
  obtain ⟨j, hj⟩ := transferAxis_exists_spatial d.val.2 hd
  have hij : i < j := by
    have hlt : i.castSucc < j.castSucc := by
      rw [hi, hj]
      exact d.property
    exact hlt
  refine ⟨⟨(i, j), hij⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext hi hj

theorem transferTemporalDirectionEmbed_injective :
    Function.Injective transferTemporalDirectionEmbed := by
  intro a b h
  apply transferCastSucc_inj
  exact congrArg (fun d : Directions => d.val.1) h

theorem transferTemporalDirectionEmbed_surj (d : Directions)
    (hd : d.val.2 = timeAxis) :
    ∃ i : SpaceAxis, transferTemporalDirectionEmbed i = d := by
  obtain ⟨i, hi⟩ := transferAxis_exists_spatial d.val.1
    (transferDirection_first_ne_time d)
  refine ⟨i, ?_⟩
  apply Subtype.ext
  exact Prod.ext hi (Eq.symm hd)

/-- General finite reindexing of a filtered four-dimensional plaquette sum.
    The direction map must be injective and onto exactly the chosen class.
    Spatial coordinates at fixed time are bijective by Stage 8.2A. -/
theorem transferSum_slice {ι : Type} [Fintype ι]
    {s : RectangularSides} (t : TransferTimeIndex s)
    (P : Directions → Prop) [DecidablePred P]
    (d : ι → Directions) (hd : Function.Injective d)
    (hm : ∀ i : ι, P (d i)) (hs : ∀ q : Directions, P q → ∃ i : ι, d i = q)
    (f : RectangularSite s × Directions → ℝ) :
    (∑ a : TransferSpatialSite s × ι, f (transferJoinSite t a.1, d a.2)) =
      ∑ p : RectangularSite s × Directions,
        if p.1 timeAxis = t ∧ P p.2 then f p else 0 := by
  classical
  rw [← Finset.sum_filter]
  refine Finset.sum_bij
    (fun (a : TransferSpatialSite s × ι) _ => (transferJoinSite t a.1, d a.2))
    ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, transferJoinSite_time t a.1, hm a.2⟩
  · intro a _ b _ h
    apply Prod.ext
    · have hx : transferJoinSite t a.1 = transferJoinSite t b.1 :=
        congrArg (fun p : RectangularSite s × Directions => p.1) h
      have hx' := congrArg (fun x : RectangularSite s => transferSpaceOf x) hx
      simpa only [transferSpaceOf_join] using hx'
    · exact hd (congrArg (fun p : RectangularSite s × Directions => p.2) h)
  · intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    obtain ⟨q, hq⟩ := hs b.2 hb'.2
    refine ⟨(transferSpaceOf b.1, q), Finset.mem_univ _, ?_⟩
    apply Prod.ext
    · rw [← hb'.1]
      exact transferJoinSite_split b.1
    · exact hq
  · intro a _
    rfl

/-- The magnetic energy in the concrete kernel is precisely the magnetic
    part of the original rectangular action at time t. -/
theorem rectangularMagneticSlice_eq_transfer {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s)
    (t : TransferTimeIndex s) :
    rectangularMagneticSlice U t =
      transferMagneticEnergy (transferSpatialLayers U t) := by
  calc
    rectangularMagneticSlice U t =
        ∑ a : TransferSpatialSite s × TransferSpatialDirections,
          rectangularPlaquetteCost U
            (transferJoinSite t a.1, transferSpatialDirectionEmbed a.2) := by
      exact (transferSum_slice t
        (fun d : Directions => d.val.2 ≠ timeAxis)
        transferSpatialDirectionEmbed transferSpatialDirectionEmbed_injective
        (fun d => Fin.castSucc_ne_last d.val.2)
        transferSpatialDirectionEmbed_surj (rectangularPlaquetteCost U)).symm
    _ = transferMagneticEnergy (transferSpatialLayers U t) := by
      unfold transferMagneticEnergy
      apply Finset.sum_congr rfl
      intro a _
      simp only [rectangularPlaquetteCost, transferSpatialDirectionEmbed,
        transferSpatialPlaquette_matches]

/-- The electric energy in the concrete kernel is precisely the electric
    part of the original rectangular action at time t. -/
theorem rectangularElectricSlice_eq_transfer {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s)
    (t : TransferTimeIndex s) :
    rectangularElectricSlice U t =
      transferElectricEnergy (transferSpatialLayers U t)
        (transferSpatialLayers U (t + 1)) (transferTemporalLayers U t) := by
  calc
    rectangularElectricSlice U t =
        ∑ a : TransferSpatialSite s × SpaceAxis,
          rectangularPlaquetteCost U
            (transferJoinSite t a.1, transferTemporalDirectionEmbed a.2) := by
      exact (transferSum_slice t
        (fun d : Directions => d.val.2 = timeAxis)
        transferTemporalDirectionEmbed transferTemporalDirectionEmbed_injective
        (fun _ => rfl)
        transferTemporalDirectionEmbed_surj (rectangularPlaquetteCost U)).symm
    _ = transferElectricEnergy (transferSpatialLayers U t)
        (transferSpatialLayers U (t + 1)) (transferTemporalLayers U t) := by
      unfold transferElectricEnergy
      apply Finset.sum_congr rfl
      intro a _
      simp only [rectangularPlaquetteCost, transferTemporalDirectionEmbed,
        transferTemporalPlaquette_matches]

/-- Exact action decomposition using the concrete kernel energies. -/
theorem rectangularWilsonEnergy_transferSum {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s) :
    rectangularWilsonEnergy U =
      ∑ t : TransferTimeIndex s,
        (transferMagneticEnergy (transferSpatialLayers U t) +
          transferElectricEnergy (transferSpatialLayers U t)
            (transferSpatialLayers U (t + 1)) (transferTemporalLayers U t)) := by
  rw [rectangularWilsonEnergy_timeSlices]
  apply Finset.sum_congr rfl
  intro t _
  rw [rectangularMagneticSlice_eq_transfer, rectangularElectricSlice_eq_transfer]

/-- Periodic time translation is a bijection even for a one-point time circle. -/
def transferTimeSuccEquiv (s : RectangularSides) :
    TransferTimeIndex s ≃ TransferTimeIndex s where
  toFun t := t + 1
  invFun t := t - 1
  left_inv := by intro t; simp
  right_inv := by intro t; simp

theorem transferTimeSum_succ (s : RectangularSides) (f : TransferTimeIndex s → ℝ) :
    (∑ t : TransferTimeIndex s, f (t + 1)) = ∑ t : TransferTimeIndex s, f t := by
  exact (transferTimeSuccEquiv s).sum_comp f

/-- Symmetric splitting counts every magnetic slice once on a periodic circle. -/
theorem transferSymmetricEnergy_sum (s : RectangularSides)
    (V E : TransferTimeIndex s → ℝ) :
    (∑ t : TransferTimeIndex s, ((V t + V (t + 1)) / 2 + E t)) =
      ∑ t : TransferTimeIndex s, (V t + E t) := by
  simp only [div_eq_mul_inv, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    transferTimeSum_succ]
  ring

/-- One-step energy corresponding to wilsonOneStepRawWeight. -/
def transferOneStepEnergy {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s) (H : TransferTemporalLinks g s) : ℝ :=
  (transferMagneticEnergy A + transferMagneticEnergy B) / 2 +
    transferElectricEnergy A B H

/-- Symmetric one-step energies sum to the actual four-dimensional action. -/
theorem rectangularWilsonEnergy_symmetricTransferSum {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s) :
    rectangularWilsonEnergy U =
      ∑ t : TransferTimeIndex s,
        transferOneStepEnergy (transferSpatialLayers U t)
          (transferSpatialLayers U (t + 1)) (transferTemporalLayers U t) := by
  rw [rectangularWilsonEnergy_transferSum]
  exact (transferSymmetricEnergy_sum s
    (fun t => transferMagneticEnergy (transferSpatialLayers U t))
    (fun t => transferElectricEnergy (transferSpatialLayers U t)
      (transferSpatialLayers U (t + 1)) (transferTemporalLayers U t))).symm

theorem wilsonOneStepRawWeight_eq_energy {g : GaugeGroup}
    {s : RectangularSides} (β : ℝ) (A B : TransferSpatialLinks g s)
    (H : TransferTemporalLinks g s) :
    wilsonOneStepRawWeight β A B H =
      Real.exp (-β * transferOneStepEnergy A B H) := by
  unfold wilsonOneStepRawWeight transferOneStepEnergy
  apply congrArg Real.exp
  ring

/-- The ORIGINAL Wilson Boltzmann factor is the cyclic product of the
    ORIGINAL unintegrated kernel weights (no integration or positivity claim). -/
theorem rectangularBoltzmann_transferProduct {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s) (β : ℝ) :
    Real.exp (-β * rectangularWilsonEnergy U) =
      ∏ t : TransferTimeIndex s,
        wilsonOneStepRawWeight β (transferSpatialLayers U t)
          (transferSpatialLayers U (t + 1)) (transferTemporalLayers U t) := by
  rw [rectangularWilsonEnergy_symmetricTransferSum]
  simp only [wilsonOneStepRawWeight_eq_energy, Finset.mul_sum, Real.exp_sum]

/-- The same periodic raw-product identity in independent layer variables.
    This is the source expression needed for product Haar reindexing. -/
theorem rectangularBoltzmann_transferAssembleProduct {g : GaugeGroup}
    {s : RectangularSides} (β : ℝ)
    (A : TransferTimeIndex s → TransferSpatialLinks g s)
    (H : TransferTimeIndex s → TransferTemporalLinks g s) :
    Real.exp (-β * rectangularWilsonEnergy (transferAssemble A H)) =
      ∏ t : TransferTimeIndex s, wilsonOneStepRawWeight β (A t) (A (t + 1)) (H t) := by
  simpa only [transferSpatialLayers_assemble, transferTemporalLayers_assemble] using
    (rectangularBoltzmann_transferProduct (transferAssemble A H) β)

end YangMills

#check @YangMills.rectangularMagneticSlice_eq_transfer
#check @YangMills.rectangularElectricSlice_eq_transfer
#check @YangMills.rectangularWilsonEnergy_symmetricTransferSum
#check @YangMills.rectangularBoltzmann_transferProduct
#check @YangMills.rectangularBoltzmann_transferAssembleProduct
#print axioms YangMills.transferSpatialDirectionEmbed_injective
#print axioms YangMills.transferSpatialDirectionEmbed_surj
#print axioms YangMills.transferTemporalDirectionEmbed_injective
#print axioms YangMills.transferTemporalDirectionEmbed_surj
#print axioms YangMills.transferSum_slice
#print axioms YangMills.rectangularMagneticSlice_eq_transfer
#print axioms YangMills.rectangularElectricSlice_eq_transfer
#print axioms YangMills.rectangularWilsonEnergy_transferSum
#print axioms YangMills.transferTimeSum_succ
#print axioms YangMills.transferSymmetricEnergy_sum
#print axioms YangMills.rectangularWilsonEnergy_symmetricTransferSum
#print axioms YangMills.wilsonOneStepRawWeight_eq_energy
#print axioms YangMills.rectangularBoltzmann_transferProduct
#print axioms YangMills.rectangularBoltzmann_transferAssembleProduct
