import WilsonTransferSlices

/-!
# Stage 8.2B: the actual Wilson one-step integral kernel (candidate)

The spatial and temporal plaquette formulas below use the orientation of
`PublicWilson.plaquette` with timeAxis = 3. No axial/temporal gauge fixing.
The temporal links are Haar-integrated in the one-step kernel.

IMPORTANT: This file DEFINES a kernel, but does not prove that it is a
positive/self-adjoint operator or that its periodic power trace equals the
rectangular partition function. Those are separate mathematical obligations.
The current `WilsonFamily.beta` is an arbitrary real number; operator
positivity will require an explicit suitable coupling assumption.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius

/-- The three spatial plaquette orientations. -/
abbrev TransferSpatialDirections :=
  {q : SpaceAxis × SpaceAxis // q.1 < q.2}

/-- A spatial plaquette entirely inside one time slice. -/
def transferSpatialPlaquette {g : GaugeGroup} {s : RectangularSides}
    (A : TransferSpatialLinks g s)
    (x : TransferSpatialSite s) (i j : SpaceAxis) : g.image :=
  A (x, i) * (A (x + Pi.single i 1, j) *
    ((A (x + Pi.single j 1, i))⁻¹ * (A (x, j))⁻¹))

/-- A temporal plaquette connecting slice A to slice B.
    Time is the LAST coordinate, so the original Wilson ordering is (i,3). -/
def transferTemporalPlaquette {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s)
    (H : TransferTemporalLinks g s)
    (x : TransferSpatialSite s) (i : SpaceAxis) : g.image :=
  A (x, i) * (H (x + Pi.single i 1) *
    ((B (x, i))⁻¹ * (H x)⁻¹))

/-- The spatial plaquette is exactly the original rectangular plaquette
    restricted to one spatial time-slice. -/
theorem transferSpatialPlaquette_matches {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s)
    (t : TransferTimeIndex s) (x : TransferSpatialSite s)
    (i j : SpaceAxis) :
    transferSpatialPlaquette (transferSpatialLayers U t) x i j =
      rectangularPlaquette U (transferJoinSite t x) i.castSucc j.castSucc := by
  simp [transferSpatialPlaquette, rectangularPlaquette,
    transferSpatialLayers, transferJoinSite_spatialStep]

/-- With public timeAxis = 3, the electric plaquette is exactly the
    original plaquette in the (spatial, time) orientation. -/
theorem transferTemporalPlaquette_matches {g : GaugeGroup}
    {s : RectangularSides} (U : RectangularConfiguration g s)
    (t : TransferTimeIndex s) (x : TransferSpatialSite s)
    (i : SpaceAxis) :
    transferTemporalPlaquette
        (transferSpatialLayers U t)
        (transferSpatialLayers U (t + 1))
        (transferTemporalLayers U t) x i =
      rectangularPlaquette U (transferJoinSite t x) i.castSucc timeAxis := by
  simp [transferTemporalPlaquette, rectangularPlaquette,
    transferSpatialLayers, transferTemporalLayers,
    transferJoinSite_spatialStep, transferJoinSite_timeStep]

/-- The Wilson action of the three spatial plaquette orientations on one slice. -/
def transferMagneticEnergy {g : GaugeGroup} {s : RectangularSides}
    (A : TransferSpatialLinks g s) : ℝ :=
  ∑ p : TransferSpatialSite s × TransferSpatialDirections,
    (1 - ((transferSpatialPlaquette A p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
      ((g.n + 1 : ℕ) : ℝ))

/-- The Wilson action of the three time-space plaquette orientations between
    consecutive slices, INCLUDING temporal link variables. -/
def transferElectricEnergy {g : GaugeGroup} {s : RectangularSides}
    (A B : TransferSpatialLinks g s)
    (H : TransferTemporalLinks g s) : ℝ :=
  ∑ p : TransferSpatialSite s × SpaceAxis,
    (1 - ((transferTemporalPlaquette A B H p.1 p.2).val.val.trace).re /
      ((g.n + 1 : ℕ) : ℝ))

/-- Normalized Haar product measure on the temporal links of one layer. -/
def transferTemporalPrior {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) : Measure (TransferTemporalLinks g s) :=
  Measure.pi (fun _ => C.haar)

/-- Normalized Haar product measure on the spatial links of one layer. -/
def transferSpatialPrior {g : GaugeGroup} (C : WilsonFamily g)
    (s : RectangularSides) : Measure (TransferSpatialLinks g s) :=
  Measure.pi (fun _ => C.haar)

/-- Wilson one-step KERNEL. The magnetic energy is split symmetrically
    between the two adjacent slices. The electric part is integrated over
    *all* temporal links of the intervening layer. This is an actual formula
    in terms of the original Wilson action, not an abstract axiom.

    An operator on L², its Gauss-law subspace, positivity and trace properties
    are NOT established here. -/
def wilsonOneStepKernel {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides)
    (A B : TransferSpatialLinks g s) : ℝ :=
  let β : ℝ := C.beta N p
  Real.exp (-(β / 2) * (transferMagneticEnergy A + transferMagneticEnergy B)) *
    ∫ H : TransferTemporalLinks g s,
      Real.exp (-β * transferElectricEnergy A B H)
        ∂transferTemporalPrior C s

/-- At zero coupling, the temporal Haar integral is exactly one.
    This checks the probability normalization of the kernel; it says
    nothing about a mass gap. -/
theorem wilsonOneStepKernel_zeroBeta {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (hβ : C.beta N p = 0)
    (A B : TransferSpatialLinks g s) :
    wilsonOneStepKernel C N p s A B = 1 := by
  letI : IsProbabilityMeasure C.haar := C.probability
  letI : IsProbabilityMeasure (transferTemporalPrior C s) := by
    unfold transferTemporalPrior
    infer_instance
  simp [wilsonOneStepKernel, hβ]

/-- The unaveraged inter-slice weight; useful for matching the original
    four-dimensional Boltzmann factor before Haar disintegration. -/
def wilsonOneStepRawWeight {g : GaugeGroup} (β : ℝ)
    {s : RectangularSides} (A B : TransferSpatialLinks g s)
    (H : TransferTemporalLinks g s) : ℝ :=
  Real.exp (-(β / 2) * (transferMagneticEnergy A + transferMagneticEnergy B) -
    β * transferElectricEnergy A B H)

end YangMills

#check @YangMills.transferSpatialPlaquette_matches
#check @YangMills.transferTemporalPlaquette_matches
#print axioms YangMills.transferSpatialPlaquette_matches
#print axioms YangMills.transferTemporalPlaquette_matches
#check @YangMills.transferMagneticEnergy
#check @YangMills.transferElectricEnergy
#check @YangMills.wilsonOneStepKernel
#check @YangMills.wilsonOneStepKernel_zeroBeta
#print axioms YangMills.wilsonOneStepKernel_zeroBeta
#check @YangMills.wilsonOneStepRawWeight
