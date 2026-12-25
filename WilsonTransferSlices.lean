import RectangularWilsonPartition

/-!
# Stage 8.2A: exact spatial/temporal disassembly of rectangular links

COMPILATION CANDIDATE. Uses the public convention `timeAxis = Fin.last 3`.
This file changes no verified source, introduces no axioms, and says nothing
about positivity or transfer-operator traces.

The gauge field on a periodic rectangular four-torus is equivalent, as raw
finite link-data, to a time-indexed pair of spatial links and temporal links.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills

/-- Periodic Euclidean time coordinate (the final public axis). -/
abbrev TransferTimeIndex (s : RectangularSides) := ZMod (s timeAxis).val

/-- A spatial site has the first three of the four independent side lengths. -/
abbrev TransferSpatialSite (s : RectangularSides) :=
  (i : SpaceAxis) → ZMod (s i.castSucc).val

/-- The spatial links on one time slice. -/
abbrev TransferSpatialLinks (g : GaugeGroup) (s : RectangularSides) :=
  (TransferSpatialSite s × SpaceAxis) → g.image

/-- The temporal links joining one slice to the next. -/
abbrev TransferTemporalLinks (g : GaugeGroup) (s : RectangularSides) :=
  TransferSpatialSite s → g.image

/-- Assemble four coordinates from a spatial point and a time coordinate. -/
def transferJoinSite {s : RectangularSides} (t : TransferTimeIndex s)
    (x : TransferSpatialSite s) : RectangularSite s :=
  fun i => Fin.lastCases t (fun j : SpaceAxis => x j) i

/-- Restrict a four-dimensional point to its spatial coordinates. -/
def transferSpaceOf {s : RectangularSides} (x : RectangularSite s) :
    TransferSpatialSite s :=
  fun i => x i.castSucc

@[simp] theorem transferJoinSite_time {s : RectangularSides}
    (t : TransferTimeIndex s) (x : TransferSpatialSite s) :
    (transferJoinSite t x) timeAxis = t := rfl

@[simp] theorem transferJoinSite_space {s : RectangularSides}
    (t : TransferTimeIndex s) (x : TransferSpatialSite s)
    (i : SpaceAxis) :
    (transferJoinSite t x) i.castSucc = x i := by
  simp [transferJoinSite]

@[simp] theorem transferSpaceOf_join {s : RectangularSides}
    (t : TransferTimeIndex s) (x : TransferSpatialSite s) :
    transferSpaceOf (transferJoinSite t x) = x := by
  funext i
  exact transferJoinSite_space t x i

/-- A site can be reconstructed exactly from its three spatial coordinates
    and its time coordinate. -/
theorem transferJoinSite_split {s : RectangularSides}
    (x : RectangularSite s) :
    transferJoinSite (x timeAxis) (transferSpaceOf x) = x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · exact transferJoinSite_time (x timeAxis) (transferSpaceOf x)
  · intro j
    simpa [transferSpaceOf] using
      (transferJoinSite_space (x timeAxis) (transferSpaceOf x) j)

/-- Advancing along a spatial axis does not change the time coordinate. -/
theorem transferJoinSite_spatialStep {s : RectangularSides}
    (t : TransferTimeIndex s) (x : TransferSpatialSite s)
    (i : SpaceAxis) :
    transferJoinSite t (x + Pi.single i 1) =
      transferJoinSite t x + Pi.single i.castSucc 1 := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · change (transferJoinSite t (x + Pi.single i 1)) timeAxis =
        (transferJoinSite t x + Pi.single i.castSucc 1 : RectangularSite s) timeAxis
    have h : timeAxis ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simp only [Pi.add_apply, transferJoinSite_time, Pi.single_eq_of_ne h, add_zero]
  · intro k
    simp only [Pi.add_apply, transferJoinSite_space]
    by_cases h : k = i
    · subst k
      simp only [Pi.single_eq_same]
    · have h' : k.castSucc ≠ i.castSucc := by
        intro hki
        apply h
        apply Fin.ext
        exact congrArg (fun q : Axis => q.val) hki
      simp only [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- The temporal step occurs along the final, fourth coordinate. -/
theorem transferJoinSite_timeStep {s : RectangularSides}
    (t : TransferTimeIndex s) (x : TransferSpatialSite s) :
    transferJoinSite (t + 1) x =
      transferJoinSite t x + Pi.single timeAxis 1 := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · change (transferJoinSite (t + 1) x) timeAxis =
        (transferJoinSite t x + Pi.single timeAxis 1 : RectangularSite s) timeAxis
    simp only [Pi.add_apply, transferJoinSite_time, Pi.single_eq_same]
  · intro k
    have h : k.castSucc ≠ timeAxis := Fin.castSucc_ne_last k
    simp only [Pi.add_apply, transferJoinSite_space, Pi.single_eq_of_ne h, add_zero]

/-- Extract all spatial-link slices from one four-dimensional gauge field. -/
def transferSpatialLayers {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) :
    TransferTimeIndex s → TransferSpatialLinks g s :=
  fun t e => U (transferJoinSite t e.1, e.2.castSucc)

/-- Extract all temporal-link layers from one four-dimensional gauge field. -/
def transferTemporalLayers {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) :
    TransferTimeIndex s → TransferTemporalLinks g s :=
  fun t x => U (transferJoinSite t x, timeAxis)

/-- Assemble link layers without temporal gauge fixing. -/
def transferAssemble {g : GaugeGroup} {s : RectangularSides}
    (A : TransferTimeIndex s → TransferSpatialLinks g s)
    (H : TransferTimeIndex s → TransferTemporalLinks g s) :
    RectangularConfiguration g s :=
  fun e =>
    let x := e.1
    Fin.lastCases
      (H (x timeAxis) (transferSpaceOf x))
      (fun i : SpaceAxis => A (x timeAxis) (transferSpaceOf x, i)) e.2

/-- Disassembly followed by assembly preserves every spatial and temporal
    link, including periodic boundary links. -/
theorem transferAssemble_split {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) :
    transferAssemble (transferSpatialLayers U) (transferTemporalLayers U) = U := by
  funext e
  rcases e with ⟨x, i⟩
  refine Fin.lastCases ?_ ?_ i
  · change transferAssemble (transferSpatialLayers U) (transferTemporalLayers U)
        (x, Fin.last 3) = U (x, timeAxis)
    simp only [transferAssemble, Fin.lastCases_last, transferTemporalLayers,
      transferJoinSite_split]
  · intro j
    simp [transferAssemble, transferSpatialLayers, transferJoinSite_split]

/-- Every proposed spatial layer is recovered after assembly. -/
theorem transferSpatialLayers_assemble {g : GaugeGroup} {s : RectangularSides}
    (A : TransferTimeIndex s → TransferSpatialLinks g s)
    (H : TransferTimeIndex s → TransferTemporalLinks g s) :
    transferSpatialLayers (transferAssemble A H) = A := by
  funext t e
  rcases e with ⟨x, i⟩
  simp [transferSpatialLayers, transferAssemble, transferSpaceOf]

/-- Every proposed temporal layer is recovered after assembly. -/
theorem transferTemporalLayers_assemble {g : GaugeGroup} {s : RectangularSides}
    (A : TransferTimeIndex s → TransferSpatialLinks g s)
    (H : TransferTimeIndex s → TransferTemporalLinks g s) :
    transferTemporalLayers (transferAssemble A H) = H := by
  funext t x
  simp [transferTemporalLayers, transferAssemble, transferSpaceOf]

/-- A true equivalence of the finite link-data types, not a gauge fixing. -/
def transferLinkEquiv (g : GaugeGroup) (s : RectangularSides) :
    RectangularConfiguration g s ≃
      (TransferTimeIndex s → TransferSpatialLinks g s) ×
      (TransferTimeIndex s → TransferTemporalLinks g s) where
  toFun U := (transferSpatialLayers U, transferTemporalLayers U)
  invFun p := transferAssemble p.1 p.2
  left_inv := transferAssemble_split
  right_inv := by
    rintro ⟨A, H⟩
    exact Prod.ext (transferSpatialLayers_assemble A H)
      (transferTemporalLayers_assemble A H)

end YangMills

#check @YangMills.transferLinkEquiv
#print axioms YangMills.transferJoinSite_split
#print axioms YangMills.transferJoinSite_spatialStep
#print axioms YangMills.transferJoinSite_timeStep
#print axioms YangMills.transferAssemble_split
#print axioms YangMills.transferSpatialLayers_assemble
#print axioms YangMills.transferTemporalLayers_assemble
#print axioms YangMills.transferLinkEquiv
