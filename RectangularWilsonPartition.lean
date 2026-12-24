import MassGapBridgeSpec_v4

/-!
# Stage 8: rectangular periodic Wilson partition functions

STATUS: COMPILATION CANDIDATE. This file has not been checked by Lean yet.

The construction extends `PublicWilson.lean` from a single lattice side length
`l : ℕ+` to an independent side length on every Euclidean axis. All plaquettes
use the same local Wilson energy convention, and all partition functions use
the SAME fixed bare coupling `C.beta N p` for given `N` and `p`.

Only definitions and definitional compatibility are claimed. In particular:
* no lattice transfer matrix is constructed here;
* no trace representation or spectral positivity is assumed or proved;
* no partition-function defect bound is proved.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills
open MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius

/-- Independent positive integer side length on each of four axes. -/
abbrev RectangularSides := Axis → ℕ+

/-- A rectangular four-dimensional periodic lattice. -/
abbrev RectangularSite (s : RectangularSides) := (i : Axis) → ZMod (s i).val

/-- A positively oriented link variable on each rectangular lattice edge. -/
abbrev RectangularConfiguration (g : GaugeGroup) (s : RectangularSides) :=
  (RectangularSite s × Axis) → g.image

/-- The common-side special case. -/
def cubeSides (l : ℕ+) : RectangularSides := fun _ => l

/-- Rectangular plaquette with exactly the ordering of `PublicWilson.plaquette`. -/
def rectangularPlaquette {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) (x : RectangularSite s)
    (i j : Axis) : g.image :=
  U (x, i) * (U (x + Pi.single i 1, j) *
    ((U (x + Pi.single j 1, i))⁻¹ * (U (x, j))⁻¹))

/-- Rectangular Wilson action with one plaquette term per oriented axis pair. -/
def rectangularWilsonEnergy {g : GaugeGroup} {s : RectangularSides}
    (U : RectangularConfiguration g s) : ℝ :=
  ∑ p : RectangularSite s × Directions,
    (1 - ((rectangularPlaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
      ((g.n + 1 : ℕ) : ℝ))

/-- Unnormalized Wilson partition function on a rectangular four-torus.
    The coupling is fixed by the target indices, not the side vector. -/
def rectangularWilsonPartition {g : GaugeGroup} (C : WilsonFamily g)
    (N p : ℕ) (s : RectangularSides) : ℝ :=
  let prior : Measure (RectangularConfiguration g s) := Measure.pi (fun _ => C.haar)
  ∫ U, Real.exp (-(C.beta N p) * rectangularWilsonEnergy U) ∂prior

/-- The normalized rectangular Wilson law, for future transfer tests. -/
def rectangularWilsonLaw (g : GaugeGroup) (s : RectangularSides)
    (β : ℝ) (haar : Measure g.image) :
    Measure (RectangularConfiguration g s) :=
  let prior : Measure (RectangularConfiguration g s) := Measure.pi (fun _ => haar)
  let density := fun U : RectangularConfiguration g s =>
    Real.exp (-β * rectangularWilsonEnergy U)
  prior.withDensity fun U => ENNReal.ofReal (density U / ∫ V, density V ∂prior)

/-- Doubling selected coordinates, for the intermediate rectangular tori
    occurring in the four-direction partition-function factorization. -/
def doubledSides (l : ℕ+) (doubled : Finset Axis) : RectangularSides :=
  fun i => if i ∈ doubled then 2 * l else l

@[simp] theorem doubledSides_empty (l : ℕ+) :
    doubledSides l ∅ = cubeSides l := by
  funext i
  simp [doubledSides, cubeSides]

@[simp] theorem doubledSides_univ (l : ℕ+) :
    doubledSides l Finset.univ = cubeSides (2 * l) := by
  funext i
  simp [doubledSides, cubeSides]

/-- Rectangular sites on a cube are definitionally the public lattice sites. -/
theorem rectangularSite_cube (l : ℕ+) :
    RectangularSite (cubeSides l) = Site l := rfl

/-- Rectangular plaquettes specialize to the existing Wilson plaquettes. -/
theorem rectangularPlaquette_cube {g : GaugeGroup} {l : ℕ+}
    (U : Configuration g l) (x : Site l) (i j : Axis) :
    rectangularPlaquette (s := cubeSides l) U x i j = plaquette U x i j := rfl

/-- Rectangular Wilson action specializes exactly, not merely up to scale. -/
theorem rectangularWilsonEnergy_cube {g : GaugeGroup} {l : ℕ+}
    (U : Configuration g l) :
    rectangularWilsonEnergy (s := cubeSides l) U = wilsonEnergy U := rfl

/-- No normalization is introduced when specializing partition functions. -/
theorem rectangularWilsonPartition_cube {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) :
    rectangularWilsonPartition C N p (cubeSides l) = wilsonPartition C N p l := rfl

/-- The rectangular normalized law also specializes to `wilsonLaw`. -/
theorem rectangularWilsonLaw_cube (g : GaugeGroup) (l : ℕ+)
    (β : ℝ) (haar : Measure g.image) :
    rectangularWilsonLaw g (cubeSides l) β haar = wilsonLaw g l β haar := rfl

/-- The existing four-dimensional defect can be expressed using the new
    partition functions, with the coupling at `(N,p)` unchanged. -/
theorem wilsonDefect_eq_rectangular {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) :
    wilsonDefect C N p l =
      16 * Real.log (rectangularWilsonPartition C N p (cubeSides l)) -
        Real.log (rectangularWilsonPartition C N p (cubeSides (2 * l))) := rfl

end YangMills

#check @YangMills.rectangularWilsonPartition_cube
#check @YangMills.rectangularWilsonLaw_cube
#check @YangMills.wilsonDefect_eq_rectangular
#print axioms YangMills.rectangularSite_cube
#print axioms YangMills.rectangularPlaquette_cube
#print axioms YangMills.rectangularWilsonEnergy_cube
#print axioms YangMills.rectangularWilsonPartition_cube
#print axioms YangMills.rectangularWilsonLaw_cube
#print axioms YangMills.wilsonDefect_eq_rectangular
