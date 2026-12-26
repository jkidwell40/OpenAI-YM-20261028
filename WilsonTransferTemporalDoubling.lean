import WilsonTransferTraceRatio

/-!
# Stage 8.7D — Fixed-coupling temporal doubling and Wilson defect bridge

COMPILATION CANDIDATE. Stage 8.7C verified at commit
076dd346bdb2269bab7c9770cc08fa9c5c0063e1 (278 cumulative audits).

Factor the exact existing trace moment through the three spatial lengths
and the coupling. This is a definitional equality, not a new model.
Identify the partition function at doubled time length with the second
moment of the *same* transfer operator. Prove temporal doubling inequality.
Finally isolate the remaining three-direction partition comparison:
    Z(2l,2l,2l,2l) ≤ Z(l,l,l,2l)^8
at the SAME coupling. If that inequality holds, the actual Wilson four-
direction defect bounds the log trace ratio. No spatial comparison or
small/uniform defect is asserted in this checkpoint.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 5000000

noncomputable section

namespace YangMills
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Matrix.Norms.Frobenius

/-! ## Factoring out the spatial shape and the fixed coupling -/

def transferSpatialShape (s : RectangularSides) : SpaceAxis → ℕ+ :=
  fun i => s i.castSucc

private abbrev ShapeSite (r : SpaceAxis → ℕ+) := (i : SpaceAxis) → ZMod (r i).val
private abbrev ShapeLinks (g : GaugeGroup) (r : SpaceAxis → ℕ+) :=
  (ShapeSite r × SpaceAxis) → g.image
private abbrev ShapeTemporalLinks (g : GaugeGroup) (r : SpaceAxis → ℕ+) :=
  ShapeSite r → g.image

private def shapeSpatialPlaquette {g : GaugeGroup} {r : SpaceAxis → ℕ+}
    (A : ShapeLinks g r) (x : ShapeSite r) (i j : SpaceAxis) : g.image :=
  A (x, i) * (A (x + Pi.single i 1, j) *
    ((A (x + Pi.single j 1, i))⁻¹ * (A (x, j))⁻¹))

private def shapeTemporalPlaquette {g : GaugeGroup} {r : SpaceAxis → ℕ+}
    (A B : ShapeLinks g r) (H : ShapeTemporalLinks g r)
    (x : ShapeSite r) (i : SpaceAxis) : g.image :=
  A (x, i) * (H (x + Pi.single i 1) *
    ((B (x, i))⁻¹ * (H x)⁻¹))

private def shapeMagneticEnergy {g : GaugeGroup} {r : SpaceAxis → ℕ+}
    (A : ShapeLinks g r) : ℝ :=
  ∑ p : ShapeSite r × TransferSpatialDirections,
    (1 - ((shapeSpatialPlaquette A p.1 p.2.val.1 p.2.val.2).val.val.trace).re /
      ((g.n + 1 : ℕ) : ℝ))

private def shapeElectricEnergy {g : GaugeGroup} {r : SpaceAxis → ℕ+}
    (A B : ShapeLinks g r) (H : ShapeTemporalLinks g r) : ℝ :=
  ∑ p : ShapeSite r × SpaceAxis,
    (1 - ((shapeTemporalPlaquette A B H p.1 p.2).val.val.trace).re /
      ((g.n + 1 : ℕ) : ℝ))

private def shapeKernel {g : GaugeGroup} (C : WilsonFamily g) (β : ℝ)
    (r : SpaceAxis → ℕ+) (A B : ShapeLinks g r) : ℝ :=
  Real.exp (-(β / 2) * (shapeMagneticEnergy A + shapeMagneticEnergy B)) *
    ∫ H : ShapeTemporalLinks g r, Real.exp (-β * shapeElectricEnergy A B H)
      ∂(Measure.pi (fun _ => C.haar) : Measure (ShapeTemporalLinks g r))

private def shapePrior {g : GaugeGroup} (C : WilsonFamily g)
    (r : SpaceAxis → ℕ+) : Measure (ShapeLinks g r) :=
  Measure.pi (fun _ => C.haar)

/-- This factorization of the kernel is checked by definitional equality. -/
private theorem shapeKernel_eq_actual {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides)
    (A B : TransferSpatialLinks g s) :
    shapeKernel C (C.beta N p) (transferSpatialShape s) A B =
      wilsonOneStepKernel C N p s A B := rfl

private def shapeTraceMoment {g : GaugeGroup} (C : WilsonFamily g)
    (β : ℝ) (r : SpaceAxis → ℕ+) (m : ℕ) : ℝ :=
  if m = 0 then 0 else
    ∫ A : ShapeLinks g r, transferKernelChain (shapePrior C r)
      (fun q => shapeKernel C β r q.1 q.2) (m-1) (A,A) ∂shapePrior C r

private theorem shapeTraceMoment_eq_actual {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (m : ℕ) :
    shapeTraceMoment C (C.beta N p) (transferSpatialShape s) m =
      wilsonTransferTraceMoment C N p s m := rfl

/-- All trace moments depend only on the spatial shape and the actual
coupling (for the same Wilson family and Haar measure). -/
theorem wilsonTransferTraceMoment_spatialCoupling_congr {g : GaugeGroup}
    (C : WilsonFamily g) (N p N' p' : ℕ) (s s' : RectangularSides)
    (hs : transferSpatialShape s = transferSpatialShape s')
    (hb : C.beta N p = C.beta N' p') (m : ℕ) :
    wilsonTransferTraceMoment C N p s m =
      wilsonTransferTraceMoment C N' p' s' m := by
  rw [← shapeTraceMoment_eq_actual C N p s m,
    ← shapeTraceMoment_eq_actual C N' p' s' m, hs, hb]

/-! ## Exact temporal extent changes -/

def transferTimeSides (s : RectangularSides) (t : ℕ+) : RectangularSides :=
  fun a => if a = timeAxis then t else s a

@[simp] theorem transferTimeSides_time (s : RectangularSides) (t : ℕ+) :
    transferTimeSides s t timeAxis = t := by simp [transferTimeSides]

@[simp] theorem transferTimeSides_spatialShape (s : RectangularSides) (t : ℕ+) :
    transferSpatialShape (transferTimeSides s t) = transferSpatialShape s := by
  funext i
  have hi : i.castSucc ≠ timeAxis := Fin.castSucc_ne_last i
  simp [transferSpatialShape, transferTimeSides, hi]

/-- Vary the time length while leaving the coupling and the spatial operator fixed. -/
theorem rectangularWilsonPartition_eq_fixedShapeTraceMoment {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (t : ℕ+) :
    rectangularWilsonPartition C N p (transferTimeSides s t) =
      wilsonTransferTraceMoment C N p s t.val := by
  rw [rectangularWilsonPartition_eq_traceMoment, transferTimeSides_time]
  exact wilsonTransferTraceMoment_spatialCoupling_congr C N p N p
    (transferTimeSides s t) s (transferTimeSides_spatialShape s t) rfl t.val

theorem rectangularWilsonPartition_timeDouble_eq_traceMoment {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) :
    rectangularWilsonPartition C N p (transferTimeSides s (2 * s timeAxis)) =
      wilsonTransferTraceMoment C N p s ((s timeAxis).val * 2) := by
  have ht : (2 * s timeAxis).val = (s timeAxis).val * 2 := by
    change 2 * (s timeAxis).val = (s timeAxis).val * 2
    exact Nat.mul_comm _ _
  rw [rectangularWilsonPartition_eq_fixedShapeTraceMoment, ht]

/-! ## Strict positivity and the one-direction partition inequality -/

theorem wilsonTransferTraceMoment_pos {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p)
    (m : ℕ) (hm : 0 < m) :
    0 < wilsonTransferTraceMoment C N p s m := by
  obtain ⟨ι,b,a,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p s hβ
  exact (wilsonTransferOperator_traceRatio_bound C N p s hβ
    b a hn he i hi hmax m hm).1

theorem rectangularWilsonPartition_pos_of_beta_nonneg {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    0 < rectangularWilsonPartition C N p s := by
  rw [rectangularWilsonPartition_eq_traceMoment]
  exact wilsonTransferTraceMoment_pos C N p s hβ _ (s timeAxis).pos

/-- Genuine temporal doubling inequality for any rectangular lattice at
fixed coupling, established by the actual nonnegative spectrum. -/
theorem rectangularWilsonPartition_timeDouble_le_square {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (s : RectangularSides) (hβ : 0 ≤ C.beta N p) :
    rectangularWilsonPartition C N p (transferTimeSides s (2 * s timeAxis)) ≤
      (rectangularWilsonPartition C N p s)^2 := by
  obtain ⟨ι,b,a,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p s hβ
  obtain ⟨_,hQ,hR,_⟩ := wilsonTransferOperator_traceRatio_bound C N p s hβ
    b a hn he i hi hmax (s timeAxis).val (s timeAxis).pos
  change 1 ≤ (wilsonTransferTraceMoment C N p s (s timeAxis).val)^2 /
    wilsonTransferTraceMoment C N p s ((s timeAxis).val * 2) at hR
  have hle := (le_div_iff₀ hQ).mp hR
  rw [one_mul] at hle
  rw [rectangularWilsonPartition_timeDouble_eq_traceMoment,
    rectangularWilsonPartition_eq_traceMoment]
  exact hle

/-! ## The cubic Wilson defect: the exact temporal slab bridge -/

theorem transferTimeSides_cube_double_eq (l : ℕ+) :
    transferTimeSides (cubeSides l) (2 * (cubeSides l) timeAxis) =
      doubledSides l {timeAxis} := by
  funext a
  by_cases ha : a = timeAxis
  · simp [transferTimeSides, cubeSides, doubledSides, ha]
  · simp [transferTimeSides, cubeSides, doubledSides, ha]

theorem wilsonTransferTraceRatio_cube_eq_partitionRatio {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) :
    wilsonTransferTraceRatio C N p (cubeSides l) l.val =
      (rectangularWilsonPartition C N p (cubeSides l))^2 /
        rectangularWilsonPartition C N p (doubledSides l {timeAxis}) := by
  have h₁ := rectangularWilsonPartition_eq_traceMoment C N p (cubeSides l)
  change rectangularWilsonPartition C N p (cubeSides l) =
    wilsonTransferTraceMoment C N p (cubeSides l) l.val at h₁
  have h₂ := rectangularWilsonPartition_timeDouble_eq_traceMoment C N p (cubeSides l)
  rw [transferTimeSides_cube_double_eq] at h₂
  change rectangularWilsonPartition C N p (doubledSides l {timeAxis}) =
    wilsonTransferTraceMoment C N p (cubeSides l) (l.val * 2) at h₂
  rw [wilsonTransferTraceRatio, h₁, h₂]

/-- Conditional bridge: the remaining three spatial directions must supply
the explicit slab comparison at the same bare coupling. -/
theorem wilsonDefect_ge_traceLog_of_slab_bound {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    (hslab : rectangularWilsonPartition C N p (cubeSides (2*l)) ≤
      (rectangularWilsonPartition C N p (doubledSides l {timeAxis}))^8) :
    8 * Real.log (wilsonTransferTraceRatio C N p (cubeSides l) l.val) ≤
      wilsonDefect C N p l := by
  have hsmall := rectangularWilsonPartition_pos_of_beta_nonneg C N p (cubeSides l) hβ
  have hbig := rectangularWilsonPartition_pos_of_beta_nonneg C N p (cubeSides (2*l)) hβ
  have hslabpos := rectangularWilsonPartition_pos_of_beta_nonneg C N p
    (doubledSides l {timeAxis}) hβ
  have hlog := Real.log_le_log hbig hslab
  rw [Real.log_pow] at hlog
  have hratio : Real.log (wilsonTransferTraceRatio C N p (cubeSides l) l.val) =
      2 * Real.log (rectangularWilsonPartition C N p (cubeSides l)) -
        Real.log (rectangularWilsonPartition C N p (doubledSides l {timeAxis})) := by
    rw [wilsonTransferTraceRatio_cube_eq_partitionRatio,
      Real.log_div (pow_ne_zero 2 (ne_of_gt hsmall)) (ne_of_gt hslabpos), Real.log_pow] <;> norm_num
  rw [wilsonDefect_eq_rectangular, hratio]
  norm_num at hlog
  linarith

/-- The actual four-dimensional Wilson defect controls every competing
eigenvalue of the cubic transfer operator, conditional on the slab bound. -/
theorem wilsonTransferOperator_cube_defect_bound {g : GaugeGroup}
    (C : WilsonFamily g) (N p : ℕ) (l : ℕ+) (hβ : 0 ≤ C.beta N p)
    (hslab : rectangularWilsonPartition C N p (cubeSides (2*l)) ≤
      (rectangularWilsonPartition C N p (doubledSides l {timeAxis}))^8) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ (WilsonTransferL2 C (cubeSides l)))
      (a : ι → ℝ) (i : ι),
      (∀ j, 0 ≤ a j) ∧
      (∀ j, wilsonTransferOperator C N p (cubeSides l) (b j) = (a j : ℂ) • b j) ∧
      0 < a i ∧ (∀ j, a j ≤ a i) ∧
      (∀ j, j ≠ i → (a j / a i)^l.val ≤ Real.exp (wilsonDefect C N p l / 8) - 1) := by
  obtain ⟨ι,b,a,i,hn,he,hi,hmax⟩ :=
    wilsonTransferOperator_leadingEigenbasis_exists C N p (cubeSides l) hβ
  exact ⟨ι,b,a,i,hn,he,hi,hmax,
    wilsonTransferOperator_logDefect_bound C N p (cubeSides l) hβ
      b a hn he i hi hmax l.val l.pos (wilsonDefect C N p l)
      (wilsonDefect_ge_traceLog_of_slab_bound C N p l hβ hslab)⟩

end YangMills

#print axioms YangMills.transferSpatialShape
#print axioms YangMills.wilsonTransferTraceMoment_spatialCoupling_congr
#print axioms YangMills.transferTimeSides
#print axioms YangMills.transferTimeSides_time
#print axioms YangMills.transferTimeSides_spatialShape
#print axioms YangMills.rectangularWilsonPartition_eq_fixedShapeTraceMoment
#print axioms YangMills.rectangularWilsonPartition_timeDouble_eq_traceMoment
#print axioms YangMills.wilsonTransferTraceMoment_pos
#print axioms YangMills.rectangularWilsonPartition_pos_of_beta_nonneg
#print axioms YangMills.rectangularWilsonPartition_timeDouble_le_square
#print axioms YangMills.transferTimeSides_cube_double_eq
#print axioms YangMills.wilsonTransferTraceRatio_cube_eq_partitionRatio
#print axioms YangMills.wilsonDefect_ge_traceLog_of_slab_bound
#print axioms YangMills.wilsonTransferOperator_cube_defect_bound
