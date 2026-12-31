import ParityPairSecond
/-!
# Angular series for the remainder in an arbitrary conditional mean
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)
variable {n : ℕ} {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)} (valid : regularMarks φ) (wp : ∀ i, 0 < w i)
    (rows : JointRows s.p s.E s.ε φ w D q)

def meanChange (s : PairStep 1) (f : s.InputField) (U : Field s.M) :=
  s.conditional f U - f (s.E.center U)

def meanPart (D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M)))
    (q : Fin n → Site (Cells.fine s.l s.M)) (w : Fin n → ℝ)
    (i : Fin n) (N : ℕ) (u : AngleSlot s.M → ℝ) :=
  (w i:ℂ) * BoundMarks.meanBelow s.p.s₂ v.P (TwoFields.corners s.l s.M) D q v.G
    v.spare i (2*N) (fun j => (u j:ℂ))

def meanPrice (s : PairStep 1) (x : Site (Cells.fine s.l s.M)) :=
  BoundMarks.outgoing s.p.s₂ (TwoFields.corners s.l s.M) x

def meanBudget (s : PairStep 1) (w : ℝ) (N : ℕ) :=
  w * (powerPrice s.p.ε (2*N) / s.output^N)

set_option maxHeartbeats 1500000 in
include valid wp rows in
theorem mean_residual (i : Fin n) (N : ℕ) :
    ∃ F : Series (AngleSlot s.M),
      SpatialCost.cost (meanPrice s (q i)) F ≤ meanBudget s (w i) N ∧
      ∀ u : AngleSlot s.M → ℝ, ∀ b : ‖u‖ ≤ s.p.c,
        meanChange s (φ i) (expPoint s.p.t u) - v.meanPart D q w i N u =
          evaluate (unitPoint u (unit_box (b.trans (chart_small s.p).le))) F := by
  letI : LinearOrder (Free s.l s.M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨X,price,y⟩ := BoundMarks.mean_below s.p.s₂ v.P (TwoFields.corners s.l s.M)
    D q v.G (2*N) v.spare v.anchor v.ok.toTuning rows.1 i
  refine ⟨w i • X,?_,?_⟩
  · rw [v.temp,v.width,s.order_cost N] at price
    rw [SpatialCost.scaleCost,abs_of_pos (wp i)]
    exact mul_le_mul_of_nonneg_left price (wp i).le
  intro u b
  have z := unit_box (b.trans (chart_small s.p).le)
  obtain ⟨T,c,field⟩ := rows.2 u b
  obtain ⟨org,scale⟩ := v.density u b T
  have e := read_correction s.cut s.pos b T v.temp v.width v.ok v.anchor rows.1 valid z org scale field i
  rw [y (fun j => (u j:ℂ)) (fun j => by simpa using z j)] at e
  rw [meanChange,center_word v.P T v.temp v.width q field i]
  change averageMark s.window.cut (heat s.τ s.ε) s.laws φ i _ - _ - _ = _
  rw [e,meanPart,mul_add,add_sub_cancel_left,map_smul,Complex.real_smul]
  rfl

#print axioms mean_residual
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
