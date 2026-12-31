import ParityPhaseBudget
import ParityPhaseFactor
/-!
# Exact cancellation of the paid phase through one signed cut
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open YMCS.SpatialCost
variable {d : Frame r X z} {x : Site d.grid} {f g : Field d.grid → ℂ} {b c : ℝ}
open TwoFields.Coarse
variable (v : Passage r X z ρ)
local notation "phaseOf" => Torus.ParityClover.Bare.turn
variable {a : Inherited (v.w.step v.d)} (q : Resolution a)

structure Account (d : Frame r X z) where
  field : Site d.grid → Field d.grid → ℂ
  localCost : ∀ y, Local d y (field y) (budget r d.scale)

namespace Account
variable (F : Account d)
def total (U : Field d.grid) := ∑ y, F.field y U
def reduced (J : Laws d.grid) (U : Field d.grid) :=
  phaseOf (J.a U) * phaseOf (Complex.exp (-F.total U))

def empty (d : Frame r X z) (h : 0 < d.scale) : Account d where
  field _ _ := 0
  localCost x := (local_zero x).relax (budget_nn h)

variable [LinearOrder (Free (v.w.step v.d).l (v.w.step v.d).M)]

theorem charge (x : Site v.w.M) :
    Local v.last x (q.logField x) (r.B * (phaseCost l p.ε * v.w.ε^2)) := by
  refine ⟨(q.logField_valid x).2,?_⟩
  have c : Rated p (address v.w.M (pin x) 0) (q.rowField x) (phaseCost l p.ε * v.w.ε^2) :=
    (at_pin x).symm ▸ q.rowField_rated x
  refine (inject (Y:=v.w.D.output) (β:=v.w.F) r.four
    (mul_nonneg cost_nn (sq_nonneg _)) (q.rowField_orbits x) c).agree 0 ?_
  intro U e
  rw [sub_zero]
  exact extend_on (q.rowField_orbits x) e

def addCut (G : Account v.first) : Account v.last where
  field x U := group v G.field x U + q.logField x U
  localCost x := ((grouped v G.field (budget_nn v.w.prev.pos) G.localCost x).add
    (charge v q x)).relax (combine v)

lemma cancel (a z y : ℂ) :
    a * phaseOf (Complex.exp y) * phaseOf (Complex.exp (-(z+y))) =
      a * phaseOf (Complex.exp (-z)) := by
  rw [mul_assoc,← turn_mul,← Complex.exp_add,show y + -(z+y) = -z by ring]

theorem exact_step (G : Account v.first) (U : Field v.w.M) (e : InPatch p U) :
    (addCut v q G).reduced (v.w.J.out v.w.U.cut v.w.hs) U =
      G.reduced v.w.J (v.w.E.center U) := by
  have t : (addCut v q G).total U =
      G.total (v.w.E.center U) + ∑ x, q.logField x U := by
    unfold total
    simp only [addCut,sum_add_distrib]
    erw [group_at v G.field G.localCost U e]
    rfl
  unfold reduced
  rw [t]
  have k := q.turn_step U e
  exact (congrArg (· * phaseOf (Complex.exp (-(G.total (v.w.E.center U) +
    ∑ x, q.logField x U)))) k).trans (cancel _ _ _)

#print axioms charge
#print axioms addCut
#print axioms exact_step
end Account
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
