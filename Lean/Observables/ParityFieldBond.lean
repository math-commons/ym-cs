import ParityFieldRate
/-!
# Angular sizes of the real pair, its error and the two odd clovers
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
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open ScoreRows.Propagation Retained
namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open Phase YMCS.Curvature.Jet.Response
variable (a : Reference v.first) (m : v.first.Response)
    (b : Paired a m α) (y : RealBond v.first)
    (q : (v.w.splitTests v.d a y).Terms) (shared : q.Shared)
    (F : Account v.first) (tracks : Phase.Tracks F v.w.J m) (e : m.Quadratic) (i : Fin 2)
open YMCS.Degrees YMCS.SeriesGradient
open PairStep.Inherited.Resolution


open YMCS.Curvature
variable (hu : Propagation.Box u)
attribute [local instance] cutMeasure cutBorel
open YMCS.Conditioned

variable {h : v.first.Tangent → ℝ}

open ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open Retained
variable {γ D K : ℝ} (s₀ : Phase.Spatial p γ D) (a₀ : 0 ≤ K) (c₀ : BoundedLift l τ K)
variable (wide : 2 * radialCost p ≤ v.w.F)
local notation "LiftR" => YMCS.Curvature.Block.Route.highMap (v.form T)
local notation "LiftL" => YMCS.Curvature.Block.Route.lowMap v.w.D
local notation "Low" => localLow (v.w.step v.d) u
local notation "Chart" => coarse (v.w.step v.d) u


def bondSize := r.budget * v.w.x^3
def oddSize := (r.oddD + r.oddH) * (z*v.w.β)^3

theorem signed_bond :
    AngularBound p.t (realJet y.ψ) 1 (v.w.F * v.bondSize) := by
  have t := (has_gate (v.w.step v.d).move).pos
  have w := y.size.here (r.threshold_floor.trans v.w.start)
  have g := v.w.fp
  have j := v.w.xp
  have i := r.budget_pos
  refine ⟨quad_jet (p:=p) t y.valid.2 w,by unfold bondSize; positivity,fun A => ?_⟩
  rw [one_mul,realJet,realJet,jet_vanish,Complex.zero_re,sub_zero]
  refine (Complex.abs_re_le_norm _).trans ((jet_bound (p:=p) t y.valid.2 w A).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (weight_ge (r.bond_pos v.w.hz v.w.start).le).trans
    ((r.bond_size v.w.hz v.w.floor).trans ?_)
  have h := mul_pos r.budget_pos (units_pos v.w.hz v.w.fp)
  refine (mul_le_of_le_one_right h.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg (by have := r.decay; positivity) v.w.xp.le)))).trans_eq ?_
  unfold units bondSize Layer.x
  ring

theorem signed_odd :
    AngularBound p.t (v.retainedMark (some i)) 1 v.oddSize := by
  have t := (has_gate (v.w.step v.d).move).pos
  obtain ⟨φ,g,R,j⟩ := v.retained_faded (some i)
  have w := R.here (r.threshold_floor.trans v.w.start)
  rw [pow_zero,div_one] at w
  refine ⟨v.retained_quad i,
    (mul_pos (add_pos r.oddD_pos r.oddH_pos) (pow_pos (mul_pos v.w.hz v.w.prev.pos) _)).le,
    fun A => ?_⟩
  rw [one_mul,← j,← j,jet_vanish,Complex.zero_im,sub_zero]
  exact (Complex.abs_im_le_norm _).trans (jet_bound (p:=p) t g w A)

def SmallGap (f : v.first.Tangent → ℝ) (B : ℝ) :=
  0 ≤ B ∧ ∀ A, |f A| ≤ ‖Retained.direction p.t A‖^2 * B

include e in
lemma pair_gap_size {C : ℝ} (h : v.SmallGap (pairGap y m α) C) :
    AngularBound p.t (pairGap y m α) 1 C := by
  have g : QuadPoly (fun A => m.XY A - m.XY 0) :=
    (show QuadPoly m.XY from ⟨m.xy,e.xy⟩).sub ⟨.const _,by intro _ _; ring⟩
  refine ⟨(v.signed_bond y).1.sub (g.scale _),h.1,fun A => ?_⟩
  rw [one_mul,show pairGap y m α 0 = 0 by simp [pairGap,jet_vanish],sub_zero]
  exact h.2 A

include e in
lemma free_bond_size {C : ℝ} (h : v.SmallGap (pairGap y m α) C) :
    AngularBound p.t m.XY (α^2) (v.w.F * (v.bondSize + C)) := by
  have g := v.w.fp
  have j := v.w.xp
  have i := r.budget_pos
  have k := h.1
  refine ⟨⟨m.xy,e.xy⟩,by unfold bondSize; positivity,fun A => ?_⟩
  have t := (v.signed_bond y).2.2 A
  rw [one_mul,realJet,realJet,jet_vanish,Complex.zero_re,sub_zero] at t
  rw [show α^2 * (m.XY A - m.XY 0) = (Retained.jet y.ψ A).re - pairGap y m α A by
    rw [pairGap,sub_sub_cancel]]
  refine (abs_sub _ _).trans ((add_le_add t (h.2 A)).trans ?_)
  rw [← mul_add,mul_add v.w.F]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (le_mul_of_one_le_left k (r.threshold_one.trans v.w.floor)) _) (sq_nonneg _)

#print axioms signed_bond
#print axioms signed_odd
#print axioms pair_gap_size
#print axioms free_bond_size
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
