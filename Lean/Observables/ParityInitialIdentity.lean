import ParityInitialInputs
/-!
# Pointwise agreement of all seven fields at the first step

Consequently the unrestricted difference and its expectation
are exactly zero there. The conditioning loss is priced separately.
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

lemma transfer_state {f g : Frame r X z} (e : f = g) (y : Fin 2 → Site g.grid) :
    ∃ x : Fin 2 → Site f.grid, Frame.transfer e (Grid.state y) = Grid.state x := by
  subst g
  exact ⟨y,rfl⟩

#print axioms transfer_state
end Carry
end YMCS.Marked.XJ.Match.Compatible
end

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open YMCS.Curvature.Block

theorem start_state :
    ∃ x : Fin 2 → Site (t.edge 0).first.grid,
      A.gaussState t ht q 0 = state x := by
  unfold gaussState Linked.localState
  exact transfer_state (t.before 0) (A.points t)

private lemma fields_equal {E : Type} {x y : ResponseFields E}
    (h : ∀ z, x.H z = y.H z) (a : x.X = y.X) (b : x.Y = y.Y)
    (c : ∀ z, x.XY z = y.XY z) (d : ∀ z, x.HX z = y.HX z)
    (e : ∀ z, x.HY z = y.HY z) (f : ∀ z, x.HXY z = y.HXY z) : x = y := by
  cases x
  cases y
  simp only [ResponseFields.mk.injEq]
  exact ⟨funext h,a,b,funext c,funext d,funext e,funext f⟩

set_option maxHeartbeats 1000000 in
theorem first_identity : t.signed q 0 = A.comparable t ht q 0 := by
  obtain ⟨x,k⟩ := A.start_state t ht q
  obtain ⟨a,b⟩ := A.same_marks t ht q 0
  let T := t.pairCores q 0
  have h : (t.signed q 0).H = (A.comparable t ht q 0).H := by
    rw [comparable,k]
    funext Y
    exact Flow.initial_phase (s:=t.system 0) T (q 0).realMean t.start_law Y
  refine fields_equal (congrFun h) a b ?_ ?_ ?_ ?_
  · intro Y
    rw [comparable,k]
    change Flow.evenPart (t.system 0) T (t.priorBond 0).ψ Y = (A.markScale t)^2 * 0
    rw [Flow.evenPart,t.initial_prior (A.empty t),mul_zero]
    exact congrArg Complex.re (constant_probe (s:=t.system 0) T (fun _ => 0)
      (fun _ _ => rfl) Y)
  · intro Y
    rw [comparable,k]
    change Flow.oddPartAt (t.system 0) T ((t.tests 0).ref.δ 0) Y = A.markScale t * 0
    rw [Flow.oddPartAt,constant_probe (s:=t.system 0) T ((t.tests 0).ref.δ 0) (A.initial_constant t 0)]
    simp
  · intro Y
    rw [comparable,k]
    change Flow.oddPartAt (t.system 0) T ((t.tests 0).ref.δ 1) Y = A.markScale t * 0
    rw [Flow.oddPartAt,constant_probe (s:=t.system 0) T ((t.tests 0).ref.δ 1) (A.initial_constant t 1)]
    simp
  intro Y
  rw [comparable,k]
  change Flow.oddPartAt (t.system 0) T
    (fun U => (t.edge 0).d.ψ U - (t.priorBond 0).ψ U) Y = (A.markScale t)^2 * 0
  rw [Flow.oddPartAt,t.first_empty (A.empty t),t.initial_prior (A.empty t)]
  simp only [sub_zero]
  rw [constant_probe (s:=t.system 0) T (fun _ => 0) (fun _ _ => rfl)]
  simp

theorem first_difference : A.releasedDifference t ht q 0 = 0 := by
  rw [A.same_law t ht q 0,A.first_identity t ht q,sub_self,zero_div]

theorem first_integrand (Y : t.High 0) : A.integrand t ht q 0 Y = 0 := by
  rw [integrand,A.first_identity t ht q,ResponseFields.difference_eq _ _ rfl rfl,sub_self]

#print axioms start_state
#print axioms first_identity
#print axioms first_difference
#print axioms first_integrand
end Aligned
end YMCS.Torus.ParityClover.Grid
end
