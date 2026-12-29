import StillEven
/-!
# Rotation symmetry kills the source of the actual relative density
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace Still
open Source Station
variable {ι α : Type} [Fintype ι] [Fintype α] {T : Input ι α r} {p : Vec ι} {c : ℂ}

open YMCS.Ward Comparison.Window
variable {F : Field (fine l M) → ℂ} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M 1 A V U)} {P : Modes l M → ℂ}
  {b t : ℝ}

lemma symmetry (inv : Slice.Admitted F)
    (v : V = 1) (u : U = 1) (g : SU) (prev : Previous A U (l:=l) (M:=M) (fun _ => g))
    (t : ℝ) (X : Modes l M) :
    Slice.varying Z F t (fun i => Slice.high l M (fun _ => g) i (X i)) = Slice.varying Z F t X := by
  subst V U
  have k : ∀ Z' : Form (Slice.bare l M 1 A (rotate (fun _ => g) (1:Field M))
      (rotate (fun _ => g) 1)), Slice.varying Z' F t (fun i => Slice.high l M (fun _ => g) i (X i)) =
        Slice.varying Z F t X := fun Z' => varying_pair Z Z' prev F t X (inv.inv _ _) (inv.inv _ _)
  rw [fixed_constant,fixed_constant] at k
  exact k Z

theorem vanish (inv : Slice.Admitted F)
    (v : V = 1) (u : U = 1) (prev : ∀ g : SU, Previous A U (l:=l) (M:=M) (fun _ => g))
    (hr : 0 < r) (lin : Quantity.Linear ε r b P)
    (val : ∀ X ∈ Comparison.Window.balls l M r, Slice.varying Z F t X = Complex.exp (P X)) :
    Quantity.Linear ε r 0 P := by
  obtain ⟨κ,ft,L,p,c,rows,first,_,eq⟩ := lin
  refine ⟨κ,ft,L,p,c,rows,first,?_,eq⟩
  suffices e : p + Source.grad L 0 = 0 by rw [e,norm_zero]
  funext i j
  change (p + Source.grad L 0) i j = 0
  rw [← pairing (p + Source.grad L 0) i j]
  apply erase hr L p _ c
  let a : Slice.Slot l M := (i,j)
  filter_upwards [small_pulse hr a] with s hs
  have m := turn_balls (fun _ => Link.flip j) hs
  have h := symmetry (Z:=Z) inv v u _ (prev (Link.flip j)) t (pulse a s)
  rw [show (fun x => Slice.high l M (fun _ => Link.flip j) x (pulse a s x)) =
      pulse a (-s) from flip a s] at m h
  rw [val _ m,val _ hs,eq _ m,eq _ hs,inserted,inserted] at h
  exact h

#print axioms symmetry
#print axioms vanish

end Still

end YMCS.Level.PureGuard
