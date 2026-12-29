import CornerGate
import CornerLimit

/-!
# One-axis reflection for the original signed regulator and complex insertions
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



variable {D : Gate (model p j h) I} {A : WilsonSlice.Mat I} {q : Interior N r → ℂ}
open YMCS.StripPrice YMCS.StripPrice.Cut
open Real
open Torus.Vacuum Torus.Vacuum.Comparison

def cost (β : ℝ) (l s m a b : ℕ) :=
  log (Z (dim m a b) β l).re - (m:ℝ)/s * log (Z (dim s a b) β l).re

theorem row (v : 0 ≤ β) (l a b : ℕ) (z : Local r 2 f) (w : Continuous f)
    (u : 0 < i) (e : Chart.span r i ≤ s) :
    value β l (dim s a b) f ^ (2*i) ≤
      value β l (dim (Chart.span r i) a b) (tile r 2 i f) *
        exp (cost β l s (Chart.span r i) a b) := by
  have t := strict_trace (dim (Chart.span r i) a b) v l
  rw [value_eq v l _ (tile r 2 i f),cost,exp_sub,exp_log t.2,← mul_div_assoc,div_mul_cancel₀ _ t.2.ne']
  have k := (Shell.span_large r u).trans e
  have p : Tendsto (fun j => Chart.signedSum β l j (dim s a b)) atTop
      (𝓝 (Z (dim s a b) β l).re) := by
    simpa only [Int.natAbs_natCast] using signed_limit v l (dim s a b)
  apply le_of_tendsto_of_tendsto ((value_limit v l _ w).pow (2*i))
    ((marked_limit v l _ (tile_cont w r 2 i)).norm.div
      (Real.continuous_exp.continuousAt.tendsto.comp ((p.log (strict_trace _ v l).2.ne').const_mul ((Chart.span r i:ℝ)/s)))
      (exp_pos _).ne')
  refine .of_forall fun j => ?_
  obtain ⟨H,A,h,g,y⟩ := gate v l j a b z w
  have G := holder H.positive (h s (by omega)) (signed_pos v l j (dim s a b))
    (congrArg norm (g s (by omega)).symm) u e
  rw [y i u] at G
  exact G

theorem shrink (v : 0 ≤ β) (l a b : ℕ) (z : Local r 2 f) (w : Continuous f)
    (u : 0 < i) :
    ‖marked β l (dim (Chart.span r i) a b) (tile r 2 i f)‖ ≤
      ‖marked β l (dim (Chart.span r 1) a b) (tile r 2 1 f)‖^i := by
  apply le_of_tendsto_of_tendsto (marked_limit v l _ (tile_cont w ..)).norm
    ((marked_limit v l _ (tile_cont w ..)).norm.pow _)
  refine .of_forall fun j => ?_
  obtain ⟨H,A,_,_,y⟩ := gate v l j a b z w
  have k := compress A u
  rw [y i u,y 1 one_pos] at k
  exact k

#print axioms row
#print axioms shrink

end YMCS.Marked.Corner
