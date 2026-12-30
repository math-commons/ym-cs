import WModeDouble
/-! A real test makes the measured jump even in the signed time difference. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {β θ c : ℝ} {a : ℕ} {t u : ℤ}

lemma kernel_neg (x y : Plane.Base N) :
    kernel N β k a (-t) (x-y) = kernel N β k a t (y-x) := by
  let C := fun i : ℕ => if i=0 then atPlace x a else atPlace y a
  have h := across_neg (β:=β) (k:=k) C 0 1 t
  rw [show C 0 = atPlace x a from rfl,show C 1 = atPlace y a from rfl,
    Profile.displacement,Profile.displacement] at h
  exact congrArg (·-1) h

lemma signal_neg (p : EvenBox N) (f : Bump) :
    signal N β k a (-t) (contrast (localTest f)) =
      signal N β k a t (contrast (localTest f)) := by
  rw [signal,signal,stencil,stencil,sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [true_weights f p,Complex.conj_ofReal,kernel_neg]
  ring

lemma unsigned (p : EvenBox N) (f : Bump) {m : ℕ} (i j : Fin m) :
    jump N β k a (i.val-j.val) (localTest f) = jump N β k a (delay i j) (localTest f) := by
  rcases le_total i.val j.val with h|h
  · rw [show (i.val:ℤ)-j.val = -(delay i j : ℤ) by unfold delay;omega,jump,jump,signal_neg p]
  rw [show (i.val:ℤ)-j.val = (delay i j : ℤ) by unfold delay;omega]

#print axioms unsigned

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
