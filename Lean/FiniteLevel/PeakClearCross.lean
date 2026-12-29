import PeakClearLong
/-!
# Suppressed interaction of the interior and exterior fields
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

theorem Separated.cross (p : Separated o h R F D E) (f : Coefficients P h K)
    (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R) (hk : 0 ≤ K) (hc : 0 ≤ c)
    (d₀ : ∀ j, ‖D j‖ ≤ c) (e : ∀ j, ‖E j‖ ≤ c) :
    |form P h E D| ≤ 3*(K*(2*h*c))*(volumeCost (R+3)*c) := by
  let T := fun i => Lattice.inside (radius h o) (R+3) (P E i)
  have eq : form P h E D = pairing h T D := by
    rw [form,pairing_sum hh,pairing_sum hh]
    refine congrArg _ (sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_)
    unfold T
    rw [inside_at]
    split
    · rfl
    rw [p.outside i x (lt_of_not_ge ‹_›),inner_zero_right,inner_zero_right]
  rw [eq]
  refine pairing_bound hh (by positivity) ?_ ?_
  · exact fun i => fieldSup_le (ρ:=radius h o) (R:=R+3) (v₀:=P E i)
      (b:=K*(2*h*c)) (by positivity) (fun x hx => p.long_row (f i) hh hc e x hx)
  intro i
  exact oneMass_local (w:=D i) (R:=R+3) hh sm (by positivity) hc
    (fun x => (norm_le_pi_norm _ x).trans (d₀ i))
    (o:=o) (fun x hx => p.outside _ _ (by linarith only [hh,hx]))

#print axioms Separated.cross

end YMCS.Peak.Lattice
