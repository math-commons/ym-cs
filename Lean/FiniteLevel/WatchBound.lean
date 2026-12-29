import WatchEven
/-!
# A uniform response estimate from the unperturbed tests in the same alphabet
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Watch
open Pulse Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {L : Type} {m n : ℕ} {K D : ℝ}
variable {F : (Fin (n+1) → L) → ℝ → ℂ} {g : ℂ → ℂ}

theorem Forms.bound [Fintype L] [Nonempty L] (a : Forms L n D F) (e : n+1 = m+m)
    (h : ∀ f, ‖F f 0‖ ≤ K) (f : Fin (n+1) → L) (r : ∀ t, F f (-t) = F f t)
    (d : Differentiable ℂ g) (u : ∀ t, g (angle t) = F f t)
    {z : ℂ} (v : D*‖z‖ ≤ 1) :
    ‖g z - g 0‖ ≤ (D*‖z‖)^2 * K := by
  have p : (fun z => g (-z)) = g := by
    apply along_angles (d.comp differentiable_id.neg) d
    intro t
    change g (-angle t) = g (angle t)
    rw [show -angle t = angle (-t) by simp [angle],u,u,r]
  obtain ⟨I,i,j,T,q,b,y,t⟩ := a
  have w := along_angles d (total (wheel (fun l => T (f l))) q)
    (fun s => (u s).trans (t f s))
  have l (f : Fin (n+1) → L) : ‖trace (wheel (fun i => T (f i)))‖ ≤ K := by
    have z := h f
    rw [t,show angle 0 = 0 by simp [angle],energy_zero,Matrix.mul_one] at z
    exact z
  rw [w,trace_rest _ _ _ (by rw [← w]; exact congrFun p z)]
  refine diagonal_bound e b l f (sq_nonneg _) _ fun i => ?_
  have a : ‖(q i:ℂ)*z‖ ≤ D*‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (y _) (norm_nonneg _)
  exact (rest_bound (a.trans v)).trans (pow_le_pow_left₀ (norm_nonneg _) a _)

#print axioms Forms.bound

end Watch
end YMCS.Torus.WilsonLoop.Time
