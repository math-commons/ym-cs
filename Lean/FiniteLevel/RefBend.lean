import RefPositive
/-!
# A perimeter and corner independent lower bound for three aligned rectangles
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

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


lemma tangent (d : EvenBox N) (b : 1 ≤ β) (p : i ≠ j) (l s : ℕ)
    {u v : ℕ} (x : 2*u ≤ (N i).val) (y : 2*v ≤ (N i).val) (r : ℝ) :
    2*r*R N β l i j (u+v) s ≤ r^2*R N β l i j (2*u) s + R N β l i j (2*v) s := by
  obtain ⟨k,t⟩ := d i
  let c : Cut N := ⟨i,0,k,t⟩
  have hc : (N i).val = c.width + c.width := c.period_width
  exact test c d b (show j ≠ c.axis from p.symm) l s r
    (u:=u) (v:=v) (by omega) (by omega)

lemma schwarz {x y z : ℝ} (a : 0 < x)
    (h : ∀ r : ℝ, 2*r*y ≤ r^2*x+z) : y^2 ≤ x*z := by
  have t := h (y/x)
  field_simp at t
  linarith

theorem bend (d : EvenBox N) (b : 1 ≤ β) (p : i ≠ j) (l s : ℕ)
    {u v : ℕ} (x : 2*u ≤ (N i).val) (y : 2*v ≤ (N i).val)
    (a : 0 < R N β l i j (2*u) s) :
    R N β l i j (u+v) s ^ 2 ≤ R N β l i j (2*u) s * R N β l i j (2*v) s :=
  schwarz a (tangent d b p l s x y)

theorem aligned (d : EvenBox N) (b : 1 ≤ β) (p : i ≠ j) (l : ℕ)
    {u : ℕ} (x : 2*(3*u) ≤ (N i).val)
    (a : 0 < R N β l i j (2*u) (2*u))
    (z : 0 < R N β l i j (2*(2*u)) (2*u)) :
    1 ≤ R N β l i j (2*u) (2*u) * R N β l i j (2*(3*u)) (2*u) /
      R N β l i j (2*(2*u)) (2*u)^2 := by
  rw [one_le_div (by positivity)]
  have h := bend d b p l (2*u) (u:=u) (by omega) x a
  rwa [show u+3*u=2*(2*u) by omega] at h

#print axioms tangent
#print axioms bend
#print axioms aligned

end Reference
end YMCS.Torus.WilsonLoop.Time
