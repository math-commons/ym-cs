import LoopSmall
/-!
# Perimeter cost for transferring unrestricted signed Wilson insertions through the cutoff
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.Cost SiteCut.MomentCap

lemma one_link (x : Site N) (i : Dir) : PathCost (fun U => (links U).U x i) 1 := by
  rcases i with ⟨j,b⟩
  cases b
  · exact link (x,j)
  exact (link (x-Pi.single j 1,j)).inv

theorem path_cost (x : Site N) (p : List Dir) :
    PathCost (fun U => (links U).along x p) (2^p.length) := by
  induction p generalizing x with
  | nil => rw [List.length_nil,pow_zero]; exact onePath N
  | cons i p ih =>
    have a := (one_link x i).join (ih (x + (links (1:Field N)).shift i))
    rw [one_mul] at a
    rw [List.length_cons,pow_succ']
    exact a

theorem Contour.cost (C : Contour N) : Cost C.value (2^C.word.length) := by
  have h := (path_cost C.point C.word).direct.tr.mul (scalar N (2:ℂ)⁻¹)
  have a : 2 * (2:ℝ)^C.word.length * ‖(2:ℂ)⁻¹‖ = 2^C.word.length := by
    rw [norm_inv]
    norm_num
    ring
  rw [a] at h
  unfold Contour.value hol
  simpa only [div_eq_mul_inv] using h

theorem Contour.compare {β : ℝ} {k : ℤ} {m n : ℕ}
    (C : Contour N) (h : Ready N β k m n) :
    ‖regular β k (radiusAt m β) C.value - expectation β k C.value‖ ≤
      4 * residue (request n β) * 2^C.word.length :=
  h.all _ _ C.cost

theorem Spatial.regular_bound {β r : ℝ} {l : ℕ} (C : Spatial N) (d : EvenBox N)
    (b : C.balanced) (p : 0 < r) :
    ‖regular β l r (fun U => C.value U - 1)‖ ≤ (C.word.length:ℝ)^4 * (2*r) := by
  obtain ⟨q,w⟩ := d 2
  have e : (N 2).val = Wall.twice (q+1) + 1 := by
    rw [w]
    unfold endIndex Wall.twice
    omega
  have t := normalized e l β r (f:=fun X => C.eval X - 1) (C.cont.sub continuous_const)
    (by positivity : 0 ≤ (C.word.length:ℝ)^4 * (2*r)) (Spatial.small e l β r C b p)
  simpa only [C.actual] using t

#print axioms one_link
#print axioms path_cost
#print axioms Contour.cost
#print axioms Contour.compare
#print axioms Spatial.regular_bound

end YMCS.Torus.WilsonLoop
