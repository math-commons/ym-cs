import RejectCover
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ : ℝ}

variable {a : Cut l M} {f : Test (fine l M)} {g : Test M}

lemma free_good (r : Run W X Y) (h : W.good) : X.good := by
  induction r with
  | start => exact h
  | step _ _ hs ih => exact Laws.holds ih _ hs

theorem three_tests {f g k : Test M} {u z : ℝ} (p : ∀ U, f.w U ≤ g.w U + k.w U + u)
    (i : Integrable F (prior M)) (h : ∀ U, 0 ≤ F U)
    (j : (∫ U, F U ∂prior M) = z) (a : 0 < z) :
    (∫ U, F U*f.w U ∂prior M) / z ≤
    (∫ U, F U*g.w U ∂prior M) / z + (∫ U, F U*k.w U ∂prior M) / z + u := by
  have m := g.weight i
  have b := k.weight i
  have d := i.mul_const u
  have t := integral_mono (f.weight i) ((m.add b).add d) (fun U => by
    simp only [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (p U) (h U))
  rw [integral_add' (m.add b) d,integral_add' m b,integral_mul_const,j] at t
  refine (div_le_div_of_nonneg_right t a.le).trans_eq ?_
  rw [add_div,add_div,mul_div_cancel_left₀ _ a.ne']

variable {A J : Laws (fine l M)} {R S : ℝ}
theorem Covers.rare (e : Covers a f g ρ) (p : 0 ≤ s) (u : Run W A J)
    (h : W.good) (w : W.positive) (b : f.rare W A R)
    (d : g.rare W (A.out (Cut.whole l M) p) S)
    (j : exp (-R) + exp (-S) + noiseCost M s ρ ≤ exp (-D)) :
    (a.fail p).rare W A D := by
  rw [Test.rare,Test.empty,Test.pair] at d
  have x := free_good u h
  exact ⟨(three_tests (e.back p) A.ie (fun U => (x U).left) u.totals.2.1 w.1).trans
      ((add_le_add_left (add_le_add b.1 d.1) _).trans j),
    (three_tests (e.back p) A.ip (fun U => (x U).right) u.totals.2.2 w.2).trans
      ((add_le_add_left (add_le_add b.2 d.2) _).trans j)⟩

end
end YMCS.Torus.Vacuum.Forest
