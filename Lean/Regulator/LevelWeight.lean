import LevelMesh
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

/-- The positive part of a decreasing trace-class list. Indexing by ℕ allows
finite as well as infinite spectra. A zero entry contributes nothing. -/
def HeatList (f : ℝ → ℝ) (X : ℕ → ℝ) :=
  (∀ j, 0 ≤ X j) ∧ Antitone X ∧
    ∀ t : ℝ, 0 < t → HasSum (fun j => X j ^ t) (exp (f t))

lemma HeatList.restore (a : HeatList (fun t => f t - t*r) X) :
    HeatList f (fun j => exp r*X j) := by
  refine ⟨fun j => mul_nonneg (exp_pos _).le (a.1 _),
    fun i j e => mul_le_mul_of_nonneg_left (a.2.1 e) (exp_pos _).le,?_⟩
  intro t h
  have u := (a.2.2 t h).mul_left ((exp r)^t)
  have q : ((exp r)^t)*exp (f t-t*r) = exp (f t) := by
    rw [← exp_mul,← exp_add]
    congr 1
    ring
  rw [q] at u
  rw [show (fun j => (exp r * X j)^t) = (fun j => exp r ^ t * X j ^ t) from
    funext fun j => Real.mul_rpow (exp_pos r).le (a.1 j)]
  exact u

end
end YMCS.Torus.ShortTrace
