import PriceDouble
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}

lemma lengthen (a₀ : Spectrum f) (a₁ : Spectrum h) (x₀ : 0 < x) (y₀ : 0 < y)
    (t₀ : 0 < t)
    (z : ∀ r : ℝ, 0 < r → r ≤ 8*t/9 → f (cell r x y) = h (cell r x y)) :
    f (cell t x y) = h (cell t x y) := by
  let v := fun b : Bool => if b then f else h
  have w (b : Bool) : Spectrum (v b) := by cases b; exact a₁; exact a₀
  have m (r : ℝ) (e : 0 < r) (q : r ≤ 8*t/9) : regular (fun b => v b (cell r x y)) :=
    equal_regular (z r e q)
  have e := ShortTrace.extend (l := 9) (r := 1) (G := (⊤ : Filter Bool))
    (Z := fun j b n => v b (cell (n*(t/(9*((9^j:ℕ):ℝ)))) x y))
    (by decide) (by decide)
    (fun j => step_time t₀ x₀ y₀ w m (by positivity : 0 < (9:ℕ)^j))
  exact regular_equal e

theorem along_axis (a₀ : Spectrum f) (a₁ : Spectrum h) (x₀ : 0 < x) (y₀ : 0 < y)
    (b : 0 < R)
    (z : ∀ r : ℝ, 0 < r → r < R → f (cell r x y) = h (cell r x y)) :
    ∀ t : ℝ, 0 < t → f (cell t x y) = h (cell t x y) := by
  have s (n : ℕ) : ∀ t : ℝ, 0 < t → t < (9/8:ℝ)^n*R → f (cell t x y) = h (cell t x y) := by
    induction n with
    | zero => simpa using z
    | succ n g =>
      intro t u v
      rw [pow_succ',mul_assoc] at v
      exact lengthen a₀ a₁ x₀ y₀ u (fun r p q => g _ p (by linarith only [v,q]))
  have d := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 9/8 by norm_num)).atTop_mul_const b
  intro t q
  obtain ⟨n,m⟩ := (d.eventually (eventually_gt_atTop t)).exists
  exact s n t q m

end
end YMCS.Torus.ObservationGrid
