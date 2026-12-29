import LevelTwo
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

def steps (R : ℝ) : Set ℝ := Set.range fun n : ℕ => (2:ℝ)^n*R

lemma steps_ok (p : 0 < R) : Determines (steps R) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    positivity
  right
  have v : Tendsto (fun n : ℕ => (2:ℝ)^n*R) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const p
  rw [frequently_atTop]
  intro M
  obtain ⟨n,e⟩ := (v.eventually (eventually_ge_atTop M)).exists
  exact ⟨_,e,⟨n,rfl⟩⟩

def dyadic (R : ℝ) (i j n : ℕ) (a : ℝ) : Shape :=
  ![(2:ℕ+)^j * roundSize R a,(2:ℕ+)^n * roundSize R a,(2:ℕ+)^i * roundSize R a]

lemma dyadic_side (p : 0 < R) (i : ℕ) (d : ∀ j, 0 < a j) (s : Tendsto a atTop (𝓝[>] 0)) :
    Tendsto (fun j => a j * ((2:ℕ+)^i * roundSize R (a j)).val) atTop (𝓝 ((2:ℝ)^i*R)) := by
  refine ((round_side d s p).const_mul ((2:ℝ)^i)).congr ?_
  intro j
  simp [mul_left_comm]

lemma dyadic_box (p : 0 < R) (i j n : ℕ) :
    Follows (dyadic R i j n) (cell (2^i*R) (2^j*R) (2^n*R)) := by
  intro a d s
  apply tendsto_pi_nhds.mpr
  intro z
  fin_cases z
  · exact dyadic_side p j d s
  · exact dyadic_side p n d s
  · exact dyadic_side p i d s

end
end YMCS.Torus.ObservationGrid
