import PeakBallInterior
/-!
# Use the square-root radius for the translated first differences
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}

theorem Interior.bounce_le (f : Interior F o h K) (hh : 0 < h) (hk : 0 ≤ K)
    (hr : 0 < r) (h₀ : h ≤ r^2) (hi : r ≤ 1) (hy : Hops h (6*r^2) y) :
    localNorm h o (6*r^2) (bounce y (F i)) ≤ gain K*r^3*√r := by
  have sm : r^2 ≤ r := by nlinarith
  have d := f.shifted r hr h₀ hi y hy (12*K*r^2*√r)
    (fun j => f.jump (i:=j) hh hk (h₀.trans sm) hi hy sm) i
  have j' : 12*K*r^2*√r/r ≤ 12*K*r*√r := le_of_eq (by field_simp)
  rw [bounce_eq,local_neg]
  refine (hy.neg.jump_le hh (by positivity) d (by linarith only [sm,hr])).trans ?_
  calc
    _ ≤ 2*(6*r^2)*(K*(r*√r + 12*K*r*√r)) := by gcongr
    _ = _ := by unfold gain; ring

lemma bounce_price (hk : 0 ≤ K) (ha : 0 < a) :
    (gain K*(√a)^3*√(√a))^2 ≤ a^3*(2*gain K*fourth a)^2 := by
  have e : (gain K*(√a)^3*√(√a))^2 = a^3*(gain K*fourth a)^2 := by
    rw [mul_pow,mul_pow,← pow_mul,mul_comm (3:ℕ),pow_mul,Real.sq_sqrt ha.le]
    unfold fourth
    ring
  rw [e]
  have h₁ := gain_pos hk
  have h₂ := fourth_nonneg a
  gcongr
  linarith

theorem Interior.second (f : Interior F o h K) (hh : 0 < h) (hk : 0 ≤ K)
    (hs : s ≤ 1) : Second (F i) o h s (gain K) := by
  intro n hn a y hy
  have p : 0 < (n:ℝ)*h := by positivity
  have e := Real.sq_sqrt p.le
  have d := f.bounce_le (i:=i) hh hk (Real.sqrt_pos_of_pos p)
    (by rw [e]; exact le_mul_of_one_le_left hh.le (by exact_mod_cast hn))
    (by simpa using Real.sqrt_le_sqrt (a.trans hs)) (y:=y) (by rw [e]; exact hy)
  rw [e] at d
  rw [← physical_sq hh]
  exact (pow_le_pow_left₀ (local_nonneg hh _ _ _) d 2).trans (bounce_price hk p)

#print axioms Interior.bounce_le
#print axioms Interior.second

end YMCS.Peak.Lattice
