import AdjacentBound

/-!
# The earlier doubled-time purity controls every future trace ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}


variable {T₁ : Tower α prices g₂ k R 2 2}
open Slab.AlongTime.Window (maximum)

lemma from_mean (p : warm H) (i : 0 < m) (c : 0 ≤ C)
    (v : total H m ≤ C * mean H m ^ m) (j : ℕ) : Pass H m j C := by
  have y := total_pos p i
  have u := mean_pos p i
  refine ⟨y,?_⟩
  rw [Nat.add_comm,pow_add,Nat.add_comm j m]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y.le v j) (pow_nonneg y.le m)).trans ?_
  rw [mul_pow,mul_assoc,← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (pow_nonneg u.le j) y.le) (future p i j) m) (pow_nonneg c j)

theorem from_double (p : warm H) (i : 0 < n) (c : 0 ≤ C)
    (v : total H n ^ 2 ≤ C * total H (n+n)) (j : ℕ) : Pass H (n+n) j C := by
  have k := add_pos i i
  have z := total_pos p k
  apply from_mean p k c
  apply le_of_mul_le_mul_right _ z
  rw [← sq]
  refine (pow_le_pow_left₀ z.le (past p i (le_refl (n+n))) 2).trans ?_
  rw [mul_pow,pow_add,← sq]
  calc
    _ ≤ (mean H (n+n)^n)^2 * (C * total H (n+n)) :=
      mul_le_mul_of_nonneg_left v (sq_nonneg _)
    _ = _ := by ring

#print axioms from_mean
#print axioms from_double

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
