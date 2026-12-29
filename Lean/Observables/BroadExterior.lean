import BroadCost

/-!
# The exterior moment on rectangles exponentially wider than the thermal time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

def width (d : ℕ) (s t : ℝ) := exp (s*t) * degree d * t

lemma width_ge (d : ℕ) (v : 0 ≤ s) (i : 0 < t) : t ≤ width d s t :=
  le_mul_of_one_le_left i.le (one_le_mul_of_one_le_of_one_le
    (one_le_exp (mul_nonneg v i.le)) (degree_one d))

lemma under (j : 0 < d) (i : 0 < t) (v : 0 < μ) : allowance d μ t < 1 := by
  have h := (allowance_pos d μ t).le
  exact ((le_mul_of_one_le_left h (cost_one d)).trans
    (le_mul_of_one_le_left (mul_nonneg (cost_pos _).le h) (cost_one d))).trans_lt
    (allowance_small j v i)

theorem exterior (l : Family F d M R) (j : 0 < d) (k : 0 < R)
    (v : 0 ≤ s) (a : 0 < μ) (e : charge d*s ≤ d*(M-μ))
    (u : R ≤ t) (b : x ∈ Set.Icc R (width d s t)) (c : y ∈ Set.Icc R (width d s t))
    (σ : Spectrum F) :
    Exterior.u (thermal (σ.L x y) t) (d+1) ≤ allowance d μ t := by
  have i := k.trans_le u
  obtain ⟨n,m,f⟩ := exists_nat_pow_near (one_le_exp (mul_nonneg v i.le)) (by norm_num : (1:ℝ)<2)
  have p := price i m e
  have w := large (div_pos k i) ((div_le_one i).mpr u) j i (allowance_pos ..).le
    (p.trans_lt (under j i a)) (l t u σ)
  have h {z : ℝ} (q : z ∈ Set.Icc R (width d s t)) :
      z/t ∈ Set.Icc (R/t) (2*(2^n * degree d)) := by
    refine ⟨div_le_div_of_nonneg_right q.1 i.le,(div_le_iff₀ i).mpr (q.2.trans ?_)⟩
    rw [pow_succ'] at f
    rw [width,← mul_assoc 2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f.le
      (zero_le_one.trans (degree_one d))) i.le
  have g := w _ (h b) _ (h c)
  rw [Spectrum.value,div_mul_cancel₀ x i.ne',div_mul_cancel₀ y i.ne'] at g
  exact g.trans p

#print axioms width_ge
#print axioms under
#print axioms exterior

end YMCS.Five.Exterior.Broad
