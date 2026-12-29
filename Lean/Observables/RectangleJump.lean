import SinglePopulation

/-!
# Extrapolating a single rectangular pressure loss
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

def factor (A : ℝ) := A/(A-1/4)

lemma factor_pos (e : 1/4 < A) : 0 < factor A :=
  div_pos (by linarith) (by linarith)

lemma jump (h : Trace F) (e : 1/4 < A) (i : 1/4 ≤ x) (j : 1/4 ≤ y)
    (k : A ≤ t) (m : t ≤ L) (b : dens F (1/4) x y ≤ z) :
    z - dens F L x y ≤ factor A * (z - dens F t x y) := by
  have v := Slab.AlongTime.Pressure.thermal h (by norm_num : (0:ℝ) < 1/4)
  have w := v.outer le_rfl i j (e.le.trans k) m
  have q := v.down (e.le.trans k) i j m le_rfl le_rfl
  simp only [id] at w
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (show 0 < A-1/4 by linarith)]
  linarith only [mul_le_mul_of_nonneg_right k (sub_nonneg.mpr q),w,b]

lemma initial (h : Trace F) (a : 1/4 ≤ x) (c : 1/4 ≤ y) (k : 0 < L)
    (q : 0 < p) (g : score (fun t => F t x y) p (1/4) < 1) :
    dens F (1/4) x y - dens F L x y ≤ 64 * log p := by
  have i : 0 < x := by linarith
  have j : 0 < y := by linarith
  obtain ⟨X,w⟩ := h.lists i j
  have u : (0:ℝ) < 1/4 := by norm_num
  have d := log_le_log (one_pos.trans_le (mass_one (thermal_list w u))) (restore w u q g).1
  rw [log_mass w u] at d
  have f := log_mass_nn w k
  have o : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast q)
  have e := mul_le_mul_of_nonneg_right
    (mul_le_mul a c u.le i.le) o
  unfold LimitRank.dens
  field_simp
  linarith only [mul_le_mul_of_nonneg_left d k.le,f,mul_le_mul_of_nonneg_left e k.le]

#print axioms factor_pos
#print axioms jump
#print axioms initial

end YMCS.Five.Exterior.OneSquare.Rectangle
