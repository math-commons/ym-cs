import ParityGreen
import SlopeSign

/-!
# A positive comparison line for the parity-odd clover

The multiplier here is the local centered derivative divided by the
lattice Laplacian, with one averaging filter per axis. Only its coefficient
is taken from the Wilson bubble. This file does not identify the full
lattice phase Hessian with this multiplier.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
open Fourier (filterAt omega omega_nn)
open YMCS.Terminal.Band.SlopeSign
variable {N n m : ℕ}

def slice (N n : ℕ) (u : ℕ × ℕ) :=
  filterAt N u.1 * filterAt N u.2 * gradient (omega N u.1 + omega N u.2) N n

def kernel (N n : ℕ) := (n:ℝ)^2 * ((∑ u ∈ box N, slice N n u) / (N:ℝ)^2)

def response (g : ℝ) (N n : ℕ) := g * slope / 4 * kernel N n

def floorValue (g : ℝ) := g * slope / 4 * (exp (-12) / (16 * 8^2))

lemma floor_pos {g : ℝ} (hg : 0 < g) : 0 < floorValue g := by
  have := slope_pos
  unfold floorValue
  positivity

lemma filter_nn (N k : ℕ) : 0 ≤ filterAt N k := by
  unfold filterAt omega
  linarith [lap_le ((k:ℝ)/N)]

lemma slice_nn (a : 2 ≤ n) (b : 4*n ≤ N) (u : ℕ × ℕ) : 0 ≤ slice N n u := by
  have v := add_nonneg (omega_nn N u.1) (omega_nn N u.2)
  have w : 0 ≤ small (omega N u.1 + omega N u.2) := by
    rcases v.eq_or_lt with e|e
    · rw [← e]; norm_num [small,discriminant]
    exact (small_pos e).le
  exact mul_nonneg (mul_nonneg (filter_nn _ _) (filter_nn _ _))
    ((by positivity : 0 ≤ small (omega N u.1 + omega N u.2)^n / 4).trans (lower v a b))

lemma strip_lower (a : 2 ≤ n) (b : 4*n ≤ N) (t : (n:ℝ)*((m:ℝ)/N) = 1/8)
    {u : ℕ × ℕ} (h : Band ((m:ℝ)/N) ((u.1:ℝ)/N) ((u.2:ℝ)/N)) :
    exp (-12)/16 ≤ slice N n u := by
  have r : (2:ℝ) ≤ n := by exact_mod_cast a
  have v : (m:ℝ)/N ≤ 1/16 := by
    linarith only [t,mul_le_mul_of_nonneg_right r h.pos.le]
  have small₁ : (u.1:ℝ)/N ≤ 1/8 := by linarith [h.upper]
  have f : 1/2 ≤ filterAt N u.1 := by
    have w := pow_le_pow_left₀ (h.pos.le.trans h.lower) small₁ 2
    unfold filterAt omega
    linarith only [w,quadratic ((u.1:ℝ)/N)]
  have q : 1/2 ≤ filterAt N u.2 := h.filter
  have line : exp (-12)/4 ≤ gradient (omega N u.1 + omega N u.2) N n :=
    (div_le_div_of_nonneg_right (power_lower h t.le) (by norm_num : (0:ℝ) ≤ 4)).trans
      (lower h.mass.le a b)
  have w := mul_le_mul f q (by norm_num) (filter_nn N u.1)
  refine le_trans ?_ (mul_le_mul w line (by positivity) (mul_nonneg (filter_nn _ _) (filter_nn _ _)))
  exact le_of_eq (by ring)

/-- The estimate is independent both of the mesh and of the aspect ratio. -/
theorem kernel_lower (e : N = 8*m*n) (hm : 0 < m) (a : 2 ≤ n) :
    exp (-12) / (16 * 8^2) ≤ kernel N n := by
  have q : 8*m ≤ N := e.symm ▸ Nat.le_mul_of_pos_right _ (by omega : 0 < n)
  have p : 0 < N := by omega
  have b : 4*n ≤ N := by
    rw [e]
    exact Nat.mul_le_mul_right n (by omega : 4 ≤ 8*m)
  have t := ratio e p
  have f : ∑ _ ∈ strip m, exp (-12)/16 ≤ ∑ u ∈ box N, slice N n u :=
    (sum_le_sum fun u hu => strip_lower a b t (member p hm q hu)).trans
      (sum_le_sum_of_subset_of_nonneg (strip_le (by omega : 2*m ≤ N)) fun u _ _ => slice_nn a b u)
  rw [sum_const,strip_size,nsmul_eq_mul,Nat.cast_mul] at f
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right f (by positivity : 0 ≤ (N:ℝ)^2)) (by positivity : 0 ≤ (n:ℝ)^2))
  refine le_of_eq ?_
  calc
    exp (-12) / (16 * 8^2) = ((1:ℝ)/8)^2 * (exp (-12)/16) := by ring
    _ = _ := by rw [← t]; ring

theorem response_lower {g : ℝ} (hg : 0 < g) (e : N = 8*m*n) (hm : 0 < m) (a : 2 ≤ n) :
    floorValue g ≤ response g N n :=
  mul_le_mul_of_nonneg_left (kernel_lower e hm a)
    (div_pos (mul_pos hg slope_pos) (by norm_num : (0:ℝ) < 4)).le

#print axioms floor_pos
#print axioms slice_nn
#print axioms kernel_lower
#print axioms response_lower
end YMCS.Marked.FiniteLevel.MixedUV.Axial.Odd
end
