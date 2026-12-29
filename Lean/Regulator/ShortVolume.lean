import ShortRect
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

variable {ι : Type*} {G : Filter ι} {z : ι → ℕ → ℝ}

open Bridge.Chart
open Vacuum.Forest (count)
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial ( input_count input_size)
variable {l : ℕ+} {B V : ℝ} {β c : ι → ℝ} {K : ℤ}
  {M : Shape} {D : ι → ℕ} {h : ℕ} {w : ι → Shape → ℝ}

def rate (l : ℕ+) (r : ℕ) := (l.val:ℝ) / ((l.val-r:ℕ):ℝ)

lemma rate_gt {r : ℕ} (q : 0 < r) (a : r < l.val) : 1 < rate l r := by
  unfold rate
  rw [one_lt_div (by exact_mod_cast Nat.sub_pos_of_lt a : (0:ℝ) < (l.val-r:ℕ))]
  exact_mod_cast (show l.val-r < l.val by omega)

lemma fits {r t : ℕ} (a : r < l.val)
    (g : count M < rate l r * V * ((l.val:ℝ)^h)^3)
    (u : 0 < t) (b : t ≤ (l.val-r)*l.val^j) :
    count (box M t (l.val^(j+1))) < V * ((l.val:ℝ)^(h+(j+1)))^3 := by
  have p : (0:ℝ) < (l.val-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt a
  have w : (t:ℝ) ≤ ((l.val-r:ℕ):ℝ)*(l.val:ℝ)^j := by exact_mod_cast b
  have x := Vacuum.Forest.count_pos M
  rw [rate,div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ p] at g
  rw [box_count M u (by positivity),Nat.cast_pow,pow_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w
    (sq_nonneg _)) x.le).trans_lt ?_
  have y := mul_lt_mul_of_pos_right g (show 0 < (l.val:ℝ)^j*((l.val:ℝ)^(j+1))^2 by positivity)
  convert y using 1 <;> rw [pow_succ] <;> ring

def traceAt (l : ℕ+) (D : ι → ℕ) (w : ι → Shape → ℝ) (h : ℕ) (M : Shape) :=
  fun i => w i (inputGrid l (D i - h) M)

def Below (l : ℕ+) (D : ι → ℕ) (w : ι → Shape → ℝ) (G : Filter ι) (V : ℝ) :=
  ∀ h M, count M < V*((l.val:ℝ)^h)^3 → Settles G (traceAt l D w h M)

def scan (l : ℕ+) (D : ι → ℕ) (w : ι → Shape → ℝ) (h : ℕ) (M : Shape) (j : ℕ) :=
  fun i t => w i (box M (l.val^(D i-(h+(j+1)))*t) (l.val^(D i-h)))

end
end YMCS.Torus.ShortTrace
