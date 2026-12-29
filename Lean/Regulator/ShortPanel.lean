import ShortExtend
import MaskGrid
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

def normalized (β : ℝ) (K : ℤ) (c : ℝ) (M : Shape) :=
  log (Z M β K).re - count M*c

def Vertical (f : Shape → ℝ) :=
  ∀ (a b : ℕ) {m : ℕ}, 0 < m → AxisTrace (fun n => f (dim (n*m) a b))

lemma length_val {t : ℕ} (p : 0 < t) : (Bridge.Chart.length t).val = t :=
  max_eq_right p

lemma dim_size {n m : ℕ} (a b : ℕ) (p : 0 < m) (u : 0 < n) :
    count (dim (n*m) a b) = n * count (dim m a b) := by
  rw [count_three,count_three]
  change ((Bridge.Chart.length (n*m)).val:ℝ)*_ * _ =
    (n:ℝ)*(((Bridge.Chart.length m).val:ℝ)*_ * _)
  rw [length_val (Nat.mul_pos u p),length_val p,Nat.cast_mul]
  simp only [dim,Matrix.cons_val_zero,Matrix.cons_val_one,mul_assoc]

theorem wilson {β : ℝ} (p : 0 ≤ β) (K : ℤ) (c : ℝ) :
    Vertical (normalized β K c) := by
  intro a b m u x
  obtain ⟨g,t,s⟩ := signed p K a b u (-(count (dim m a b)*c+x))
  refine ⟨g,t,?_⟩
  intro n e
  have y := s n e
  suffices h : exp (normalized β K c (dim (n*m) a b)-n*x) =
      exp (n * -(count (dim m a b)*c+x)) * (Z (dim (n*m) a b) β K).re by
    dsimp only
    rw [h]; exact y
  rw [normalized,dim_size a b u e,sub_sub,
    sub_eq_add_neg,add_comm,exp_add,exp_log (strict_trace _ p K).2]
  congr 2
  ring

end
end YMCS.Torus.ShortTrace
