import SpanAspect
/-!
# One spatial telescope from three short-time mass bounds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}
open Arc FiveBox FiveBox.CapSignal

def ceiling (r : ℕ) := log ((r:ℝ)+1/64)

lemma segment (a : Short F r (aspect n/4)) (p : r ≤ L) (q : 0 < L)
    (l : depth r L ≤ n) (i : Endpoint L x) (j : Endpoint L y) :
    F 1 x y - F L x y / L ≤ ceiling r := by
  obtain ⟨X,w⟩ := a.trace.lists (one_pos.trans_le (i.interval q).1)
    (one_pos.trans_le (j.interval q).1)
  have b := log_le_log (one_pos.trans_le (mass_one (thermal_list w one_pos)))
    (line_mass a p q l i j w)
  rw [log_mass w one_pos,one_mul] at b
  have m : 0 < (L:ℝ) := Nat.cast_pos.mpr q
  have v : log (X 0) ≤ F L x y / L := (le_div_iff₀' m).mpr (log_mass_nn w m)
  exact (sub_le_sub_left v _).trans b

def Chain (A B D E s q : ℝ) :=
  A-B/s ≤ q ∧ B-D/s ≤ q ∧ D-E/s ≤ q

theorem links (a : Short F r (aspect n/4)) (p : r ≤ L) (q : 0 < L) (l : depth r L ≤ n) :
    Chain (F 1 1 1) (F 1 1 L) (F 1 L L) (F L L L) L (ceiling r) := by
  have u : Endpoint L 1 := .inl rfl
  have v : Endpoint L (L:ℝ) := .inr rfl
  have h : 0 < (L:ℝ) := by positivity
  have b := segment a p q l u u
  have d := segment a p q l u v
  rw [a.trace.turn h one_pos one_pos,a.trace.turn one_pos h one_pos] at b
  rw [a.trace.turn h one_pos h,a.trace.turn h h one_pos] at d
  exact ⟨b,d,segment a p q l v v⟩

lemma Chain.bounds {A B D E : ℝ} (w : Chain A B D E s d) (p : 1 ≤ s) (u : 0 ≤ d) :
    A - E/s^3 ≤ d + 2*d/s ∧ B - E/s^2 ≤ d + 2*d/s ∧ D - E/s ≤ d + 2*d/s := by
  have i := zero_lt_one.trans_le p
  have v : D - E/s ≤ d := w.2.2
  have b : B - E/s^2 ≤ d + d/s := by
    linarith only [w.2.1,div_le_div_of_nonneg_right v i.le,
      show (D-E/s)/s = D/s-E/s^2 by field_simp]
  have h : B - E/s^2 ≤ 2*d := by linarith only [b,div_le_self u p]
  have a := div_le_div_of_nonneg_right h i.le
  rw [show (B-E/s^2)/s = B/s-E/s^3 by field_simp] at a
  have y := div_nonneg u i.le
  rw [mul_div_assoc] at a
  simp only [mul_div_assoc]
  exact ⟨by linarith only [w.1,a],by linarith only [b,y],by linarith only [v,y]⟩

#print axioms segment
#print axioms links
#print axioms Chain.bounds
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
