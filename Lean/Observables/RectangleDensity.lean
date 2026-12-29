import RectangleJump

/-!
# Two spatial increases in the appropriate cyclic order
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

def ceiling (A : ℝ) (p : ℕ) := factor A * (factor A * (64 * log p))

lemma cubic (h : Trace F) (e : 1/4 < A) (i : A ≤ x) (j : A ≤ y) (k : x ≤ L) (m : y ≤ L)
    (q : 0 < p) (g : score (fun t => F t x y) p (1/4) < 1) :
    dens F (1/4) x y - dens F L L L ≤ ceiling A p := by
  have u : (0:ℝ) < 1/4 := by norm_num
  have a := e.le.trans i
  have b := e.le.trans j
  have c := a.trans k
  have r := u.trans_le a
  have s := u.trans_le b
  have l := u.trans_le c
  have d := initial h a b l q g
  have f := (factor_pos e).le
  have z := dens_anti h u r s le_rfl k m
  cases le_total x y with
  | inl v =>
    have w := jump h e b c i k (dens_anti h u r s le_rfl v m)
    rw [dens_turn h r s l] at w
    have t := jump h e c c j m z
    rw [dens_turn h s l l] at t
    exact t.trans (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left d f)) f)
  | inr v =>
    have w := jump h e c a j m (dens_anti h u r s le_rfl k v)
    rw [← dens_turn h l r s] at w
    have t := jump h e c c i k z
    rw [dens_turn h r l l,dens_turn h l r l] at t
    exact t.trans (mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_left d f)) f)

theorem rectangular_density (h : Trace F) (e : 1/4 < A) (i : A ≤ x) (j : A ≤ y)
    (q : 0 < p) (g : score (fun t => F t x y) p (1/4) < 1) :
    dens F (1/4) x y - pressure F ≤ ceiling A p := by
  have m := bulk h (by norm_num : (0:ℝ) < 1/4)
  refine le_of_tendsto (m.1.const_sub _) ?_
  filter_upwards [eventually_ge_atTop x,eventually_ge_atTop y] with L k t
  exact cubic h e i j k t q g

theorem upper (h : Trace F) (e : 1/4 < A) (i : A ≤ x) (j : A ≤ y)
    (q : 0 < p) (g : score (fun t => F t x y) p (1/4) < 1)
    (v : 1/4 ≤ t) (b : x ≤ B) (c : y ≤ C) :
    adjusted F t B C ≤ ceiling A p * (t*B*C) := by
  have u : (0:ℝ) < 1/4 := by norm_num
  have k := u.trans (e.trans_le i)
  have l := u.trans (e.trans_le j)
  have m := (sub_le_sub (dens_anti h u k l v b c) le_rfl).trans (rectangular_density h e i j q g)
  have d := mul_pos (mul_pos (u.trans_le v) (k.trans_le b)) (l.trans_le c)
  exact sub_le_iff_le_add.mpr (by
    simpa only [add_mul] using (div_le_iff₀ d).mp (sub_le_iff_le_add.mp m))

#print axioms cubic
#print axioms rectangular_density
#print axioms upper

end YMCS.Five.Exterior.OneSquare.Rectangle
