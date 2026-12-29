import SinglePower

/-!
# A square pressure estimate for unrestricted thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}

open LimitRank Slab.AlongTime.Pressure

/-- The first and second time readings on a square with half-unit sides. -/
def price (F : Box) := 2 * F (1/4) (1/2) (1/2) - F (1/2) (1/2) (1/2)

/-- Widen a long side with the same short-side density as a common ceiling. -/
lemma leading (a : Trace F) (i : 1/2 ≤ x) (j : 1/2 ≤ y) (k : 1/2 ≤ t) :
    dens F (1/4) (1/2) (1/2) - dens F t x y ≤
    2 * (dens F (1/4) (1/2) (1/2) - dens F (1/2) x y) := by
  have q := Slab.AlongTime.Pressure.thermal a (show (0:ℝ) < 1/4 by norm_num)
  have l : (1:ℝ)/4 ≤ 1/2 := by norm_num
  have e := q.outer le_rfl (l.trans i) (l.trans j) l k
  simp only [id] at e
  linarith only [e,q.down le_rfl l l le_rfl i j]

theorem square_density (a : Trace F) :
    dens F (1/4) (1/2) (1/2) - pressure F ≤ 64 * price F := by
  have q := bulk a (show (0:ℝ) < 1/2 by norm_num)
  refine le_of_tendsto (q.1.const_sub _) ?_
  filter_upwards [eventually_ge_atTop (1/2:ℝ)] with v k
  have l := leading a le_rfl le_rfl k
  have m := leading a k le_rfl k
  have n := leading a k k k
  have g : (0:ℝ) < 1/2 := by norm_num
  have d := g.trans_le k
  rw [dens_turn a d g g] at l
  rw [dens_turn a d d g] at m
  have e : dens F (1/4) (1/2) (1/2) - dens F (1/2) (1/2) (1/2) = 8 * price F := by
    unfold LimitRank.dens price
    ring
  linarith only [e,l,m,n]

def adjusted (F : Box) := excess F (pressure F)

lemma shifted (w : HeatList f X) (z : ℝ) :
    HeatList (fun t => f t - t*z) (fun j => X j / exp z) := by
  refine ⟨fun j => div_nonneg (w.1 _) (exp_pos _).le,fun i j e =>
    div_le_div_of_nonneg_right (w.2.1 e) (exp_pos _).le,?_⟩
  intro t p
  simp_rw [div_rpow (w.1 _) (exp_pos _).le,← exp_mul,exp_sub,mul_comm z t]
  exact (w.2.2 _ p).div_const _

theorem adjusted_trace (a : Trace F) : Trace (adjusted F) := by
  constructor
  · intro t x y i j k
    simp only [adjusted,excess,a.turn i j k]
    ring
  intro x y i j
  obtain ⟨Y,w⟩ := a.lists i j
  refine ⟨fun j => Y j / exp (pressure F*x*y),?_⟩
  have e : (fun t => adjusted F t x y) =
      (fun t => F t x y - t*(pressure F*x*y)) := by
    funext t
    unfold adjusted excess
    ring
  rw [e]
  exact shifted w _

lemma adjusted_nn (a : Trace F) (i : 0 < t) (j : 0 < x) (k : 0 < y) :
    0 ≤ adjusted F t x y :=
  sub_nonneg.mpr ((le_div_iff₀ (by positivity : 0 < t*x*y)).mp (pressure_le a i j k))

theorem adjusted_upper (a : Trace F) (i : 1/4 ≤ t) (j : 1/2 ≤ x) (k : 1/2 ≤ y) :
    adjusted F t x y ≤ 64 * price F * (t*x*y) := by
  have p : (0:ℝ) < 1/4 := by norm_num
  have q : (0:ℝ) < 1/2 := by norm_num
  have m := (sub_le_sub (dens_anti a p q q i j k) le_rfl).trans (square_density a)
  have e := mul_pos (mul_pos (p.trans_le i) (q.trans_le j)) (q.trans_le k)
  exact sub_le_iff_le_add.mpr (by
    simpa only [add_mul] using (div_le_iff₀ e).mp (sub_le_iff_le_add.mp m))

#print axioms leading
#print axioms square_density
#print axioms shifted
#print axioms adjusted_trace
#print axioms adjusted_nn
#print axioms adjusted_upper

end YMCS.Five.Exterior.OneSquare
