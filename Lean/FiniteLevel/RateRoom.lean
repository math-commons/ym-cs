import RateBounds
/-!
# A common allowance for the two spatial stretches
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
structure Room (a q E v : ℝ) : Prop where
  pos : 0 ≤ v
  small : E ≤ 1/8
  base : q^2*v ≤ E
  power : (q^2*v)^(a-1) ≤ E

lemma Room.down (h : Room a q E v) (i : 1 < a) (b : 0 ≤ u) (c : u ≤ v) :
    Room a q E u :=
  ⟨b,h.small,(mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans h.base,
    (rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left c (sq_nonneg _))
      (sub_nonneg.mpr i.le)).trans h.power⟩

lemma edge (i : 1 < a) (j : 1 ≤ s) (k : 1 ≤ q) (u : Valid v)
    (b : q*v ≤ E) (c : (q*v)^(a-1) ≤ E) (e : E ≤ 1/8)
    (g : s ≤ q*(1-2*E)) : powerPair a (q*v) ≤ powerPair (a*s) v := by
  have z := u.1
  have h : Valid (q*v) := ⟨mul_nonneg (zero_le_one.trans k) z,by linarith⟩
  have r := one_pos.trans i
  exact (log_le_log_iff (power_pos h _) (power_pos u _)).mp <|
    (upper h i.le b c).trans ((show -a*(q*v)*(1-2*E) ≤ -(a*s)*v by
      linarith only [mul_le_mul_of_nonneg_left g (mul_nonneg r.le z)]).trans
      (lower u (mul_nonneg r.le (zero_le_one.trans j))))

lemma Room.edges (h : Room a q E v) (i : 1 < a) (j : 1 ≤ s) (k : 1 ≤ q)
    (g : s ≤ q*(1-2*E)) :
    Valid v ∧ Valid (q*v) ∧ Valid (q^2*v) ∧
    powerPair a (q*v) ≤ powerPair (a*s) v ∧
    powerPair a (q^2*v) ≤ powerPair (a*s) (q*v) := by
  have v0 := h.pos
  have p := zero_le_one.trans k
  have m := le_mul_of_one_le_left v0 k
  have n : q*v ≤ q^2*v := mul_le_mul_of_nonneg_right (le_self_pow₀ k (by decide)) v0
  have y : q^2*v < 1 := by linarith only [h.base,h.small]
  have u : Valid v := ⟨v0,m.trans_lt (n.trans_lt y)⟩
  have x : Valid (q*v) := ⟨by positivity,n.trans_lt y⟩
  have f := (rpow_le_rpow (by positivity) n (sub_nonneg.mpr i.le)).trans h.power
  refine ⟨u,x,⟨by positivity,y⟩,edge i j k u (n.trans h.base) f h.small g,?_⟩
  have t : q*(q*v) = q^2*v := by ring
  rw [← t]
  exact edge i j k x (t.le.trans h.base) (by rw [t]; exact h.power) h.small g

#print axioms Room.down
#print axioms edge
#print axioms Room.edges
end YMCS.Marked.FiniteLevel.Rectangle.Quant
