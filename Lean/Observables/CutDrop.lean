import CutBand

/-!
# An upper bound on the cube density difference from three half-time populations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Torus.ObservationGrid Strip.Cutoff LimitRank
open YMCS.Marked
variable {α w : ℕ → ℝ} {g R x y c : ℝ} {k : ℤ} {l r : ℕ} {P : Period → ℝ}
  {X : ℕ → ℝ} {T : Tower α w g k R x y}

variable {F : Box} {f : ℝ → ℝ} {A d : ℝ}

/-- Extend the time once. Only a weak population test at the short end
is needed, even when the first r states have unrelated weights. -/
lemma stretch (h : HeatList f X) (j : 0 < r) (v : 0 < A)
    (b : fraction X r (1/2) ≤ 1 / degree r) :
    (2*A)*f (1/2) - f A ≤ (2*A)*log (degree r) := by
  have t : (0:ℝ) < 1/2 := by norm_num
  have s := mass_ceiling h t b (by rw [div_mul_cancel₀ _ (one_pos.trans_le (degree_one r)).ne']) j
  have q := Real.log_le_log (one_pos.trans_le (mass_one (thermal_list h t))) s
  rw [log_mass h t] at q
  linarith only [mul_le_mul_of_nonneg_left q v.le,log_mass_nn h v]

def spreadCost (A d : ℝ) := 2*((2*A)^2 + 2*A + 1)*d

lemma triple_drop (h : Trace F) (v : 0 < A)
    (a : 2*A*F (1/2) (1/2) (1/2) - F A (1/2) (1/2) ≤ 2*A*d)
    (b : 2*A*F (1/2) A (1/2) - F A A (1/2) ≤ 2*A*d)
    (c : 2*A*F (1/2) A A - F A A A ≤ 2*A*d) :
    A^2*(8*F (1/2) (1/2) (1/2)-F A A A/A^3) ≤ spreadCost A d := by
  have t : (0:ℝ) < 1/2 := by norm_num
  rw [h.turn v t t] at a
  rw [h.turn v v t] at b
  rw [show A^2*(8*F (1/2) (1/2) (1/2)-F A A A/A^3) =
      (8*A^3*F (1/2) (1/2) (1/2)-F A A A)/A by field_simp,div_le_iff₀ v]
  unfold spreadCost
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg A),
    mul_le_mul_of_nonneg_left b v.le,c]

def cap (r : ℕ) := spreadCost (width r) (log (degree r))

lemma cap_nn (r : ℕ) : 0 ≤ cap r := by
  have p := zero_le_one.trans (width_ge r)
  have h := log_nonneg (degree_one r)
  unfold cap spreadCost
  positivity

def AtHalf (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R x y : ℝ) (r : ℕ) :=
  BandShape α w g k R (1/2) x y r (1/degree r)

def Anchors (α w : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) (r : ℕ) :=
  AtHalf α w g k R (1/2) (1/2) r ∧ AtHalf α w g k R (width r) (1/2) r ∧
    AtHalf α w g k R (width r) (width r) r

theorem Anchors.drop (h : Anchors α w g k R r) (a : Profile α w g k P)
    (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < R)
    (u : Trace (box P R)) (d : 0 < r) : cubeDrop (box P R) r ≤ cap r := by
  have v := one_pos.trans_le (width_ge r)
  have t : (0:ℝ) < 1/2 := by norm_num
  have b {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : AtHalf α w g k R x y r) :=
    let z := (u.lists hx hy).choose_spec
    stretch z d v (BandShape.population s a j e q hx hy t z)
  rw [drop_formula]
  exact triple_drop u v (b t t h.1) (b v t h.2.1) (b v v h.2.2)

#print axioms stretch
#print axioms triple_drop
#print axioms cap_nn
#print axioms Anchors.drop

end YMCS.Five.Exterior.Slab.Integrated
