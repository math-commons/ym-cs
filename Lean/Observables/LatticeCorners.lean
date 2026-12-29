import LatticeCross

/-!
# Four corner errors propagate to an arbitrary larger spatial rectangle
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}

def Corners (β : ℝ) (k : ℤ) (t : ℕ) (ε : ℝ) :=
  ∀ x, x = t ∨ x = 2*t → ∀ y, y = t ∨ y = 2*t → error β k t x y ≤ ε

lemma Corners.nn (h : Corners β k t ε) (p : 0 ≤ β) (q : 2 ≤ t) : 0 ≤ ε :=
  (error_nn p q k t t).trans (h _ (.inl rfl) _ (.inl rfl))

lemma along (q : 2 ≤ t) (d : 0 ≤ ε) (v : (x:ℝ) ≤ K*t)
    {r A B : ℝ} (a : A ≤ ε) (b : B ≤ ε) (f : (t:ℝ)*r ≤ x*(2*A+B)) :
    r ≤ 3*K*ε := by
  have z : 0 < (t:ℝ) := by exact_mod_cast (by omega : 0 < t)
  apply le_of_mul_le_mul_left _ z
  exact f.trans ((mul_le_mul_of_nonneg_left (by linarith : 2*A+B ≤ 3*ε)
    (Nat.cast_nonneg _)).trans ((mul_le_mul_of_nonneg_right v (by positivity)).trans_eq (by ring)))

theorem Corners.cover (h : Corners β k t ε) (p : 0 ≤ β) (q : 2 ≤ t)
    (g : 0 ≤ K) (a : t ≤ x) (b : t ≤ y) (i : (x:ℝ) ≤ K*t) (j : (y:ℝ) ≤ K*t) :
    error β k t x y ≤ 9*K^2*ε := by
  have v := h.nn p q
  have u := along q v j (h _ (.inl rfl) _ (.inl rfl)) (h _ (.inr rfl) _ (.inl rfl))
    (cross_y p q b k t)
  have w := along q v j (h _ (.inl rfl) _ (.inr rfl)) (h _ (.inr rfl) _ (.inr rfl))
    (cross_x p q b k (2*t))
  exact (along q (by positivity) i u w (cross_x p q a k y)).trans_eq (by ring)

theorem Corners.step (h : Corners β k t ε) (p : 0 ≤ β) (q : 2 ≤ t) (f : ε ≤ 1/288) :
    Corners β k (2*t) (82944*ε^2) := by
  intro x i y j
  have b : error β k t x y ≤ 144*ε := by
    simpa only [show (9:ℝ)*4^2 = 144 by norm_num] using
      h.cover p q (by norm_num : (0:ℝ) ≤ 4) (by omega : t ≤ x) (by omega : t ≤ y)
        (by exact_mod_cast (by omega : x ≤ 4*t)) (by exact_mod_cast (by omega : y ≤ 4*t))
  have c : error β k t x y ≤ 1/2 := by linarith
  have a : error β k (2*t) x y ≤ 4*(error β k t x y)^2 :=
    cooled (bare_valid k x y p) q c
  nlinarith only [a,pow_le_pow_left₀ (error_nn p q k x y) b 2]

#print axioms Corners.nn
#print axioms along
#print axioms Corners.cover
#print axioms Corners.step

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
