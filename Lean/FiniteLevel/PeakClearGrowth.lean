import PeakClearLarge
/-!
# Uniform growth on all radii from two local comparisons and a floor
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}

def growthCost (K b q : ℝ) := max 27 (2*(surfaceCost (1+2*K) (fadeCost b)+2)/q)

lemma growthCost_pos (K b q : ℝ) : 0 ≤ growthCost K b q :=
  le_max_of_le_left (by norm_num)

lemma small_growth (hh : 0 < h) (hs : h ≤ s) (sm : s ≤ 1) (cap : Cap U h)
    (o : Site M) (i : Axis) : h^3*mass (radius h o) s (dual U h i) ≤ 27*s^2 := by
  have u (x : Site M) : ‖dual U h i x‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((norm_le_pi_norm _ _).trans (cap.dual_le hh i))
  have b₀ : mass (radius h o) s (dual U h i) ≤ (zone (radius h o) s).card := by
    refine (sum_le_sum fun x _ => u x).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
  exact ((mul_le_mul_of_nonneg_left b₀ (by positivity : 0 ≤ h^3)).trans
    (zone_card o hh hs)).trans (by linarith only [mul_le_mul_of_nonneg_right sm (sq_nonneg s)])

theorem growth (hk : 0 ≤ K) (hb : 0 < b) (hq : 0 < q)
    (hh : 0 < h) (hs : h ≤ 1) (sm : b*h ≤ 1) (fee : 2*J*h ≤ 1)
    (cap : Cap U h) (link : LinkCap U h b)
    (p : Matched P paths K) (sy : SymmetricForm P h)
    (floor₀ : LocalFloor o h L (4*b) (fadeCost b) q A₀)
    (stable : Holds o h L (4*b) (fadeCost b) U A₀)
    (at₀ : Compares P o h L (4*b) (fadeCost b) J 1 A₀)
    (atU : Compares P o h L (4*b) (fadeCost b) J U A₀)
    (hr : h ≤ R) (fit : 17*r ≤ L) (low : h*r ≤ 1) :
    Quad (radius h o) h R r (growthCost K b q) (dual U h) := by
  intro i s small outer
  rcases le_total s 1 with a|a
  · exact (small_growth hh (hr.trans small) a cap o i).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have e := large_growth (by positivity) hb hq hh hs sm fee cap link (p.coefficients hh)
    sy floor₀ stable at₀ atU a (by linarith only [outer,fit])
    ((mul_le_mul_of_nonneg_left outer hh.le).trans low) i
  exact e.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

#print axioms small_growth
#print axioms growth

end YMCS.Peak.Lattice
