import AnchoredLayers
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Degrees
open Real Metric YMCS.Ward.Path
variable {J : Type} {p : J → Site M × Axis} {u : J → ℝ} {L C G μ : ℝ}
variable {P : Series J} {m : J →₀ ℕ}

open YMCS.SeriesGradient

lemma fifth (j : ℕ) : multiplier j ≤ 1000000*((j:ℝ)+1)^5 := by
  have q := pow_le_pow_left₀ (by positivity)
    (show (2:ℝ)*(6*(j+1)+2)+1 ≤ 17*(j+1) by linarith [Nat.cast_nonneg (α := ℝ) j]) 3
  unfold multiplier
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg _)) ?_
  linarith only [show 0 ≤ ((j:ℝ)+1)^5 by positivity]

def fifthWeight (G μ : ℝ) (j : ℕ) :=
  (1000000 * G * exp μ) * (((j+1:ℕ):ℝ)^5 * exp (-μ * (j+1:ℕ)))

def energyPrice (G μ : ℝ) := ∑' j, fifthWeight G μ j

lemma dominates (j : ℕ) (a : 0 ≤ G) :
    weights G μ j * multiplier j ≤ fifthWeight G μ j := by
  refine (mul_le_mul_of_nonneg_left (fifth j) (mul_nonneg (exp_pos _).le a)).trans_eq ?_
  rw [fifthWeight]
  push_cast
  rw [show -μ*((j:ℝ)+1) = -(μ*j) + -μ by ring,exp_add,exp_neg]
  field_simp
  rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]

theorem finite_cost (a : 0 ≤ G) (b : 0 < μ) (R : ℕ) :
    loading (weights G μ) R ≤ energyPrice G μ := by
  have m := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 5 b)
  have h : Summable (fifthWeight G μ) := m.mul_left _
  exact (sum_le_sum (s := range R) (fun j _ => dominates (μ := μ) j a)).trans
    (h.sum_le_tsum _ (fun j _ => by unfold fifthWeight; positivity))

def assembled {g : Site M → Field M → ℂ} {F : Field M → ℂ}
    (s : ∀ V, Small r V → F V = ∑ x, g x V)
    (e : ∀ x, Taylor (g x) x r C L μ) (a : C ≤ G*r^2) (b : C*L^2 ≤ G)
    (p : 0 ≤ G) (u : 0 < μ) (k : 0 < r) (h : roomier M R) :
    LocalSum F r (energyPrice G μ) R (weights G μ) :=
  ⟨g,s,fun x => (e x).layers R a b,k,h,fun _ => mul_nonneg (exp_pos _).le p,
    finite_cost p u R⟩
end Fold

end
end YMCS.Torus.Vacuum.Forest
