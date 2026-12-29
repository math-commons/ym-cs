import RankDensity
/-! The finite test itself forces finite pressure. Nested dyadic intervals control the bulk term and the full residual. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {S : Spectrum F} {T : ℝ}

lemma reach_one (r n : ℕ) : (1:ℝ) ∈ reachSet r n :=
  ⟨le_rfl,by linarith [(degree_one r).trans (reach_lower r n)]⟩
lemma reach_two (r n : ℕ) : (2:ℝ) ∈ reachSet r n :=
  ⟨by norm_num,by linarith [(degree_one r).trans (reach_lower r n)]⟩

lemma log_degree (r : ℕ) : 0 ≤ log (degree r) := log_nonneg (degree_one r)

lemma Expanding.double (h : Expanding S r T) (hT : 0 < T)
    (a : x ∈ reachSet r n) (b : y ∈ reachSet r n) :
    let l := side T n
    2*F l (x*l) (y*l) - F (2*l) (x*l) (y*l) ≤ 2*log (degree r) := by
  have t := side_pos hT n
  have w := S.heat _ _ (mul_pos (reach_pos a) t) (mul_pos (reach_pos b) t)
  have u := Real.log_le_log (one_pos.trans_le (mass_one (thermal_list w t))) (h.bounds hT a b).1
  rw [log_mass w t] at u
  have v := log_mass_nn w (show 0 < 2*side T n by positivity)
  dsimp only at u v ⊢
  linarith only [u,v]

lemma Expanding.cubes (h : Expanding S r T) (hT : 0 < T) (n : ℕ) :
    let l := side T n
    8*F l l l - F (2*l) (2*l) (2*l) ≤ 14*log (degree r) := by
  have t := side_pos hT n
  have a := h.double hT (reach_one r n) (reach_one r n)
  have b := h.double hT (reach_two r n) (reach_one r n)
  have c := h.double hT (reach_two r n) (reach_two r n)
  have d : 0 < 2*side T n := by positivity
  simp only [one_mul] at a b
  rw [S.tr.turn d t t] at a
  rw [S.tr.turn d d t] at b
  dsimp only
  linarith only [a,b,c]

lemma nested_limits (a b : ℕ → ℝ) (ha : Monotone a) (hb : Antitone b)
    (h : ∀ n, a n ≤ b n) : ∃ z, ∀ n, a n ≤ z ∧ z ≤ b n := by
  have w (i j : ℕ) : a i ≤ b j :=
    (ha (le_max_left i j)).trans ((h _).trans (hb (le_max_right i j)))
  refine ⟨⨅ n, b n,fun n => ⟨le_ciInf (w n),ciInf_le ?_ n⟩⟩
  exact ⟨a 0,by rintro _ ⟨j,rfl⟩; exact w _ _⟩

def excess (F : Box) (z : ℝ) : Box := fun t x y => F t x y - z*(t*x*y)

def Bulk (F : Box) (r : ℕ) (T z : ℝ) :=
  ∀ n : ℕ, excess F z (side T n) (side T n) (side T n) ∈ Set.Icc 0 (2*log (degree r))

theorem Expanding.pressure (h : Expanding S r T) (hT : 0 < T) : ∃ z, Bulk F r T z := by
  let l := side T
  let a := fun n => (F (l n) (l n) (l n) - 2*log (degree r)) / (l n*l n*l n)
  let b := fun n => dens F (l n) (l n) (l n)
  have u (n) : 0 < l n := side_pos hT n
  have i : Monotone a := by
    refine monotone_nat_of_le_succ fun n => ?_
    have e : l (n+1) = 2*l n := side_succ T n
    have v := u n
    unfold a
    rw [e,div_le_div_iff₀ (by positivity) (by positivity)]
    have p := h.cubes hT n
    change 8*F (l n) (l n) (l n) - F (2*l n) (2*l n) (2*l n) ≤ _ at p
    linarith only [mul_le_mul_of_nonneg_right p (show 0 ≤ l n*l n*l n by positivity)]
  have j : Antitone b := by
    refine antitone_nat_of_succ_le fun n => ?_
    have v : l n ≤ l (n+1) := by rw [show l (n+1) = 2*l n from side_succ T n]; linarith [u n]
    exact dens_anti S.tr (u n) (u n) (u n) v v v
  obtain ⟨z,k⟩ := nested_limits a b i j (fun n => div_le_div_of_nonneg_right
    (sub_le_self _ (by linarith [log_degree r])) (by have := u n; positivity))
  refine ⟨z,fun n => ?_⟩
  have v := u n
  have d : 0 < l n*l n*l n := by positivity
  have m := (div_le_iff₀ d).mp (k n).1
  have g := (le_div_iff₀ d).mp (k n).2
  change F (l n) (l n) (l n) - z*(l n*l n*l n) ∈ Set.Icc _ _
  exact ⟨sub_nonneg.mpr g,by linarith only [m]⟩

end LimitRank

end Exterior
end YMCS.Five
end
