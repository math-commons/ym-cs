import PlateauCount
/-!
# From discarded mass to normalized exterior probability
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
theorem tail_fraction (w : HeatList f X) :
    fraction X r 1 = (∑' i, X (i+r))/exp (f 1) := by
  have z := w.top
  rw [fraction,tail,mass,(thermal_sum w one_pos).tsum_eq]
  simp_rw [Exterior.thermal,rpow_one]
  rw [tsum_div_const,div_div_div_cancel_right₀ z.ne']

lemma Tail.bound (a : Tail X ε) (w : HeatList f X) (h : X r < 1/2) :
    ∑' i, X (i+r) ≤ ε := by
  obtain ⟨b,q,j⟩ := a
  have g (i : ℕ) : X (i+r) = small (X (i+r)) :=
    (if_pos ((w.2.1 (Nat.le_add_left r i)).trans_lt h)).symm
  rw [show (fun i => X (i+r)) = (fun i => small (X (i+r))) from funext g]
  exact (Summable.tsum_le_tsum_of_inj (fun i => i+r) (fun _ _ e => Nat.add_right_cancel e)
    (fun i _ => small_nn (w.1 i)) (fun _ => le_rfl)
    ((summable_nat_add_iff r).mpr q.summable) q.summable).trans (q.tsum_eq.le.trans j)

theorem Band.population (a : Band (fun t => F t x y) r B δ K) (o : 0 < r)
    (l : 3 ≤ B) (p : 0 ≤ δ) (q : δ ≤ 1/128) :
    probExterior F r (x,y) ≤ 2*δ^K := by
  obtain ⟨X,w,b⟩ := a.heat
  have g := a.flat.count w l q
  have j : 1 ≤ (r:ℝ) := by exact_mod_cast o
  have u : 1/2 ≤ exp (F 1 x y) := by
    linarith only [j,q,(abs_le.mp (a.flat 1 ⟨le_rfl,by linarith⟩)).1]
  refine (prob_tail (F:=F) (u:=(x,y)) w r).trans ?_
  rw [tail_fraction w,div_le_iff₀ (exp_pos _)]
  refine (b.bound w g).trans ?_
  linarith only [mul_le_mul_of_nonneg_left u (pow_nonneg p K)]

theorem Band.score (a : Band (fun t => F t x y) r B δ K) (o : 0 < r)
    (l : 3 ≤ B) (p : 0 ≤ δ) (q : δ ≤ 1/128) :
    OneSquare.score (fun t => F t x y) (r+1) 1 ≤ degree r ^ (r+1) * (2*δ^K) := by
  rw [OneSquare.score,degree_cast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [mul_one]
  exact a.population o l p q

#print axioms tail_fraction
#print axioms Tail.bound
#print axioms Band.population
#print axioms Band.score
end YMCS.Marked.FiniteLevel.Plateau
