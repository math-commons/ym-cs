import AspectLimit

/-!
# Bound the calibrated cube residual using only ground energies
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

lemma EnergySeries.advance (s : EnergySeries V z R) (p : 0 < R)
    (a : Trace (box P L)) (i : 0 < L) :
    cubeValue P z (3*L) ≤ cubeValue P z L + 108*ground V z L := by
  have w := s.diff_limit p i 1
  rw [one_mul] at w
  exact le_of_tendsto_of_tendsto (s.diff_limit p i 3) (w.add ((s.price p i).const_mul 108))
    ((eventually_ge_atTop 6).mono fun _ q => triple a q)

theorem EnergySeries.cubes (s : EnergySeries V z R) (p : 0 < R)
    (u : 0 < g) (a : Candidate g k P) :
    ∃ B, ∀ n, cubeValue P z (length R n) ≤ B := by
  have w (n) : cubeValue P z (length R (n+1)) + 0 ≤
      cubeValue P z (length R n) + 108*ground V z (length R n) := by
    rw [add_zero,later]
    exact s.advance p (unpriced u a (long p n)) (long p n)
  exact (bounded_sum (X:=fun n => cubeValue P z (length R n)) (Y:=fun _ => 0)
    (fun n => s.cube_nonneg p (long p n)) (fun _ => le_rfl)
    (fun n => mul_nonneg (by norm_num : (0:ℝ) ≤ 108) (s.nn p (long p n)))
    (Summable.mul_left 108 s) w).2

lemma EnergySeries.bill_le (s : EnergySeries V z R) (p : 0 < R)
    (i : 0 < L) (q : 1 ≤ K) :
    cost (box P L) K ≤ ground V z L + cubeValue P z L / K := by
  have y := one_pos.trans_le q
  have w := mul_pos y i
  have b := s.cube_nonneg p w
  have c := s.nn p i
  have t := (heat_estimate V i (le_mul_of_one_le_left i.le q)).2
  rw [cost_eq y,div_le_iff₀ y,add_mul,div_mul_cancel₀ _ y.ne']
  have e := div_nonneg b (sq_nonneg K)
  rw [cubeValue,mul_pow,sub_div,show z*(K^3*L^3)/K^2=z*K*L^3 by field_simp] at e
  simp only [box,one_mul]
  unfold cubeValue ground Stress.rect at *
  linarith only [e,c,t]

#print axioms EnergySeries.advance
#print axioms EnergySeries.cubes
#print axioms EnergySeries.bill_le

end YMCS.Five.Exterior.Slab.AlongTime
