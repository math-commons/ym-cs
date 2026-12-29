import GroundWindowValue

/-!
# A bound on the heat mass and ground variation forces stable rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

lemma covered (V : Spectrum (Stress.rect P)) (p : 0 < L) (b : 1 ≤ K) :
    cubeValue P (Pressure.pressure (Stress.rect P)) L ≤ ticket V K L ∧
    extra P (Pressure.pressure (Stress.rect P)) K L ≤ ticket V K L := by
  have w := ground_control V p
  have c := (heat_estimate V p (le_mul_of_one_le_left p.le b)).2
  have y := mul_le_mul_of_nonneg_left w.2 (zero_le_one.trans b)
  have a := le_mul_of_one_le_left w.1 b
  rw [ticket,entropy_eq V p]
  unfold ground at a y
  unfold cubeValue extra LimitRank.excess coefficient
  exact ⟨by linarith only [a,y],by linarith only [c,y]⟩

lemma ticket_two (V : Spectrum (Stress.rect P)) (p : 0 < L) (b : 1 ≤ K)
    (w : ticket V K L ≤ cap r) : Two (box P L) r K := by
  have a := covered V p b
  have t := one_pos.trans_le b
  have y := cube_nn V (mul_pos t p)
  rw [Two,cube_difference P L (Pressure.pressure (Stress.rect P)) t,
    value_identity P L (Pressure.pressure (Stress.rect P)) t]
  exact ⟨(sub_le_self _ (div_nonneg y (by positivity))).trans (a.1.trans w),
    (sub_le_self _ (div_nonneg y (by positivity))).trans (a.2.trans w)⟩

theorem Budget.ground (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (V : Spectrum (Stress.rect P)) (u : 0 < L) (q : 0 < r) (w : ticket V K L ≤ cap r) :
    Stable (Stress.rect P) r :=
  b.certify p a u q (ticket_two V u (by linarith only [b.wide]) w)

#print axioms covered
#print axioms ticket_two
#print axioms Budget.ground

end YMCS.Five.Exterior.Slab.AlongTime.Window
