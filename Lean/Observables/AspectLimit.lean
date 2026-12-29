import AspectBulk

/-!
# The distant comparison tends to the ground energy correction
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

lemma scaled_density (P : Period → ℝ) (p : 0 < L) (q : 0 < K) :
    dens (box P L) K K K = dens (Stress.rect P) (K*L) (K*L) (K*L) * L^3 := by
  unfold LimitRank.dens box Stress.rect
  field_simp

lemma price_identity (P : Period → ℝ) (p : 0 < L) (q : 0 < K) :
    cost (box P L) K =
      (dens (Stress.rect P) (K*L) L L - dens (Stress.rect P) (K*L) (K*L) (K*L))*L^3 := by
  rw [cost_eq q]
  simp only [LimitRank.dens,box,Stress.rect,one_mul]
  field_simp

lemma EnergySeries.price (s : EnergySeries V z R) (p : 0 < R) (i : 0 < L) :
    Tendsto (cost (box P L)) atTop (𝓝 (ground V z L)) := by
  rw [ground_eq V z i]
  have g := tendsto_id.atTop_mul_const i
  refine ((((time_limit V i).comp g).sub ((s.bulk p).comp g)).mul_const (L^3)).congr' ?_
  exact (eventually_gt_atTop 0).mono fun K q => (price_identity P i q).symm

lemma EnergySeries.reference_limit (s : EnergySeries V z R) (p : 0 < R) (i : 0 < L) :
    Tendsto (fun K => dens (box P L) K K K) atTop (𝓝 (z*L^3)) := by
  have g := tendsto_id.atTop_mul_const i
  exact (((s.bulk p).comp g).mul_const (L^3)).congr'
    ((eventually_gt_atTop 0).mono fun K q => (scaled_density P i q).symm)

def cubeValue (P : Period → ℝ) (z L : ℝ) :=
  Stress.rect P L L L - z*L^3

lemma EnergySeries.cube_nonneg (s : EnergySeries V z R) (p : 0 < R) (i : 0 < L) :
    0 ≤ cubeValue P z L := by
  have a := s.lower p i i i
  unfold LimitRank.dens at a
  rw [le_div_iff₀ (by positivity)] at a
  unfold cubeValue
  linarith only [a]

theorem EnergySeries.diff_limit (s : EnergySeries V z R) (p : 0 < R) (i : 0 < L)
    (x : ℝ) :
    Tendsto (fun K => diff (box P L) K x x x) atTop (𝓝 (cubeValue P z (x*L))) := by
  have u := (s.reference_limit p i).mul_const (x*x*x)
  have w := u.const_sub (box P L x x x)
  rw [show box P L x x x - z*L^3*(x*x*x) = cubeValue P z (x*L) by
    unfold box cubeValue Stress.rect;ring] at w
  exact w

#print axioms scaled_density
#print axioms price_identity
#print axioms EnergySeries.price
#print axioms EnergySeries.reference_limit
#print axioms EnergySeries.cube_nonneg
#print axioms EnergySeries.diff_limit

end YMCS.Five.Exterior.Slab.AlongTime
