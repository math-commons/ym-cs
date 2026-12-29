import AspectChain

/-!
# The successive two-size comparison converges to the logarithm of rank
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

def run (P : Period → ℝ) (R : ℝ) (i : ℕ) :=
  Stress.rect P (periodAt R i) (length R i) (length R i)
def measure (P : Period → ℝ) (R : ℝ) (i : ℕ) :=
  (54 * run P R i - run P R (i+1)) / 53

lemma measure_excess (P : Period → ℝ) (R z : ℝ) (i : ℕ) :
    measure P R i = (54 * extra P z (ratio i) (length R i) -
      extra P z (ratio (i+1)) (length R (i+1))) / 53 := by
  simp only [measure,run,periodAt,extra,LimitRank.excess,later,twice]
  ring

lemma drop_measure (P : Period → ℝ) (u : 0 < R) (i : ℕ) :
    drop R (pressure P R) i = (53/54) * (measure P R i / ratio i) := by
  have a := long u i
  have t := ratio_pos i
  simp only [measure,run,drop,fall,pressure,LimitRank.dens,periodAt,later,twice]
  field_simp
  ring

theorem measure_limit (h : Trace (Stress.rect P)) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) (u : 0 < R) :
    Tendsto (measure P R) atTop (𝓝 (log d)) := by
  obtain ⟨V⟩ := spectra h
  have w := long_converge V q v u
  have t := ((w.const_mul 54).sub (w.comp (tendsto_add_atTop_nat 1))).div_const 53
  rw [show (54*log d-log d)/53 = log d by ring] at t
  exact t.congr fun i => (measure_excess P R z i).symm

lemma measure_nn (h : Trace (Stress.rect P)) (u : 0 < R) (i : ℕ) :
    0 ≤ measure P R i := by
  have v := drop_nn u (pressure_anti h u) i
  rw [drop_measure P u,mul_nonneg_iff_of_pos_left (by norm_num),
    le_div_iff₀ (ratio_pos i),zero_mul] at v
  exact v

#print axioms measure_excess
#print axioms drop_measure
#print axioms measure_limit
#print axioms measure_nn

end YMCS.Five.Exterior.Slab.AlongTime
