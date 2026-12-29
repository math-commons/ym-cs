import GroundAcquisition

/-!
# Joint zero-temperature and zero-spacing limit of the signed comparison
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

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil
open MeasureTheory Torus.Rigid Cyclic
open Stress (leafLog bareList bare_valid)
variable {β : ℝ} {D : ℕ → ℝ} {N : Shape}
variable {ι : Type*} {H : Filter ι} {M : ι → Mesh 1} {time : ι → ℕ}

lemma late_reading (f : Replicas.Profile k Q) (W : Spectrum (Stress.rect Q)) (u : 0 < L)
    (v : Tendsto M H (base 1 L)) (a : Tendsto (fun i => (M i).a*time i) H atTop) :
    Tendsto (fun i => comparison k (M i) (time i) - groundCost k (M i)) H (𝓝 0) := by
  have t : Tendsto (fun i => factorAt (M i) (time i)) H (𝓝 0) :=
    (((length_at L 0).comp v).div_atTop a).congr fun i => (factor_identity ..).symm
  have b := t.mul ((initial_converges f W u).comp v)
  have c := (t.mul (((initial_converges f W (mul_pos (by norm_num : (0:ℝ) < 3) u)).comp
    ((enlarged_limit L).comp v)).div_const 9)).neg
  rw [zero_mul] at b
  rw [zero_mul,neg_zero] at c
  have y := ((length_at L 2).comp v).const_mul 3
  have e : ∀ᶠ i in H, ((enlarged (M i)).sides 2).val ≤ time i := by
    filter_upwards [y.eventually (gt_mem_nhds (lt_add_one _)),
      a.eventually (eventually_ge_atTop (3*L+1))] with i r w
    exact (long_initial ..).mpr (le_trans (le_of_lt r) w)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' c b ?_ ?_
  · filter_upwards [e] with i h
    dsimp only [Function.comp_apply]
    linarith only [(comparison_bounds k (M i) h).1]
  filter_upwards [e] with i h
  dsimp only [Function.comp_apply]
  linarith only [(comparison_bounds k (M i) h).2]

theorem joint_limit (f : Replicas.Profile k Q) (W : Spectrum (Stress.rect Q)) (u : 0 < R)
    (n : ℕ) (v : Tendsto M H (base 1 (length R n)))
    (a : Tendsto (fun i => (M i).a*time i) H atTop) :
    Tendsto (fun i => comparison k (M i) (time i)) H (𝓝 (variation W R n)) := by
  have y := (late_reading f W (long u n) v a).add ((ground_cost_limit f W u n).comp v)
  rw [zero_add] at y
  exact y.congr fun i => sub_add_cancel ..

#print axioms late_reading
#print axioms joint_limit

end YMCS.Five.Exterior.Slab.AlongTime
