import TorusStressEntries
/-! The overlapping weight is dominated by the fixed limiting list. This avoids needing an entrywise uniform envelope. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A Z : ι → ℕ → ℝ} {F : ℕ → ℝ} {n : ℕ}

def overlap (X Y : ℕ → ℝ) (j : ℕ) := min (X j) (Y j)

def distanceList (X Y : ℕ → ℝ) := ∑' j, |X j - Y j|

lemma overlap_sum {Y G : ℕ → ℝ} (a : Padded F X) (b : Padded G Y) :
    Summable (overlap X Y) :=
  Summable.of_nonneg_of_le (fun j => le_min (a.1 j) (b.1 j))
    (fun _ => min_le_right _ _) (padded_linear b).summable

lemma distance_total {Y G : ℕ → ℝ} (a : Padded F X) (b : Padded G Y) :
    HasSum (fun j => |X j - Y j|) (F 1 + G 1 - 2 * ∑' j, overlap X Y j) := by
  refine (((padded_linear a).add (padded_linear b)).sub
    ((overlap_sum a b).hasSum.mul_left 2)).congr_fun fun i => ?_
  rcases le_total (X i) (Y i) with e|e
  · rw [overlap,min_eq_left e,abs_of_nonpos (sub_nonpos.mpr e)]
    ring
  rw [overlap,min_eq_right e,abs_of_nonneg (sub_nonneg.mpr e)]
  ring

theorem Moves.overlap (w : Moves l A Z X F) :
    Tendsto (fun i => ∑' j, Stress.overlap (A i) X j) l (𝓝 (F 1)) := by
  have q (j : ℕ) : Tendsto (fun i => Stress.overlap (A i) X j) l (𝓝 (X j)) := by
    simpa only [min_self,Stress.overlap] using (w.entry j).min (tendsto_const_nhds (x:=X j))
  rw [← (padded_linear w.target).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (padded_linear w.target).summable q ?_
  filter_upwards [w.data] with i a j
  rw [Stress.overlap,Real.norm_of_nonneg (le_min (a.1 j) (w.target.1 j))]
  exact min_le_right _ _

end YMCS.Marked.Stress
end
