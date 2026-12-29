import CornerTransfer
/-!
# The large-volume limits of the normalized traces are powers of the eventual integer
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}
variable {P : Period → ℝ} {G : ℕ → Logs}
open Plateau (whole cut)

open LimitRank

lemma relative_eq (P : Period → ℝ) (R : ℝ) (h : 0 < L) (a b c : ℕ) :
    value (sample (relative P R) R) L (a,b,c) = value (sample P R) L (a,b,c) := by
  simp only [value,slope,sample,relative,Slab.shift_box,Slab.shifted,vol]
  congr 1
  field_simp
  ring

lemma along (g : Uniform (Stress.rect P) z p) (u : 0 < a) (v : 0 < b) (w : 0 < c) :
    Tendsto (fun R => sample P R (a,b,c) - z * R^3 * vol (a,b,c)) atTop (𝓝 p) := by
  refine Metric.tendsto_nhds.mpr fun ε h => ?_
  filter_upwards [g ((a:ℝ)+b+c) ε h,eventually_ge_atTop (0:ℝ)] with R t i
  have inside {d : ℕ} (r : 0 < d) (k : d ≤ a+b+c) :
      (d:ℝ)*R ∈ Set.Icc R (((a:ℝ)+b+c)*R) := by
    refine ⟨le_mul_of_one_le_left i (by exact_mod_cast r),?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) i
  have q := t _ (inside u (by omega)) _ (inside v (by omega)) _ (inside w (by omega))
  simp only [LimitRank.excess,Stress.rect] at q
  rw [Real.dist_eq]
  simp only [sample,Five.box,vol]
  rwa [show z*R^3*((a:ℝ)*b*c) = z*((a*R)*(b*R)*(c*R)) by ring]

theorem integer_limit (g : Uniform (Stress.rect P) z (log d)) (h : 0 < L)
    (u : 0 < a) (v : 0 < b) (w : 0 < c) :
    Tendsto (fun R => value (sample (relative P R) R) L (a,b,c)) atTop
      (𝓝 (exp (log d - (log d / (L:ℝ)^3) * vol (a,b,c)))) := by
  have s := along g u v w
  have t := along g h h h
  have k := (s.sub ((t.div_const ((L:ℝ)^3)).mul_const (vol (a,b,c)))).rexp
  refine k.congr' (Eventually.of_forall fun R => ?_)
  dsimp only
  rw [relative_eq P R h,value,slope]
  simp only [vol]
  congr 1
  field_simp
  ring

#print axioms relative_eq
#print axioms along
#print axioms integer_limit
end YMCS.Marked.FiniteLevel.Corner
