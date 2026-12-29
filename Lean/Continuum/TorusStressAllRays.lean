import TorusStressRescaledForce
/-! Use the uniform large-volume asymptotic on every fixed ray of shapes. -/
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
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}
variable {S : Spectrum (rect P)} {d : ℕ}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {r : ℕ} {A : ℝ}

lemma ray_excess (u : Uniform D z A) (a : 0 < t) (b : 0 < x) (c : 0 < y) :
    Tendsto (fun R : ℝ => excess D z (t*R) (x*R) (y*R)) atTop (𝓝 A) := by
  let m := min t (min x y)
  let M := max t (max x y)
  have p : 0 < m := by unfold m; positivity
  have g : Tendsto (fun R : ℝ => m*R) atTop atTop := tendsto_id.const_mul_atTop p
  refine Metric.tendsto_nhds.mpr ?_
  intro ε e
  filter_upwards [g.eventually (u (M/m) ε e),eventually_gt_atTop 0] with R w r
  rw [Real.dist_eq]
  have f (s : ℝ) (i : m ≤ s) (j : s ≤ M) : s*R ∈ Set.Icc (m*R) (M/m*(m*R)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact ⟨mul_le_mul_of_nonneg_right i r.le,mul_le_mul_of_nonneg_right j r.le⟩
  exact w _ (f t (min_le_left _ _) (le_max_left _ _))
    _ (f x ((min_le_right _ _).trans (min_le_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _)))
    _ (f y ((min_le_right _ _).trans (min_le_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)))

lemma pressure_ray (u : Uniform (rect P) z A) (p : 0 < t) (b : 0 < x) (c : 0 < y) :
    Tendsto (fun R : ℝ => pressure P (cell t x y) (1/R)) atTop (𝓝 (A-t*x*y*A)) := by
  have m := ray_excess u p b c
  have n := ray_excess u one_pos one_pos one_pos
  refine (m.sub (n.const_mul (t*x*y))).congr fun R => ?_
  simp only [LimitRank.excess,pressure,rect,Fin.prod_univ_three,one_div,div_inv_eq_mul]
  have f : (fun j => cell t x y j * R) = cell (t*R) (x*R) (y*R) := by
    funext i
    fin_cases i <;> rfl
  have h : (fun _ : Axis => R) = cell R R R := by
    funext i
    fin_cases i <;> rfl
  rw [f]
  simp only [one_mul,show cell t x y 0 = x from rfl,show cell t x y 1 = y from rfl,
    show cell t x y 2 = t from rfl,h]
  ring

end YMCS.Marked.Stress
end
