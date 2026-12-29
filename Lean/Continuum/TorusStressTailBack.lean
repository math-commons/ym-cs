import TorusStressLateTime
/-! Exponential decay of the whole tail at a single cutoff forces the corresponding one-step inequality, with no loss in exponent. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}

lemma raw_tail_floor (k : ℤ) (q : Mesh 1) (d : ℕ) (p : 2 ≤ n) :
    unitWeight (direct k q) d ^ n ≤ rawTail k q d n := by
  have a := (summable_nat_add_iff d).mpr (normalize_sum (direct_list k q) p).summable
  simpa only [zero_add,rawTail] using
    a.le_tsum 0 (fun i _ => pow_nonneg (direct_bounds k q (i+d)).1 _)

theorem LateBound.suppression (b : LateBound k d μ C q) : suppressed k d μ q := by
  rw [suppressed,← div_le_iff₀ (direct_list k q).top]
  by_contra! h
  have r : 1 < unitWeight (direct k q) d / exp (-μ*q.a) := (one_lt_div (exp_pos _)).mpr h
  have g := tendsto_pow_atTop_atTop_of_one_lt r
  have u : Tendsto (fun n : ℕ => q.a*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop q.pos
  obtain ⟨n,v,s,t⟩ := ((g.eventually (eventually_gt_atTop (C * exp (2*μ)))).and
    ((u.eventually (eventually_ge_atTop 2)).and (eventually_ge_atTop 2))).exists
  rw [div_pow,lt_div_iff₀ (pow_pos (exp_pos _) n),← exp_nat_mul,mul_assoc,← exp_add] at v
  rw [show 2*μ+n*(-μ*q.a) = -μ*(q.a*n-2) by ring] at v
  exact v.not_ge ((raw_tail_floor k q d t).trans (b n s).1)

lemma Near.tube {G : Mesh 1 → Prop} (a : Near V G) : Tube V G := by
  obtain ⟨ε,p,d⟩ := a
  refine ⟨ε,p,fun w e q b => ?_⟩
  rw [Prod.dist_eq,max_lt_iff] at b
  have v : dist q.a (0:ℝ) < ε := b.1
  rw [Real.dist_eq,sub_zero,abs_of_pos q.pos] at v
  have r := (dist_pi_lt_iff p).mp b.2
  exact d w e q v (by rw [Prod.dist_eq,max_lt_iff]; exact ⟨r 0,r 1⟩)

end YMCS.Marked.Stress
end
