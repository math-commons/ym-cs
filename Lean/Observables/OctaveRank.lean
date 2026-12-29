import OctaveFit

/-!
# The square sequence identifies the exact thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

theorem Pins.diagnostics (p : 0 < g) (a : Candidate g k P)
    (u : Pins (Stress.rect P) d R) :
    Tendsto (fun n => delta (box P (scale R n))) atTop (𝓝 0) ∧
    Tendsto (fun n => logB (box P (scale R n))) atTop (𝓝 (log d)) := by
  have q := raw_trace p a
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro w i
    filter_upwards [u.fit q i] with n v
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (unpriced p a (scale_pos u.pos n)).curved.nonneg]
    exact v.1
  apply Metric.tendsto_nhds.mpr
  intro w i
  filter_upwards [u.fit q i] with n v
  rw [Real.dist_eq]
  exact v.2

theorem Pins.stable (p : 0 < g) (a : Candidate g k P)
    (u : Pins (Stress.rect P) d R) (b : ℝ) :
    ∃ L z, 0 < L ∧ Uniform (box (slide P b) L) z (log d) := by
  obtain ⟨v,w⟩ := u.diagnostics p a
  have t := scale_top u.pos
  have f := w.rexp
  rw [exp_log (by exact_mod_cast u.rank : 0 < (d:ℝ))] at f
  obtain ⟨r,_,c⟩ := sequence_stable p a t v
    ((f.eventually (gt_mem_nhds (lt_add_one (d:ℝ)))).mono (fun _ h => h.le))
  obtain ⟨n,h,j⟩ := c.exists
  obtain ⟨z,m,_,_,l⟩ := j b
  have g : Tendsto (fun L : ℝ => logB (box P L)) atTop (𝓝 (log m)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ i
    filter_upwards [l.diagnostics h i] with L y
    rw [Real.dist_eq]
    exact y.2
  have e : log d = log m := tendsto_nhds_unique w (g.comp t)
  exact ⟨_,_,h,by rwa [e]⟩

theorem Pins.result (p : 0 < g) (a : Candidate g k P)
    (u : Pins (Stress.rect P) d R) (b : ℝ) :
    ∃ L, 0 < L ∧ Result (box (slide P b) L) d := by
  obtain ⟨L,z,h,e⟩ := u.stable p a b
  have v : Stable (box (slide P b) L) d := ⟨_,d,u.rank,le_rfl,e⟩
  exact ⟨L,h,v.result (actual_trace p a h b)⟩

theorem Pins.clovers (a : Candidate 1 l P) (u : Pins (Stress.rect P) d R) :
    ∃ α, Ranked l d α := by
  let b := -(P (refPeriod 1)/1^3)
  obtain ⟨L,z,h,j⟩ := u.stable one_pos a b
  obtain ⟨μ,p,k⟩ := j.fast u.rank (actual_trace one_pos a h b)
  have v := ThermalBound.resize h k
  exact ⟨μ/L,certify_rank (Stress.relative_data a).2 u.rank (div_pos p h)
    (fun _ _ m => lower_rate v m.le)⟩

#print axioms Pins.diagnostics
#print axioms Pins.stable
#print axioms Pins.result
#print axioms Pins.clovers

end YMCS.Five.Exterior.Slab.SquareSequence
