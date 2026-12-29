import TorusStressTiny
/-! A late-time lower comparison on the raw signed ratios detects the entire ground multiplicity. -/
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
variable {μ ν ε B K : ℝ}

def keptCount (k : ℤ) (d : ℕ) (x y : ℝ) :=
  ∃ᶠ t : ℝ in atTop, ∃ᶠ q in cutFilter x y t, (d:ℝ)-1/2 ≤ ratioAt k q

lemma kept_iff (f : Replicas.Profile k P) (S : Spectrum (rect P)) (u : 0 < x)
    (v : 0 < y) : keptCount k d x y ↔ d ≤ multiplicity (S.L x y) := by
  have h : HeatList (slice P x y) (S.L x y) := S.heat _ _ u v
  have r := (counted h).effective_limit h
  constructor
  · intro a
    have m : (d:ℝ)-1/2 ≤ multiplicity (S.L x y) := by
      apply ge_of_tendsto_of_frequently r
      exact (a.and_eventually (eventually_gt_atTop 0)).mono
        fun _ b => ge_of_tendsto_of_frequently (doubled_limit f b.2 u v) b.1
    by_contra! t
    have i : (multiplicity (S.L x y):ℝ)+1 ≤ d := by exact_mod_cast t
    linarith
  intro a
  have m : (d:ℝ)-1/2 < multiplicity (S.L x y) :=
    lt_of_lt_of_le (by linarith : (d:ℝ)-1/2 < d) (by exact_mod_cast a)
  refine Eventually.frequently ?_
  filter_upwards [r.eventually (lt_mem_nhds m),eventually_gt_atTop 0] with t b p
  letI : (cutFilter x y t).NeBot := thermal_samples one_pos _ (cell_live p u v)
  exact ((doubled_limit f p u v).eventually (lt_mem_nhds b)).frequently.mono fun _ i => i.le

end YMCS.Marked.Stress
end
