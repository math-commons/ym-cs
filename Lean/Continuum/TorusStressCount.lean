import TorusStressRankWindow
/-! The ground multiplicity is determined at each shape. In a moving family it cannot increase above the value at the limit shape. -/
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
variable {A : ι → ℕ → ℝ} {F : ι → ℝ → ℝ}

def multiplicity (X : ℕ → ℝ) :=
  if m : ∃ d, Edge X d then m.choose else 0

lemma counted (h : HeatList f X) : Edge X (multiplicity X) := by
  have v := edge_exists h
  rw [multiplicity,dif_pos v]
  exact v.choose_spec

structure HeatFamily (l : Filter ι) (F : ι → ℝ → ℝ) (A : ι → ℕ → ℝ)
    (f : ℝ → ℝ) (X : ℕ → ℝ) : Prop where
  base : HeatList f X
  lists : ∀ᶠ i in l, HeatList (F i) (A i)
  limits : ∀ t, 0 < t → Tendsto (fun i => F i t) l (𝓝 (f t))

lemma HeatFamily.approx (w : HeatFamily l F A f X) (p : 0 < t) :
    Tendsto (fun i => effective (F i) t) l (𝓝 (effective f t)) :=
  Real.continuous_exp.continuousAt.tendsto.comp
    (((w.limits t p).const_mul 2).sub (w.limits (2*t) (by positivity)))

theorem HeatFamily.ceiling (w : HeatFamily l F A f X) :
    ∃ t, 0 < t ∧ ∀ᶠ i in l, effective (F i) t < (multiplicity X:ℝ) + 1/2 := by
  have d := (counted w.base).effective_limit w.base
  obtain ⟨t,a,b⟩ := ((d.eventually (gt_mem_nhds
    (lt_add_of_pos_right _ (by norm_num : (0:ℝ)<1/2)))).and (eventually_gt_atTop 0)).exists
  exact ⟨t,b,(w.approx b).eventually (gt_mem_nhds a)⟩

theorem HeatFamily.upper (w : HeatFamily l F A f X) :
    ∀ᶠ i in l, multiplicity (A i) ≤ multiplicity X := by
  obtain ⟨t,p,a⟩ := w.ceiling
  filter_upwards [a,w.lists] with i v h
  have d := ((counted h).mass_lower h p).trans (effective_ge h p)
  have m : (multiplicity (A i):ℝ) < (multiplicity X:ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast m)

end YMCS.Marked.Stress
end
