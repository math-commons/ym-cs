import TorusStressDepth
/-! Cutoff tests use only frequent inequalities. Quantify over late physical times before refining at each fixed time. -/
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
variable {A : ℝ → ι → ℝ} {Λ : ℝ → Filter ι}

structure Reads (Λ : ℝ → Filter ι) (A : ℝ → ι → ℝ) (f : ℝ → ℝ) : Prop where
  live : ∀ t, 0 < t → (Λ t).NeBot
  value : ∀ t, 0 < t → Tendsto (A t) (Λ t) (𝓝 (contrast f t))

def PositiveAt (Λ : ℝ → Filter ι) (A : ℝ → ι → ℝ) (t : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ i in Λ t, ε ≤ A t i

def SparseBound (Λ : ℝ → Filter ι) (A : ℝ → ι → ℝ) (μ : ℝ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ t : ℝ in atTop, ∃ᶠ i in Λ t, A t i ≤ C * exp (-μ*t)

theorem Reads.excited (r : Reads Λ A f) (h : HeatList f X) (p : 0 < t) :
    PositiveAt Λ A t ↔ ∃ j, Excited X j := by
  rw [← signal_iff h p]
  letI := r.live t p
  constructor
  · rintro ⟨ε,e,v⟩
    by_contra! m
    obtain ⟨i,c,d⟩ := (v.and_eventually
      ((r.value t p).eventually (gt_mem_nhds (m.trans_lt e)))).exists
    exact d.not_ge c
  intro m
  obtain ⟨ε,e,v⟩ := exists_between m
  exact ⟨ε,e,((r.value t p).eventually (lt_mem_nhds v)).frequently.mono fun _ a => a.le⟩

theorem Reads.bound (r : Reads Λ A f) (h : HeatList f X) :
    SparseBound Λ A μ ↔ Beyond X μ := by
  rw [beyond_iff h]
  constructor
  · rintro ⟨C,p,u⟩
    refine ⟨C,p,(u.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
    rintro t ⟨m,q⟩
    by_contra! b
    obtain ⟨i,c,d⟩ := (m.and_eventually ((r.value t q).eventually (lt_mem_nhds b))).exists
    exact d.not_ge c
  rintro ⟨C,p,u⟩
  refine ⟨C+1,by positivity,(u.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro t ⟨m,q⟩
  letI := r.live t q
  have d := m.trans_lt (mul_lt_mul_of_pos_right (lt_add_one C) (exp_pos _))
  exact ((r.value t q).eventually (gt_mem_nhds d)).frequently.mono fun _ a => a.le

end YMCS.Marked.Stress
end
