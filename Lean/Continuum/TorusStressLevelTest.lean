import TorusStressLowerCount
/-! Distinguish separation above a low band from separation above the true ground value on all large spatial regions. -/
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

def growing (A : ℝ → ℝ → Prop) :=
  ∀ K : ℝ, 1 ≤ K → ∀ᶠ B : ℝ in atTop,
    ∀ x ∈ Set.Icc B (K*B), ∀ y ∈ Set.Icc B (K*B), A x y

def commonRate (k : ℤ) :=
  ∃ ν : ℝ, 0 < ν ∧ growing (fun x y => SparseBound (cutFilter x y) (fun _ => cutSignal k) ν)

def largeSplit (S : Spectrum (rect P)) (z : ℝ) (d : ℕ) (μ : ℝ) :=
  ∀ K : ℝ, 1 ≤ K → ∀ᶠ B : ℝ in atTop,
    ∀ x ∈ Set.Icc B (K*B), ∀ y ∈ Set.Icc B (K*B),
      Split (S.L x y) d B (z*(x*y)) (pref d*exp (-μ*B)) μ

lemma split_small (p : 0 < μ) (a : 0 < ν) (d : ℕ) :
    ∀ᶠ B : ℝ in atTop, 108*(pref d * exp (-μ*B)) < (ν/2)^2 := by
  have h := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.const_mul_atTop p))).const_mul (pref d)).const_mul 108
  rw [mul_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by positivity : (0:ℝ)<(ν/2)^2))] with B q
  simpa only [Function.comp_apply,id_eq,neg_mul] using q

lemma gap_needs_count (f : Replicas.Profile k P) (S : Spectrum (rect P)) (p : 0 < d)
    (a : 0 < μ) (v : largeSplit S z d μ) (r : commonRate k) :
    growing (keptCount k d) := by
  obtain ⟨ν,i,w⟩ := r
  intro K g
  filter_upwards [v K g,w K g,split_small a i d,eventually_ge_atTop 1] with B h j m b x e y l
  have c := one_pos.trans_le (b.trans e.1)
  have t := one_pos.trans_le (b.trans l.1)
  have u := S.heat _ _ c t
  exact (kept_iff f S c t).mpr
    (locked u (h _ e _ l) p b i m (((cut_reads f c t).bound u).mp (j _ e _ l)))

end YMCS.Marked.Stress
end
