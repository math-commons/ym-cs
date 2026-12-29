import RankResult
/-! A qualitative converse for the physical scalar candidate. A successful sequence forces convergence at every late real scale. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

namespace LimitRank
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

open Torus.ObservationGrid
variable {g A : ℝ} {k : ℤ} {P : Period → ℝ}

def Along (P : Period → ℝ) :=
  ∃ (L : ℕ → ℝ) (C : ℝ), Tendsto L atTop atTop ∧
    Tendsto (fun i => delta (box P (L i))) atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, exp (logB (box P (L i))) ≤ C

lemma Uniform.diagnostics (l : Uniform (box (slide P b) R) z A) (hR : 0 < R)
    (e : 0 < ε) : ∀ᶠ L : ℝ in atTop, |delta (box P L)| < ε ∧ |logB (box P L)-A| < ε := by
  have v : Tendsto (fun L : ℝ => L/R) atTop atTop := tendsto_id.atTop_div_const hR
  filter_upwards [eventually_gt_atTop 0,v.eventually (l 3 (ε/3) (by linarith))] with L h u
  have p := div_pos h hR
  have i : L/R ∈ Set.Icc (L/R) (3*(L/R)) := ⟨le_rfl,by linarith⟩
  have j : 2*(L/R) ∈ Set.Icc (L/R) (3*(L/R)) := ⟨by linarith,by linarith⟩
  have d : 3*(L/R) ∈ Set.Icc (L/R) (3*(L/R)) := ⟨by linarith,le_rfl⟩
  have m := abs_lt.mp (u _ i _ i _ i)
  have n := abs_lt.mp (u _ i _ i _ d)
  have o := abs_lt.mp (u _ i _ d _ d)
  have q := abs_lt.mp (u _ d _ d _ d)
  have r := abs_lt.mp (u _ j _ j _ j)
  rw [← (pressure_cancel P L b).1,← (pressure_cancel P L b).2]
  simp only [excess,box,delta,logB,one_mul,div_mul_cancel₀ L hR.ne',
    mul_assoc (2:ℝ) (L/R) R,mul_assoc (3:ℝ) (L/R) R,abs_lt] at m n o q r ⊢
  constructor <;> constructor <;> linarith only [m,n,o,q,r,e]

theorem Result.diagnostics (h : Result (box (slide P b) R) r) (hR : 0 < R) :
    ∃ d : ℕ, 0 < d ∧ d ≤ r ∧
      Tendsto (fun L : ℝ => delta (box P L)) atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ => exp (logB (box P L))) atTop (𝓝 (d:ℝ)) := by
  obtain ⟨_,d,_,i,j,_,l,_⟩ := h
  have a : Tendsto (fun L : ℝ => logB (box P L)) atTop (𝓝 (log d)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [l.diagnostics hR e] with L p
    rw [Real.dist_eq]; exact p.2
  refine ⟨d,i,j,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε e
    filter_upwards [l.diagnostics hR e] with L p
    rw [Real.dist_eq,sub_zero]; exact p.1
  simpa only [exp_log (by exact_mod_cast i : (0:ℝ) < d)] using a.rexp

theorem criterion_iff (hg : 0 < g) (w : Candidate g k P) (b : ℝ) :
    Along P ↔ ∃ (R : ℝ) (r : ℕ), 0 < R ∧ Result (box (slide P b) R) r := by
  constructor
  · rintro ⟨L,C,l,a,u⟩
    obtain ⟨r,_,v⟩ := sequence_stable hg w l a u
    obtain ⟨i,p,q⟩ := v.exists
    exact ⟨L i,r,p,(q b).result (actual_trace hg w p b)⟩
  rintro ⟨R,r,p,h⟩
  obtain ⟨d,_,_,a,u⟩ := h.diagnostics p
  exact ⟨fun n => n,(d:ℝ)+1,tendsto_natCast_atTop_atTop,a.comp tendsto_natCast_atTop_atTop,
    ((u.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by linarith :
      (d:ℝ) < d+1))).mono fun _ e => e.le⟩

end LimitRank

end Exterior
end YMCS.Five
end
