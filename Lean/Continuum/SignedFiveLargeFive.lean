import SignedFiveLargeExcess
/-! Both diagnostic limits as the physical base size grows. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
open Five.Exterior.LimitRank
variable {z A : ℝ}
theorem large_five (h : Uniform (Five.box P s) z A) :
    Tendsto (fun L => Five.delta (Five.box P (L*s))) atTop (𝓝 0) ∧
    Tendsto (fun L => Real.exp (Five.logB (Five.box P (L*s)))) atTop (𝓝 (Real.exp A)) := by
  have b := uniform_read h Five.b1 Five.b1 Five.b1
  have c := uniform_read h Five.b1 Five.b1 Five.b3
  have d := uniform_read h Five.b1 Five.b3 Five.b3
  have e := uniform_read h Five.b3 Five.b3 Five.b3
  have f := uniform_read h Five.b2 Five.b2 Five.b2
  have m := ((((b.add (c.const_mul 3)).add (d.const_mul 3)).add e).div_const 8).sub f
  have i := ((b.const_mul 3).sub c).div_const 2
  rw [show (A+3*A+3*A+A)/8-A = 0 by ring] at m
  rw [show (3*A-A)/2 = A by ring] at i
  constructor
  · refine m.congr fun L => ?_
    simp only [Five.delta,bulk_read]
    ring
  apply Tendsto.rexp
  refine i.congr fun L => ?_
  simp only [Five.logB,bulk_read]
  ring

def finiteRank (P : Period → ℝ) (r : ℕ) := ∃ s : ℝ, 0 < s ∧ Result (Five.box P s) r

lemma unslide (P : Period → ℝ) : Torus.ObservationGrid.slide P 0 = P := by
  funext L
  simp [Torus.ObservationGrid.slide]

theorem cube_rank_iff (p : 0 < τ) (c : Candidate 1 k P)
    (w : 1 < o.val) (t₀ : 0 < θ) (b₀ : θ < 1) :
    finiteRank P 1 ↔ ∃ s : ℝ, 0 < s ∧ cubeTest k o p θ s (1/1600) := by
  constructor
  · rintro ⟨s,h,z,d,μ,i,j,_,f,_⟩
    have e : d = 1 := by omega
    subst d
    have g := cube_multiplicity f
    rw [Nat.cast_one,Real.log_one,mul_zero] at g
    obtain ⟨L,v,r₀⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (g.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1600)))).exists
    exact ⟨L*s,mul_pos v h,(cube_iff p (mul_pos v h) c w t₀ b₀ _).mpr (le_of_lt r₀)⟩
  rintro ⟨s,h,i⟩
  have e := (cube_rank c h ((cube_iff p h c w t₀ b₀ _).mp i) 0).1
  rw [unslide] at e
  exact ⟨s,h,e⟩

end YMCS.Marked.Shell.LocalPhase
end
