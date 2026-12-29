import SignedFiveBandIff
/-! Remove numerical constants from the finite-band test. The order of the limits matters. -/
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
def probeRank (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) (ε s : ℝ) (d : ℕ) :=
  products (fiveModulus k (activeRoute o p o.val θ) (testGrid o θ s d)) ε ((r:ℝ)+ε)

def weakProbe (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ ∃ᶠ d in atTop, probeRank k o p θ r ε s d

def strongProbe (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s in atTop, ∀ᶠ d in atTop, probeRank k o p θ r ε s d

lemma strong_weak (p : 0 < τ) (f : strongProbe k o p θ r) : weakProbe k o p θ r := by
  intro ε i
  obtain ⟨s,h,e⟩ := ((eventually_gt_atTop (0:ℝ)).and (f ε i)).exists
  exact ⟨s,h,e.frequently⟩

lemma probe_mono (p : 0 < τ) {ε : ℝ} {d : ℕ} (h : 0 < ε) (l : ε ≤ v) (j : (r:ℝ)+ε ≤ u)
    (a : probeRank k o p θ r ε s d) :
    products (fiveModulus k (activeRoute o p o.val θ) (testGrid o θ s d)) v u := by
  refine ⟨a.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (by positivity)),a.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) j 2) (norm_nonneg _)

theorem weak_rank (p : 0 < τ) (h : weakProbe k o p θ r) : bandTest k o p θ r := by
  have c : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1/4 :=
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε,⟨i,j⟩,l,a⟩ := (((LimitRank.enough r 1).filter_mono
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).and
      (c.and self_mem_nhdsWithin)).exists
  obtain ⟨s,v,g⟩ := h ε a
  refine ⟨s,v,ε,i,j,fun δ e => g.mono fun d f => probe_mono p a ?_ ?_ f⟩ <;> linarith

end YMCS.Marked.Shell.LocalPhase
end
