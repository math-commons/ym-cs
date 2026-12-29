import TorusStressAllRatios
/-! One frequent common comparison forces eventual comparison at every large scale for every fixed aspect ratio at least two. -/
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
variable {Q : ι → Mesh 1} {N M J : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow
open Real

open Five.Exterior Five.Exterior.LimitRank
variable {B H K T : ℝ} {r : ℕ}

def sixEventually (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) :=
  ∀ K : ℝ, 2 ≤ K → ∀ᶠ B : ℝ in atTop, ∀ᶠ q in cutFilter 1 1 1, jointTest k o p θ r B K q

theorem six_back (c : Candidate 1 k P) (w : finiteRank P r)
    (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1) :
    sixEventually k o p θ r := by
  intro K g
  have f := (relative_data c).2
  filter_upwards [effective_uniform c w g (by norm_num : (0:ℝ)<1/16),
    eventually_gt_atTop 0] with B h v
  have t : B ≤ K*B := le_mul_of_one_le_left v.le (by linarith)
  unfold jointTest
  apply every_pair t
  intro x e y m
  have i := v.trans_le e.1
  have j := v.trans_le m.1
  filter_upwards [comparison_at k p u a b v i j (cell 1 1 1) r,
    (aligned_twin_limit f p u a b v i j (cell 1 1 1)).eventually (gt_mem_nhds (h _ e _ m))]
    with q t₁ t₂
  exact t₁.mpr t₂.le

lemma sixEventually.often {p : 0 < τ} (v : sixEventually k o p θ r) (g : 2 ≤ K) :
    sixMasses k o p θ r K := by
  obtain ⟨B,h,a⟩ := ((v K g).and (eventually_gt_atTop 0)).exists
  letI : (cutFilter 1 1 1).NeBot := thermal_samples one_pos _ (cell_live one_pos one_pos one_pos)
  exact ⟨B,a,h.frequently⟩

theorem six_width (v : 0 < r) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (k : ℤ) (P : Period → ℝ), Candidate 1 k P →
    ∀ (o : ℕ+) (τ θ : ℝ) (p : 0 < τ), 1 < o.val → 0 < θ → θ < 1 →
      (sixMasses k o p θ r K ↔ finiteRank P r) ∧
      (finiteRank P r ↔ sixEventually k o p θ r) := by
  obtain ⟨K,g,h⟩ := triple_width v
  refine ⟨K,g,fun k P c o τ θ p u a b => ?_⟩
  have t (w : finiteRank P r) := six_back c w p u a b
  have i : sixMasses k o p θ r K → finiteRank P r :=
    fun l => h k P c (six_to_three (relative_data c).2 p u a b g l)
  exact ⟨⟨i,fun w => (t w).often g⟩,⟨fun w => t w,fun w => i (w.often g)⟩⟩

end YMCS.Marked.Stress
end
