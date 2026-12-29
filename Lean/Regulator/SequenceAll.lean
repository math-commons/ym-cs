import SequenceLabels
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

def allSizes (a : ℕ → ℝ) (x : ℕ × Shape) : ℝ × Period :=
  (a x.1,fun j => a x.1*(x.2 j).val)
def boxes (a : ℕ → ℝ) (L : Period) := approach (allSizes a) L

lemma boxes_hit (v : Tendsto a atTop (𝓝[>] 0)) (h : L ∈ sizes) :
    (boxes a L).NeBot := by
  apply Filter.comap_neBot
  intro t ht
  obtain ⟨ε,he,sub⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨i,r,x,j,q,_⟩ := (v.eventually (sampling_at zero_lt_one h he)).exists
  refine ⟨(i,r.sides),sub ?_⟩
  rw [Metric.mem_ball,allSizes,← x]
  change dist (r.a,lengths r) ((0:ℝ),L) < ε
  rw [Prod.dist_eq,Real.dist_eq,sub_zero]
  exact max_lt ((abs_of_pos r.pos).trans_lt j) q

lemma global_size (a : ℕ → ℝ) (L : Period) :
    Tendsto (allSizes a) (boxes a L) (𝓝 (0,L)) := tendsto_comap

lemma grows (p : ∀ i, 0 < a i) (L : Period) :
    Tendsto (@Prod.fst ℕ Shape) (boxes a L) atTop := by
  apply tendsto_atTop.2
  have s : Tendsto (fun x : ℕ × Shape => a x.1) (boxes a L) (𝓝 0) :=
    (global_size a L).fst_nhds
  intro m
  induction m with
  | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
  | succ m ih =>
    filter_upwards [ih,s.eventually (gt_mem_nhds (p m))] with i q e
    exact Nat.succ_le_of_lt (lt_of_le_of_ne q (fun z => (ne_of_lt e) (congrArg a z.symm)))

end
end YMCS.Torus.ObservationGrid
