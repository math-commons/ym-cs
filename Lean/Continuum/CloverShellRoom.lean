import CloverShellFree
/-! Every fixed-period approach admits an aligned comparison cube whose physical volume stays positive. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {δ : ℝ} {i : ℕ}

lemma room (h : L ∈ sizes) : ∃ δ : ℝ, 0 < δ ∧ ∀ j, 4*δ < L j := by
  obtain ⟨j,_,v⟩ := exists_min_image (univ : Finset Axis) L ⟨0,mem_univ _⟩
  exact ⟨L j/8,div_pos (h j) (by norm_num),fun i =>
    lt_of_lt_of_le (by linarith [h j]) (v i (mem_univ i))⟩

lemma fits_cube (p : 0 < δ) (b : ∀ j, 4*δ < L j) :
    ∀ᶠ r : Mesh 1 in approach thermalNode L, Tall (4*blocks δ r) r.sides := by
  have v : Tendsto thermalNode (approach (thermalNode (R:=1)) L) (𝓝 (0,L)) := tendsto_comap
  have a : Tendsto (fun r : Mesh 1 => r.a) (approach thermalNode L) (𝓝 0) := v.fst_nhds
  have u : Tendsto (fun r : Mesh 1 => lengths r) (approach thermalNode L) (𝓝 L) := v.snd_nhds
  refine eventually_all.mpr fun j => ?_
  have g := (tendsto_pi_nhds.mp u j).sub ((block_length (r:=id) a p).const_mul 4)
  filter_upwards [g.eventually (lt_mem_nhds (sub_pos.mpr (b j)))] with r e
  change 0 < r.a * (r.sides j).val - 4 * (r.a * (blocks δ r:ℝ)) at e
  have y : ((4*blocks δ r:ℕ):ℝ) ≤ (r.sides j).val := by
    apply le_of_mul_le_mul_left _ r.pos
    push_cast
    linarith
  exact_mod_cast y

lemma log_fit (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (p : 0 < δ) :
    ∀ᶠ i in l, Real.log (beta 1 (r i).a) ≤ (blocks δ (r i):ℝ)^3 := by
  have t := (both_volumes (wide_limit a p)).1
  have v : 0 < ∏ j, widePeriod δ j := prod_pos fun j _ => mul_pos (by norm_num) p
  have q := log_correction (r:=r) (S:=fun i => board 1 (blocks δ (r i))) a v t
  filter_upwards [q.eventually (gt_mem_nhds (show (0:ℝ) < 1/64 by norm_num))]
    with i h
  change 9 * Real.log (beta 1 (r i).a) / Forest.count (board 1 (blocks δ (r i))) < 1/64 at h
  rw [div_lt_iff₀ (count_pos _),board_count (blocks_pos _ _)] at h
  linarith [show 0 ≤ (blocks δ (r i):ℝ)^3 by positivity]

end YMCS.Marked.Shell
end
