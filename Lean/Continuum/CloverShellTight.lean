import CloverShellVolumes
/-! A uniform bound for the expected scaled local energy on both the target lattice and the reference cube, including arbitrary grids and ties. -/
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

lemma enlarge_heat (p : PairHeat N β k B) (q : B ≤ t) : PairHeat N β k t :=
  fun x => ⟨(p x).1.trans q,(p x).2.trans q⟩

theorem tight (k : ℤ) : ∃ B : ℝ, 0 < B ∧ ∀ L ∈ sizes,
    ∀ᶠ r : Mesh 1 in approach thermalNode L,
      PairHeat r.sides (beta 1 r.a) k B ∧ PairHeat (cube r.ref) (beta 1 r.a) k B := by
  obtain ⟨z,w,q⟩ := local_moments k
  refine ⟨z+1,by positivity,?_⟩
  intro L u
  let l := approach (thermalNode (R:=1)) L
  have v : Tendsto (fun r : Mesh 1 => r.a) l (𝓝 0) := (tendsto_comap_iff.mp tendsto_id).fst_nhds
  have p : 0 < ∏ j, L j := prod_pos fun j _ => u j
  obtain ⟨a,b⟩ := both_volumes (L:=L) (r:=id) tendsto_id
  have x := log_correction (r:=id) (S:=fun r => r.sides) v p a
  have y := log_correction (r:=id) (S:=fun r => cube r.ref) v zero_lt_one b
  filter_upwards [(large_beta (r:=id) v).eventually q,wide_eventually u,ref_wide L,
    x.eventually (gt_mem_nhds zero_lt_one),y.eventually (gt_mem_nhds zero_lt_one)] with r f c d e j
  exact ⟨enlarge_heat (f r.sides (fun i => lt_of_lt_of_le (by decide : 1 < 7) (c i)))
      (add_le_add_right (le_of_lt e) z),
    enlarge_heat (f (cube r.ref) (fun i => lt_of_lt_of_le (by decide : 1 < 7) (d i)))
      (add_le_add_right (le_of_lt j) z)⟩

end YMCS.Marked.Shell
end
