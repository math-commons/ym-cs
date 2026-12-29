import CloverShellMarkedSave
/-! Pass to the original closest reference rule as a target mesh, preserving the old spacing even at a tie. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

def refGrid (r : Mesh 1) : Mesh 1 :=
  ⟨r.a,r.pos,cube r.ref,fun _ => r.ref_count,r.ref,r.ref_count,r.nearest⟩

theorem ref_grid_limit (L : Period) :
    Tendsto refGrid (approach thermalNode L) (approach thermalNode (fun _ => 1)) := by
  have a : Tendsto (fun r : Mesh 1 => r.a) (approach thermalNode L) (𝓝 0) :=
    (tendsto_comap_iff.mp tendsto_id).fst_nhds
  have b : Tendsto (fun r : Mesh 1 => lengths (refGrid r))
      (approach thermalNode L) (𝓝 (fun _ => 1)) :=
    tendsto_pi_nhds.mpr fun _ => old_length (r:=id) (L:=L) tendsto_id
  exact tendsto_comap_iff.mpr (a.prodMk_nhds b)

def pureCap (o : Mesh 1) (C : ℝ) :=
  Wide o.sides ∧ FaceControl o.sides (beta 1 o.a) 0 C

theorem both_faces (l : L ∈ sizes) : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
    ∀ᶠ r : Mesh 1 in approach thermalNode L, pureCap r A ∧ pureCap (refGrid r) D := by
  obtain ⟨A,x,h⟩ := pure_faces l
  obtain ⟨D,y,t⟩ := pure_faces (L:=fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨A,D,x,y,?_⟩
  filter_upwards [wide_eventually l,h,ref_wide L,(ref_grid_limit L).eventually t] with r a b c d
  exact ⟨⟨a,b⟩,⟨c,d⟩⟩

end YMCS.Marked.Shell
end
