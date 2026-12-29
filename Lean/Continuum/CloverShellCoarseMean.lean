import CloverShellCoarseRegular
/-! Recover one period in the physical diagonal difference even if the second mean is unbounded after rescaling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {M J R : Mesh 1 → ℕ} {h l : ℕ} {z : ℂ}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem regular_diff (v : SparseScale L M 3 (h+1)) (Y : Mesh 1 → ℂ) (l : ℕ) (p : Label)
    (t : ∀ j, Tendsto (armResponse (regularArm S v j) A E l p - Y)
      (approach thermalNode L) (𝓝 z)) :
    Tendsto (armResponse S A E l p - Y) (approach thermalNode L) (𝓝 z) := by
  let H := fun (q : Mesh 1) j => responseAt l q (A.len q) (E.len q) p
      (j+S.len q) - Y q
  have e : FlatScale (approach thermalNode L) M (h+1) H := by
    apply flat_of_scaled v
    intro J y
    obtain ⟨C,_,u⟩ := physical_change (enlarge S (v.near y)) A E l h (fixed_jump L 1)
    refine ⟨C,?_⟩
    filter_upwards [u] with q a
    simp only [H,variation_sub 1 (h+1) (J q) _ (fun _ => Y q),variation_const,sub_zero,
      ← variation_offset,Nat.add_comm (J q) (S.len q)]
    simpa only [enlarge_len] using a p
  have w := sparse_recovery v.pos (R:=residueStart S M) (fun _ => toMultiple_le _ _) e
    (z:=z) (by
      intro j
      refine (t j).congr fun q => ?_
      simp only [H,Pi.sub_apply,armResponse,regular_len,Nat.add_comm (S.len q)]) (near_zero M)
  simp only [H,zero_add] at w
  exact w
end Unpaired

end YMCS.Marked.Shell
end
