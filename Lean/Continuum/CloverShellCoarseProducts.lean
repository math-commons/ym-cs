import CloverShellCoarseMean
/-! Mesoscopic differences and moving interval recovery for fully normalized, locally centered products. -/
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
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

def periodProduct (A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
    (l : ℕ) (x : Mesh 1 → Fin n → ℕ) (y : Mesh 1 → Fin n → Index)
    (p : Fin n → Label) (q : Mesh 1) (j : ℕ) :=
  productsAt l q (A.len q) (E.len q) (x q) (y q) p (j+S.len q)

theorem products_flat (v : SparseScale L M (3*n) (h+1)) (l : ℕ) (p : Fin n → Label)
    (e : ∀ᶠ q in approach thermalNode L, Margin S T q (x q) (y q)) :
    FlatScale (approach thermalNode L) M (h+1) (periodProduct S A E l x y p) := by
  apply flat_of_scaled v
  intro J w
  obtain ⟨C,_,u⟩ := products_high (enlarge S (v.near w)) T A E l (h+1) n (fixed_jump L 1)
  refine ⟨C,?_⟩
  filter_upwards [u,e] with q d a
  unfold periodProduct
  rw [← variation_offset,Nat.add_comm (J q) (S.len q)]
  simpa only [enlarge_len] using d _ _ (margin_advance S T (v.near w) 1 q a) p
end Unpaired

end YMCS.Marked.Shell
end
