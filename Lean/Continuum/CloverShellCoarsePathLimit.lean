import CloverShellCoarsePath
/-! Recover marked observations on any original mesh from stretched observations on sparse time counts. -/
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
variable {J : ι → ℕ} {v w : ι → Fin n → Index} {h l : ℕ} {θ : ℝ} {z : ℂ}

def jumpTo (M : Mesh 1 → ℕ) (q : Mesh 1) (j : ℕ) :=
  toMultiple (M q) (q.sides 2).val + j*M q

theorem path_limit {M : Mesh 1 → ℕ} (a : L ∈ sizes) (u : 0 < δ) (l : ℕ) (b : 0 < n)
    (p : Fin n → Label) (g : Tendsto o F (approach thermalNode L))
    (t : SparseScale L M (3*n) (h+1))
    (e : ∀ᶠ q in F, RoomAt (2*blocks δ (o q)) (o q) (v q) (w q))
    (y : ∀ j, Tendsto (fun q => pathSignal o l v w p q (jumpTo M (o q) j)) F (𝓝 z)) :
    Tendsto (fun q => pathSignal o l v w p q 0) F (𝓝 z) :=
  sparse_recovery (fun q => t.pos (o q))
    (R:=fun q => toMultiple (M (o q)) ((o q).sides 2).val) (fun _ => toMultiple_le _ _)
    (path_flat a u l b p g t e) y (near_zero _)

lemma jump_small {M : Mesh 1 → ℕ} (g : Tendsto o F (approach thermalNode L))
    (t : SparseScale L M n h) (j : ℕ) : Tiny F o (fun q => jumpTo M (o q) j) := by
  apply path_small g t
  refine ⟨j+1,fun q => ?_⟩
  dsimp only [jumpTo,Function.comp_apply]
  rw [Nat.succ_mul]
  have := toMultiple_le (M (o q)) ((o q).sides 2).val
  omega
end Unpaired

end YMCS.Marked.Shell
end
