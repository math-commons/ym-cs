import CloverShellOpLift
/-! Turn the transfer direction without changing labels or introducing an absolute-density law. -/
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

variable {e : Axis} {Q : Probe → ℕ → ℝ → Prop}

def Across (π : Perm) (r i s : ℕ) (P : Probe → ℕ → ℝ → Prop)
    (f : Probe) (n : ℕ) (t : ℝ) :=
  Layer r i s (fun g => P (relabel π.symm g)) (relabel π f) n t

lemma undo_rev (π : Perm) (f : Probe) : relabel π (relabel π.symm f) = f := undo π.symm f

lemma Across.lift {π : Perm} (a : Across π r i s P f n t) (q : π e ≠ 2)
    (h : ∀ f m s, P f m s → Q (expand r e i f) m s) :
    Across π r i s Q (expand r e i f) n t := by
  unfold Across at a ⊢
  rw [rename_expand]
  refine a.lift q fun g m u z => ?_
  rw [rename_expand,Equiv.symm_apply_apply]
  exact h _ _ _ z

theorem across_bound {π : Perm} (p : 0 ≤ β) (h : 0 < i) (b : 0 < n) (v : 0 ≤ D)
    (a : Admits β k m d s r i D) (c : Across π r i s P f n t)
    (u : N = dim s m d ∘ π) (w : M = dim (span r i) m d ∘ π) (l : π e = 2)
    (q : ∀ g j y, 0 < j → P g j y → readout β k M (expand r e i g) ≤
        Real.exp (((2*i:ℕ):ℝ) * (B*y + j*C))) :
    readout β k N f ≤ Real.exp (B*t + n*(C+D)) := by
  rw [u,read_order p]
  refine layer_bound p h b v a c fun g j y _ h₀ d₀ => ?_
  have z := q (relabel π.symm g) j y h₀ d₀
  rw [w,read_order p,rename_expand,l,undo_rev] at z
  exact z

end Unpaired

end YMCS.Marked.Shell
end
