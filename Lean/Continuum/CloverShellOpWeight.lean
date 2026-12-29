import CloverShellOpAcross
/-! Uniform estimate after earlier replications. The number of copies is independent of the number of occupied cells. -/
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

variable {W : ℝ} {e : Axis} {π : Perm}

lemma weighted_across (p : 0 ≤ β) (h : 0 < i) (b : 0 < n) (v : 0 ≤ D) (z : 1 ≤ W)
    (a : Admits β k m d s r i D) (c : Across π r i s P f n t)
    (u : N = dim s m d ∘ π) (w : M = dim (span r i) m d ∘ π) (l : π e = 2)
    (q : ∀ g j y, 0 < j → P g j y → readout β k M (expand r e i g) ≤
        Real.exp ((((2*i:ℕ):ℝ)*W) * (B*y + j*C))) :
    readout β k N f ≤ Real.exp (W * (B*t + n*(C+D))) := by
  refine (across_bound (B:=W*B) (C:=W*C) p h b v a c u w l ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro g j y j₀ v₀
    refine (q g j y j₀ v₀).trans_eq ?_
    congr 1
    ring
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) v) (sub_nonneg.mpr z)]

def Grid (r i s m d : ℕ) (P : Probe → ℕ → ℝ → Prop) :=
  Across second r i d (Across first r i m (Across (Equiv.refl Axis) r i s P))

def ThreeCosts (β : ℝ) (k : ℤ) (r i s m d : ℕ) (A B C : ℝ) :=
  Admits β k m s d r i A ∧ Admits β k s (span r i) m r i B ∧
    Admits β k (span r i) (span r i) s r i C

lemma d_first (s m d : ℕ) : dim s m d = dim m s d ∘ first := by
  funext j; fin_cases j <;> rfl

lemma d_second (s m d : ℕ) : dim s m d = dim d m s ∘ second := by
  funext j; fin_cases j <;> rfl

end Unpaired

end YMCS.Marked.Shell
end
