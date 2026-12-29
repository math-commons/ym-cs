import CloverShellOpRows
/-! One step of signed dissemination with additive costs. Only occupied portions pay the scalar correction. -/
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

theorem layer_bound (p : 0 ≤ β) (h : 0 < i) (b : 0 < n) (v : 0 ≤ D)
    (a : Admits β k m d s r i D) (c : Layer r i s P f n t)
    (q : ∀ g j u, block r 2 g → 0 < j → P g j u →
      readout β k (dim (span r i) m d) (expand r 2 i g) ≤
        Real.exp (((2*i:ℕ):ℝ) * (B*u + j*C))) :
    readout β k (dim s m d) f ≤ Real.exp (B*t + n*(C+D)) := by
  obtain ⟨x,e,rfl,w⟩ := c
  have y := split_stack p k m d h x e
  let z := ((2*i:ℕ):ℝ)
  let V := fun g => readout β k (dim (span r i) m d) (expand r 2 i g)
  have r₀ : x.bill V ≤ Real.exp (z*B*t+n*(z*C)) := by
    refine w.bill (fun _ => readout_nn _ _ _ _) fun g j u a₀ b₀ q₀ => ?_
    exact (q g j u a₀ b₀ q₀).trans_eq (by unfold z; congr 1; ring)
  apply le_of_pow_le_pow_left₀ (by omega : 2*i ≠ 0) (Real.exp_pos _).le
  refine (y.trans (mul_le_mul r₀ (Real.exp_le_exp.mpr (a x e))
    (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have g : 1 ≤ (n:ℝ) := by exact_mod_cast b
  have t₀ := mul_nonneg (mul_nonneg (show 0 ≤ z by unfold z; positivity) v) (sub_nonneg.mpr g)
  change z*B*t+n*(z*C)+z*D ≤ z*(B*t+n*(C+D))
  linarith only [t₀]

end Unpaired

end YMCS.Marked.Shell
end
