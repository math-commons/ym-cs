import CloverShellLayoutSum
/-! For any fixed positive limiting arms, the signed empty trace corrections stay bounded. -/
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
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

theorem bound_arm (k : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      |penalty (beta 1 q.a) k (S.len q) (T.len q) (A.len q) (E.len q)| ≤ C := by
  obtain ⟨a,u⟩ := arm_limit S T A E (spacing L) k
  refine ⟨|a|+1,by positivity,?_⟩
  exact (u.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h

lemma shorter_arm (p : 0 < δ) (h : 16*δ < S.size) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, span 7 (blocks δ q) ≤ S.len q := by
  have u : (commonArm 7 L p).size < S.size := by
    change 2*δ*((7:ℝ)+1) < S.size
    linarith
  have v := S.reaches.sub (commonArm 7 L p).reaches
  filter_upwards [v.eventually (lt_mem_nhds (sub_pos.mpr u))] with q y
  have z := le_of_mul_le_mul_left (sub_pos.mp y).le q.pos
  change ((span 7 (blocks δ q):ℕ):ℝ) ≤ S.len q at z
  exact_mod_cast z

end Unpaired

end YMCS.Marked.Shell
end
