import CloverShellCoarseAverageLimit
import CloverShellCoarseMean
/-! Control a moving interval of target lengths while keeping the actual nearest-cube subtraction. -/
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

def meanSignal (l : ℕ) (q : Mesh 1) (j : ℕ) :=
  responseAt l q (A.len q) (E.len q) (diag 0) (j+S.len q)

set_option maxHeartbeats 600000 in
theorem mean_flat (l : ℕ) (v : SparseScale L M 3 (h+1)) :
    FlatScale (approach thermalNode L) M (h+1) (meanSignal S A E l) := by
  apply flat_of_scaled v
  intro J y
  obtain ⟨C,_,u⟩ := physical_change (enlarge S (v.near y)) A E l h (fixed_jump L 1)
  refine ⟨C,?_⟩
  filter_upwards [u] with q a
  unfold meanSignal
  simp only [
    ← variation_offset,Nat.add_comm (J q) (S.len q)]
  simpa only [enlarge_len] using a (diag 0)

lemma mean_near (l : ℕ) (v : SparseScale L M 3 (h+1))
    (a : Tendsto (firstReal l) (approach thermalNode (rect_size S A E)) (𝓝 t))
    (e : NearStride M J) :
    Tendsto (fun q => meanSignal S A E l q (J q)) (approach thermalNode L) (𝓝 (t:ℂ)) := by
  let T := enlarge S (v.near e)
  have y := rect_limit T A E (spacing L)
  have eq : rect_size T A E = rect_size S A E := by simp [rect_size,T,enlarge,advanceArm]
  rw [eq] at y
  refine (a.ofReal.comp y).congr fun q => ?_
  refine (first_real l (rectangle T A E q)).trans ?_
  change responseAt l q (A.len q) (E.len q) (diag 0) (T.len q) = _
  rw [show T.len q = S.len q + J q from enlarge_len _ _ _,Nat.add_comm]
  rfl
end Unpaired

end YMCS.Marked.Shell
end
