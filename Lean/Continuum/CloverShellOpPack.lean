import CloverShellOpOrder
/-! Explicit packing for arbitrary separated time columns on the original torus, with no alignment or parity conditions. -/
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

def along (N : Shape) (j : ℕ) : Site N := pivot N + Pi.single 2 (j : ZMod (N 2).val)

lemma along_at (U : Field N) (j : ℕ) :
    later j (input U) = input (slide (along N j - pivot N) U) := by
  funext z
  simp only [along,add_sub_cancel_left,later,input,slide]
  refine congrArg (fun x => U (x,z.2)) ?_
  change (fun t => (advance j z.1 t : ZMod (N t).val)) =
    (fun t => (z.1 t : ZMod (N t).val)) + Pi.single 2 (j : ZMod (N 2).val)
  funext d
  by_cases e : d = 2
  · subst d; simp [advance,add_comm]
  simp [advance,e]

lemma sample_line (x : Fin n → ℕ) (u : Fin n → Probe) (U : Field N) :
    sample N (line x u) U = ∏ j, placed (along N (x j)) (u j) U := by
  simp only [sample,line,Complex.ofReal_prod,along_at,placed]

theorem pack_along (w : 0 < n) {x : Fin n → ℕ} (v : Apart x)
    (u : 8+2*i ≤ (N 0).val) (t : 8+2*i ≤ (N 1).val)
    (l : ∀ j, x j+8+2*i < (N 2).val) :
    Pack i (fun j => along N (x j)) := by
  intro P f z b
  refine ⟨line x f,?_,sample_line x f⟩
  have a := l ⟨0,w⟩
  refine across_single (by decide : second 1 = 2)
    (transverse (by decide : (1:Axis) ≠ 2) x (fun j => (b j).1 1)) ?_ w t
  refine across_single (by decide : first 0 = 2)
    (transverse (by decide : (0:Axis) ≠ 2) x (fun j => (b j).1 0)) ?_ w u
  obtain ⟨y,h,p,r⟩ := segment_line f z (fun j => ⟨(b j).1 2,(b j).2⟩) v
    (show 0 < (N 2).val - 2*i by omega) (fun j => by have := l j; omega)
  exact layer_id ⟨y,by omega,p,r⟩

end Unpaired

end YMCS.Marked.Shell
end
