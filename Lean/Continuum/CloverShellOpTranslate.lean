import CloverShellOpPack
/-! Both the full product and its truncation are invariant under simultaneous translation, even when a marked cell crosses the seam. -/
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

lemma shift_strand (β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (a : Fin n → Choices β) (v : Site N) :
    expectation β k (strand p (fun j => x j + v) a) = expectation β k (strand p x a) := by
  have g (j : Fin n) (U : Field N) :
      slide (x j-pivot N) (slide v U) = slide (x j+v-pivot N) U := by
    funext z
    have m : addr v (addr (x j-pivot N) z.1) = addr (x j+v-pivot N) z.1 := by
      change z.1 + (x j-pivot N) + v = z.1 + (x j+v-pivot N)
      abel
    simp only [slide,m]
  conv_rhs =>
    rw [same_expectation (slide_law v) (fun U => density_slide _ U β k) _ (strand_cont _ _ _)]
  simp only [strand,placed,g]
  rfl

lemma low_shift (β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (c : Fin n → ℂ) (t : ℝ) (v : Site N) :
    lowWord β k p (fun j => x j + v) c t = lowWord β k p x c t := by
  simp only [lowWord,bandTerm,shift_strand]

lemma full_shift (g : 0 ≤ β) (w : Wide N) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (c : Fin n → ℂ) (v : Site N) :
    expectation β k (shifted β p (fun j => x j + v) c) =
      expectation β k (shifted β p x c) := by
  rw [develop w g,develop w g]
  simp only [shift_strand]

end Unpaired

end YMCS.Marked.Shell
end
