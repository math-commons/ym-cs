import CloverResponseStride
/-! A periodic box of radius three steps contains the stencil. Two such boxes with a one-step collar share no plaquette. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

lemma clear_far (q : Fine N δ) (a : 0 < δ) (b : ¬ Near (4*δ) x z) (i j : Axis) :
    clear (Region (3*δ) x) z i j := by
  refine ⟨fun e => b (enlarge e (by linarith)),?_,?_⟩
  · exact fun e => b (enlarge (concatenate e (reverse (stride q z i))) (by linarith))
  exact fun e => b (enlarge (concatenate e (reverse (stride q z j))) (by linarith))

lemma separated_regions (q : Fine N δ) (a : 0 < δ) (b : ¬ Near (8*δ) x y) :
    Isolated (Region (3*δ) x) (Region (3*δ) y) := by
  intro z i j
  by_cases e : Near (4*δ) x z
  · exact Or.inr (clear_far q a
      (fun w => b (enlarge (concatenate e (reverse w)) (by linarith))) i j)
  exact Or.inl (clear_far q a e i j)

lemma other_outside (a : Isolated S T) (e : x ∈ T) : x ∉ S :=
  ((a x 0 1).resolve_right fun w => w.1 e).1

end YMCS.Marked.Replicas
end
