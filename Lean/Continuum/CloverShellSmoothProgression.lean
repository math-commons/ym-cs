import CloverShellSmoothRecovery
/-! The odd-node recovery theorem applies to the whole mesh-dependent progression of physically scaled centered products. -/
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
variable {D₀ : ℝ} {jump : Mesh 1 → ℕ}
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

lemma progression (U : ℕ → ℂ) (s d h j : ℕ) :
    variation 1 (fun k => U (s+k*d)) h j = variation d U h (s+j*d) := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih =>
    rw [variation,variation,ih,ih,Nat.add_mul,one_mul,Nat.add_assoc]

lemma margin_advance (t : Reaches L jump D₀) (j : ℕ) {x : Fin n → ℕ} {y : Fin n → Index}
    (q : Mesh 1) (a : Margin S T q x y) : Margin (advanceArm S t j) T q x y := by
  obtain ⟨e,v,g,c⟩ := a
  refine ⟨?_,v,?_,c⟩
  · simp only [advanceArm]; omega
  intro i
  have := g i
  simp only [advanceArm]; omega

theorem flat_products (l m : ℕ) (p : Fin n → Label)
    (e : ∀ᶠ q in approach thermalNode L, Margin S T q (x q) (y q)) :
    Flat (approach thermalNode L) (3*n+1) (fun q j =>
      productsAt l q (A.len q) (E.len q) (x q) (y q) p (S.len q+j*offsetStep S m q)) := by
  intro j
  simp only [progression]
  exact products_limit (advanceArm S (offset_small S m).1 j) T A E l p
    (m:=m) (fun q => by unfold offsetStep; split <;> omega)
    (e.mono fun q a => margin_advance S T _ _ q a)
end Unpaired

end YMCS.Marked.Shell
end
