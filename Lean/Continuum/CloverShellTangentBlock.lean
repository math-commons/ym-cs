import CloverShellTangentPaid
/-! Two-colour matrix estimates for transporting a variable factor through links. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [MeasurableSpace E]
    {μ : Measure (ι → E)} {p q : ℝ} {X Y : (ι → E) → Block}

def Entries (μ : Measure (ι → E)) (X : (ι → E) → Block) (p : ℝ) :=
  ∀ i j, Paid μ univ (fun x => X x i j) p

lemma Entries.link (μ : Measure (ι → E)) (U : SU) :
    Entries μ (fun _ => U.val) 1 := fun i j => Paid.constant _ _ (entry_le U.property i j)

lemma Entries.mono (u : Entries μ X p) (h : p ≤ q) : Entries μ X q :=
  fun i j => (u i j).mono h

lemma Entries.add (u : Entries μ X p) (v : Entries μ Y q) : Entries μ (X+Y) (p+q) :=
  fun i j => (u i j).add (v i j)

lemma Entries.sub (u : Entries μ X p) (v : Entries μ Y q) : Entries μ (X-Y) (p+q) :=
  fun i j => (u i j).sub (v i j)

lemma Entries.mul (u : Entries μ X p) (v : Entries μ Y q) : Entries μ (X*Y) (2*(p*q)) := by
  intro i j
  simp only [Pi.mul_apply,mul_apply,Fin.sum_univ_two,two_mul]
  exact ((u i 0).mul (v 0 j)).add ((u i 1).mul (v 1 j))

lemma Entries.trace (u : Entries μ X p) : Paid μ univ (fun x => (X x).trace) (2*p) := by
  simp only [Matrix.trace,diag_apply,Fin.sum_univ_two,two_mul]
  exact (u 0 0).add (u 1 1)

end
end YMCS.Torus.Vacuum.Comparison
