import CloverShellMiddle
/-! Reflection positivity for every finite list of time translates on the actual signed regulator. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical ComplexOrder
open Half Reversal LinkRP
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {u v w : ℤ}
variable {F G H : Field N → ℂ}
variable {p : Fin n → Label} {x : Fin n → Site N}
variable {m : ℕ} {q : Fin m → Label} {y : Fin m → Site N}
variable {A B C : ℝ}

def insideCut (r : ℕ) (x : Fin n → Site N) := ∀ i, margin r 2 (x i)

lemma word_cut (e : (N 2).val = r+1+r+1) (a β : ℝ) (k : ℤ) (p : Fin n → Label)
    (h : insideCut r x) (U : Field N) :
    word a β k p x (LinkRP.fill (Bridge.Plane.early e U)) = word a β k p x U :=
  prod_congr rfl fun i _ => local_patch e a β k (p i) _ (h i) U

theorem positive_times {ι : Type} [Fintype ι] (e : (N 2).val = r+1+r+1)
    (a : ℝ) (g : 0 ≤ β) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (t : ι → ℤ) (h : ∀ i, insideCut r (later x (t i))) :
    formPositive (fun i j => crossed a β k p (later x (t i)) p (later x (t j))) :=
  link_form e g k (fun i => word a β k p (later x (t i)))
    (fun j U => signs p * word a β k p (reflectSite ∘ later x (t j)) U)
    (fun _ => word_cont _ _ _ _ _) (fun _ => continuous_const.mul (word_cont _ _ _ _ _))
    (fun i => word_cut e a β k p (h i))
    (fun _ => word_star _ _ _ _ _)

lemma height_nn (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (h : insideCut r (later x u)) :
    0 ≤ height a β k p x u :=
  (Complex.nonneg_iff.mp (diag_pos
    (positive_times e a g k p x (fun _ : Unit => u) (fun _ => h)) ())).1

end YMCS.Marked.Shell
end
