import PeriodicMatrix

/-!
# Keep one real component in each requested row without destroying invertibility
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

open Matrix
variable {W₀ : Fin n → StateWord} {j : Fin n} {M : Matrix (Fin n) (Fin n) ℂ}

def component (b : Bool) (z : ℂ) := if b then z.im else z.re

def partRow (b : Bool) (v : Fin n → ℂ) (k : Fin n) : ℂ := component b (v k)

lemma row_expand (v : Fin n → ℂ) :
    partRow false v + Complex.I • partRow true v = v := by
  funext k
  simp only [partRow,component,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Bool.false_eq_true,
    if_false,if_true,mul_comm Complex.I]
  exact Complex.re_add_im _

lemma row_choice (p : M.det ≠ 0) (j : Fin n) :
    ∃ b, (M.updateRow j (partRow b (M j))).det ≠ 0 := by
  by_contra! a
  have y := M.det_updateRow_add j (partRow false (M j)) (Complex.I • partRow true (M j))
  rw [row_expand,updateRow_eq_self,det_updateRow_smul,a,a,mul_zero,add_zero] at y
  exact p y

def restrictRows (M : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) (e : Fin n → Bool) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j => if j ∈ T then partRow (e j) (M j) else M j

lemma add_row (M : Matrix (Fin n) (Fin n) ℂ) (T : Finset (Fin n)) (w : j ∉ T)
    (e : Fin n → Bool) (b : Bool) :
    restrictRows M (insert j T) (Function.update e j b) =
    (restrictRows M T e).updateRow j (partRow b (restrictRows M T e j)) := by
  ext a k
  by_cases h : a=j
  · subst a
    simp [restrictRows,w,partRow]
  simp [restrictRows,h]

theorem select_rows (p : M.det ≠ 0) (T : Finset (Fin n)) :
    ∃ e, (restrictRows M T e).det ≠ 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => false,?_⟩
    rwa [show restrictRows M ∅ (fun _ => false) = M by ext; simp [restrictRows]]
  | @insert j T w ih =>
    obtain ⟨e,h⟩ := ih
    obtain ⟨b,y⟩ := row_choice h j
    exact ⟨Function.update e j b,by rwa [add_row M T w]⟩

#print axioms row_expand
#print axioms row_choice
#print axioms add_row
#print axioms select_rows

end YMCS.Marked.InfiniteBox.Periodic
