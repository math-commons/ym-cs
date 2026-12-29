import CloverShellLinearCut
import CloverShellFourth
/-! The discrete second difference of reflected squared norms controls temporal differences in every mixed correlation. -/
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

def farWord (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) (U : Field N) :=
  signs p * word a β k p (reflectSite ∘ x) U

lemma word_pair (e : (N 2).val = r+1+r+1) (a β : ℝ) (k : ℤ) (p : Fin n → Label)
    (h : insideCut r x) :
    MirrorPair e (word a β k p x) (farWord a β k p x) :=
  ⟨word_cont _ _ _ _ _,continuous_const.mul (word_cont _ _ _ _ _),word_cut e a β k p h,
    word_star _ _ _ _ _⟩

theorem step_bound (e : (N 2).val = r+1+r+1) (a : ℝ) (g : 0 ≤ β) (k : ℤ)
    (p : Fin n → Label) (q : Fin m → Label) (l : insideCut r (later x (u-v)))
    (d : insideCut r (later x (u+v))) (h : insideCut r y) :
    ‖crossed a β k p (later x (u-v)) q y - crossed a β k p (later x (u+v)) q y‖^2 ≤
      rise (height a β k p x) u v * (crossed a β k q y q y).re := by
  have b := word_pair e a β k p l
  have c := word_pair e a β k p d
  have t := word_pair e a β k q h
  have both : Continuous (fun U => farWord a β k p (later x (u-v)) U -
      farWord a β k p (later x (u+v)) U) := b.right.sub c.right
  have z := MirrorPair.cauchy g k (b.sub c) t
  rw [bil_sub_left _ _ b.left c.left t.right,
    bil_sub_left _ _ b.left c.left both,bil_sub_right _ _ b.left b.right c.right,
    bil_sub_right _ _ c.left b.right c.right,Complex.sub_re,Complex.sub_re,Complex.sub_re] at z
  refine z.trans_eq (congrArg (· * (crossed a β k q y q y).re) ?_)
  unfold bil farWord
  have f := middle (u:=u-v) (v:=u+v) (w:=u) a β k p x (by omega)
  have j := middle (u:=u+v) (v:=u-v) (w:=u) a β k p x (by omega)
  simp only [rise,height,crossed] at f j ⊢
  linarith only [f,j]

end YMCS.Marked.Shell
end
