import PairTimeGram

/-!
# A common Wilson gate for the three reflected periods
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding.PairTime
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open Quantize (hs hs_sub empty_hermitian empty_twice)


variable {q : ℕ}

set_option maxHeartbeats 1600000 in
lemma polynomial (p : 0 ≤ β) (j l a b : ℕ) (e : t = r+1+r) (g : u = r+1+s)
    (q : v = s+1+s) (f : S → Mask (Port a b r)) (z : S → ℂ) (x y : ℝ) :
    (x * (normEntry (count a b t t) β j l (mixture f z ∘ left e)).re -
     y * (normEntry (count a b u u) β j l (mixture f z ∘ left g)).re)^2 ≤
    (x^2 * (total (rect a b t t) β j l).re + y^2 * (total (rect a b v v) β j l).re -
      2*x*y*(total (rect a b t v) β j l).re) *
      (normEntry (count a b r r) β j l (mixture f z)).re^2 := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  let F₁ := fun i => concat e (f i) Mask.empty
  let F₂ := fun i => concat g (f i) Mask.empty
  erw [← pad_read (N:=D) e f z,← pad_read (N:=D) g f z,
    ← norm_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=p) (h:=h) T F₁ z,
    ← norm_eq (N:=rect a b u u) (F:=F) (j:=j) (count a b u u) (p:=p) (h:=h) T F₂ z,
    ← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=p) (h:=h) T f z,
    ← total_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=p) (h:=h) T,
    ← total_eq (N:=rect a b v v) (F:=F) (j:=j) (count a b v v) (p:=p) (h:=h) T,
    ← total_eq (N:=rect a b t v) (F:=F) (j:=j) (count a b t v) (p:=p) (h:=h) T]
  have w := delta (testMatrix T f z) _ _ (empty_hermitian T r) (empty_hermitian T s) x y
  rw [← pad_matrix T e,← pad_matrix T g,← empty_twice T e,← empty_twice T q] at w
  exact w

#print axioms polynomial

end YMCS.Marked.Padding.PairTime
