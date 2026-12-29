import PackMiddle
/-!
# The finite packing inequality on a common polynomial approximation
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


def place (e : u = s+1+r) (d : v = u+1+t) (f : S → Port a b r → ℂ) :
    S → Port a b v → ℂ := fun i => f i ∘ middle (N:=dim 1 a b) e d

omit [Fintype S] in
lemma place_cont (e : u = s+1+r) (d : v = u+1+t)
    {f : S → Port a b r → ℂ} (c : ∀ i, Continuous (f i)) :
    ∀ i, Continuous (place e d f i) :=
  fun i => (c i).comp (middle_cont (N:=dim 1 a b) e d)

omit [Fintype S] in
lemma strip_table {F : AllMat (Row (dim 1 a b)) → Mat J} {h : Amplifies (fun z => z^l) F}
    (T : Gate (model (N:=dim 1 a b) p j h) I)
    (f : S → Fin 3 → Mask (Port a b r)) (z : S → Fin 3 → ℂ) :
    table (fun i => testMatrix T (f i) (z i)) =
      readings a b r (charge β j l) (fun i => mixture (f i) (z i)) := by
  exact table_eq (N:=rect a b r r) (F:=F) (p:=p) (j:=j) (h:=h) T (count a b r r) f z

set_option maxHeartbeats 1000000 in
theorem approx (p : 0 ≤ β) (j l a b : ℕ)
    (e : u = s+1+r) (d : v = u+1+t)
    (f : S → Fin 3 → Mask (Port a b r)) (z : S → Fin 3 → ℂ) :
    let g := fun i => mixture (f i) (z i)
    let V := readings a b r (charge β j l) g
    let W := readings a b v (charge β j l) (place e d g)
    totalDiag W ^ 2 ≤
      ((total (rect a b t t) β j l).re * (total (rect a b s s) β j l).re) *
        crossCost V W := by
  intro g V W
  let D := dim 1 a b
  obtain ⟨J,f₀,k₀,h₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  let A := fun i => testMatrix T (f i) (z i)
  let B := fun i => emptyMatrix T t * A i * emptyMatrix T s
  have w : table B = W := by
    let q := fun i k => surrounded (N:=D) e d (f i k)
    have b₀ : B = fun i => testMatrix T (q i) (z i) :=
      funext fun i => (surround_matrix T e d (f i) (z i)).symm
    have b₁ : place e d g = fun i => mixture (q i) (z i) :=
      funext fun i => (surround_read (N:=D) e d (f i) (z i)).symm
    unfold W
    rw [b₀,b₁]
    exact strip_table (a:=a) (b:=b) (p:=p) (h:=h) T _ _
  have y : table A = V := strip_table (a:=a) (b:=b) (p:=p) (h:=h) T _ _
  rw [← w,← y]
  erw [← total_eq (N:=rect a b t t) (F:=F) (p:=p) (j:=j) (h:=h) (count a b t t) T,
    ← total_eq (N:=rect a b s s) (F:=F) (p:=p) (j:=j) (h:=h) (count a b s s) T]
  exact pack _ _ A

#print axioms place_cont
#print axioms strip_table
#print axioms approx
end YMCS.Marked.FiniteLevel.Packing
