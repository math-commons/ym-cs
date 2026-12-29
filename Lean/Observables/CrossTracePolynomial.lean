import CrossTracePanel

/-!
# The crossed estimate for polynomially regulated strips
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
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

variable {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}
variable {X Y : Tests a b r m}

def comparison (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (X Y : Tests a b r m) (ρ : ℝ)
    (W : Probe a b u → Probe a b u → ℂ) (P : Probe a b v → Probe a b v → ℂ)
    (Q : Probe a b t → Probe a b t → ℂ) :=
  Cross ρ (fun i j => W (duo e o q (Y j) (X i)) (duo e o q (X i) (Y j)))
    (fun i j => P (earlyPart e (X i)) (earlyPart e (X j)))
    (fun i j => Q (latePart o (X i)) (latePart o (X j)))
    (fun i j => P (earlyPart e (Y i)) (earlyPart e (Y j)))
    (fun i j => Q (latePart o (Y i)) (latePart o (Y j)))

set_option maxHeartbeats 1200000 in
lemma at_gate {W : AllMat (Row (dim 1 a b)) → Mat J} {d₀ : Amplifies (fun z => z^l) W}
    (T : Gate (model (N:=dim 1 a b) p j d₀) I)
    (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i)) :
    comparison e o q X Y 1 (approx β j l) (approx β j l) (approx β j l) := by
  choose U aU using fun i => represent (N:=dim 1 a b) (r:=r) T (x i)
  choose V aV using fun i => represent (N:=dim 1 a b) (r:=r) T (y i)
  have z := bound (fun i => emptyMatrix T s * U i) (fun i => U i * emptyMatrix T n)
    (fun i => emptyMatrix T s * V i) (fun i => V i * emptyMatrix T n)
  unfold comparison Cross
  simp only [one_mul]
  simp_rw [← fun i j => Rep.apply (Rep.dual (q:=q) (e:=e) (o:=o) (aV j) (aU i)) (Rep.dual (q:=q) (e:=e) (o:=o) (aU i) (aV j)),
    ← fun i j => Rep.apply (Rep.start (e:=e) (aU i)) (Rep.start (e:=e) (aU j)),
    ← fun i j => Rep.apply (Rep.finish (o:=o) (aU i)) (Rep.finish (o:=o) (aU j)),
    ← fun i j => Rep.apply (Rep.start (e:=e) (aV i)) (Rep.start (e:=e) (aV j)),
    ← fun i j => Rep.apply (Rep.finish (o:=o) (aV i)) (Rep.finish (o:=o) (aV j))]
  exact z

set_option maxHeartbeats 800000 in
theorem polynomial (p : 0 ≤ β) (j l : ℕ)
    (e : v = r+1+s) (o : t = n+1+r) (q : u = t+1+v)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i)) :
    comparison e o q X Y 1 (approx β j l) (approx β j l) (approx β j l) := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  exact at_gate (p:=p) (j:=j) (W:=F) (d₀:=h) T e o q x y

#print axioms at_gate
#print axioms polynomial

end YMCS.Marked.CrossTrace
