import CrossTraceLimit

/-!
# Two end strips and their ordered concatenation at a common cutoff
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

abbrev Probe (a b r : ℕ) := Port a b r → ℂ
abbrev Tests (a b r m : ℕ) := Fin m → Probe a b r

def earlyPart (e : v = r+1+s) (f : Probe a b r) : Probe a b v :=
  join (N:=dim 1 a b) e f (fun _ => 1)

def latePart (e : t = n+1+r) (f : Probe a b r) : Probe a b t :=
  join (N:=dim 1 a b) e (fun _ => 1) f

def duo (e : v = r+1+s) (k : t = n+1+r) (g : u = t+1+v)
    (f h : Probe a b r) : Probe a b u :=
  join (N:=dim 1 a b) g (latePart k f) (earlyPart e h)

variable {f g : Probe a b r} {e : v = r+1+s} {o : t = n+1+r} {q : u = t+1+v}

lemma early_cont (h : Continuous f) : Continuous (earlyPart e f) :=
  join_cont (N:=dim 1 a b) e h continuous_const

lemma late_cont (h : Continuous f) : Continuous (latePart o f) :=
  join_cont (N:=dim 1 a b) o continuous_const h

lemma duo_cont (h : Continuous f) (y : Continuous g) : Continuous (duo e o q f g) :=
  join_cont (N:=dim 1 a b) q (late_cont h) (early_cont y)

def approx (β : ℝ) (j l : ℕ) (f g : Probe a b r) :=
  mixedEntry (count a b r r) β j l f g

variable {W : AllMat (Row (dim 1 a b)) → Mat J} {d₀ : Amplifies (fun z => z^l) W}
variable {T : Gate (model (N:=dim 1 a b) p j d₀) I} {A B : Mat I}

set_option maxHeartbeats 800000 in
lemma Rep.apply {f g : Probe a b r} (h : Rep (N:=dim 1 a b) (r:=r) T f A)
    (v : Rep (N:=dim 1 a b) (r:=r) T g B) : gram A B = approx β j l f g := by
  exact Rep.read (N:=rect a b r r) (F:=W) (h:=d₀) (p:=p) (j:=j) (T:=T) h v (count a b r r)

lemma Rep.start (h : Rep (N:=dim 1 a b) (r:=r) T f A) :
    Rep (N:=dim 1 a b) (r:=v) T (earlyPart e f) (emptyMatrix T s*A) :=
  h.joined (blank T s) e

lemma Rep.finish (h : Rep (N:=dim 1 a b) (r:=r) T f A) :
    Rep (N:=dim 1 a b) (r:=t) T (latePart o f) (A*emptyMatrix T n) :=
  (blank T n).joined h o

lemma Rep.dual (h : Rep (N:=dim 1 a b) (r:=r) T f A)
    (w : Rep (N:=dim 1 a b) (r:=r) T g B) :
    Rep (N:=dim 1 a b) (r:=u) T (duo e o q f g) ((emptyMatrix T s*B)*(A*emptyMatrix T n)) :=
  h.finish.joined w.start q

#print axioms early_cont
#print axioms late_cont
#print axioms duo_cont
#print axioms Rep.apply
#print axioms Rep.start
#print axioms Rep.finish
#print axioms Rep.dual

end YMCS.Marked.CrossTrace
