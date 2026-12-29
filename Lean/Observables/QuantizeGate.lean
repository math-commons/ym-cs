import QuantizeClosure

/-!
# Using one gate and an exact blank index for every entry
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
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

open CrossTrace (Grid Tests Probe approx raw prob Tracks duo earlyPart latePart)


variable {o : Fin m} {P Q : Grid m} {D : Table m}
variable {α : Type} {L : Filter α} {P' Q' : α → Grid m} {D' : α → Table m}

open CrossTrace (Rep represent blank)
variable {X Y : Tests a b r m}
variable {W : AllMat (Row (dim 1 a b)) → Mat J} {d₀ : Amplifies (fun z => z^l) W}

lemma empty_mul (T : Gate (model p j h) I) (e : v = r+1+s) :
    emptyMatrix T v = emptyMatrix T s * emptyMatrix T r := by
  unfold emptyMatrix
  rw [← T.join e]
  congr 1
  simp [concat,Mask.both,Mask.mul,Mask.pull,Mask.empty]

lemma represent_fixed (T : Gate (model p j h) I) {f : Interior N r → ℂ} (a : Continuous f) :
    ∃ A, Rep T f A ∧ (f = (fun _ => 1) → A = emptyMatrix T r) := by
  by_cases g : f = (fun _ => 1)
  · rw [g]
    exact ⟨_,blank T r,fun _ => rfl⟩
  obtain ⟨A,v⟩ := represent T a
  exact ⟨A,v,fun c => (g c).elim⟩

set_option maxHeartbeats 1200000 in
lemma gate (T : Gate (model (N:=dim 1 a b) p j d₀) I)
    (e : v = r+1+s) (k : t = n+1+r) (q : u = t+1+v) (w : v = t+1+t)
    (x : ∀ i, Continuous (X i)) (y : ∀ i, Continuous (Y i))
    (g : X o = fun _ => 1) (z : Y o = fun _ => 1) :
    Fits o (fun i j' => approx β j l (earlyPart e (X i)) (earlyPart e (X j')))
      (fun i j' => approx β j l (latePart k (Y i)) (latePart k (Y j')))
      (fun i j' => approx β j l (duo e k q (Y i.2) (X i.1)) (duo e k q (Y j'.2) (X j'.1))) := by
  choose U pU qU using fun i => represent_fixed (N:=dim 1 a b) (r:=r) T (x i)
  choose V pV qV using fun i => represent_fixed (N:=dim 1 a b) (r:=r) T (y i)
  let A := fun i => emptyMatrix T s * U i
  let B := fun i => V i * emptyMatrix T n
  have a : A o = emptyMatrix T v := by unfold A;rw [qU o g,empty_mul T e]
  have b : B o = emptyMatrix T t := by unfold B;rw [qV o z,empty_mul T k]
  have f := fits (o:=o) A B (by rw [b,empty_hermitian]) (by rw [a,b,empty_twice T w])
  simp only [tables,A,B] at f
  simp_rw [fun i j' => Rep.apply (Rep.start (e:=e) (pU i)) (Rep.start (e:=e) (pU j')),
    fun i j' => Rep.apply (Rep.finish (o:=k) (pV i)) (Rep.finish (o:=k) (pV j')),
    fun i j' a b => Rep.apply (Rep.dual (q:=q) (e:=e) (o:=k) (pV j') (pU i))
      (Rep.dual (q:=q) (e:=e) (o:=k) (pV b) (pU a))] at f
  exact f

#print axioms empty_mul
#print axioms represent_fixed
#print axioms gate

end YMCS.Marked.Quantize
