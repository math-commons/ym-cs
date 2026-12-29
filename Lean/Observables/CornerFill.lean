import CornerDirection

/-!
# Charge the empty part of each successive row at its actual transverse lengths
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

def edge (R U : Axis → ℕ) (d : Axis) := Chart.span (R d) (U d)

def cut (L R U : Axis → ℕ) (d : Axis) :=
  Function.update L d (edge R U d)

def copy (R U : Axis → ℕ) (d : Axis) := tile (R d) d (U d)

def fill (R U : Axis → ℕ) (d e o : Axis) (f : Input → ℂ) :=
  copy R U o (copy R U e (copy R U d f))

def expense (β : ℝ) (l : ℕ) (L R U : Axis → ℕ) (d e o : Axis) :=
  resize β l (cut (cut L R U d) R U e) o (edge R U o) +
    ((2*U o:ℕ):ℝ) * (resize β l (cut L R U d) e (edge R U e) +
      ((2*U e:ℕ):ℝ) * resize β l L d (edge R U d))

lemma order (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (a : Axis) : a=d ∨ a=e ∨ a=o := by
  fin_cases a <;> fin_cases d <;> fin_cases e <;> fin_cases o <;> simp_all

lemma last (L R U : Axis → ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) :
    cut (cut (cut L R U d) R U e) R U o = edge R U := by
  funext a
  rcases order p q m a with rfl|rfl|rfl <;> simp [cut, *]

lemma copy_cont (w : Continuous f) (R U : Axis → ℕ) (d : Axis) :
    Continuous (copy R U d f) := tile_cont w _ _ _

theorem rows (v : 0 ≤ β) (l : ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o)
    (w : Continuous f) (z : ∀ a, Local (R a) a f)
    (u : ∀ a, 0 < U a) (b : ∀ a, edge R U a ≤ L a) :
    single β l L f ^ (2*U d * (2*U e) * (2*U o)) ≤
      single β l (edge R U) (fill R U d e o f) * exp (expense β l L R U d e o) := by
  have x := read v l L (z d) w (u d) (b d)
  have y := read v l (cut L R U d) ((z e).tile_other p (R d) (U d)) (copy_cont w ..)
    (u e) (by rw [cut,Function.update_of_ne p.symm]; exact b e)
  have a := ((z o).tile_other q (R d) (U d)).tile_other m (R e) (U e)
  have t := read v l (cut (cut L R U d) R U e) a (copy_cont (copy_cont w ..) ..)
    (u o) (by rw [cut,Function.update_of_ne m.symm,cut,Function.update_of_ne q.symm]; exact b o)
  have k := Shell.Unpaired.chain (x:=single β l L f) (norm_nonneg _) _ _
    (Shell.Unpaired.chain (norm_nonneg _) _ _ x y) t
  rw [← last L R U p q m]
  exact k

#print axioms order
#print axioms last
#print axioms copy_cont
#print axioms rows

end YMCS.Marked.Corner
