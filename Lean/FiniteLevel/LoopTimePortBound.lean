import LoopTimePort
/-!
# A uniform reflected norm bound on the shorter thermal circle
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

def evaluator (i : Stamp N) (f : Plane.Links N → ℂ)
    (c : Continuous f) (u : ∀ x, ‖f x‖ ≤ 1) : Layer N 2 where
  atSite := Plane.join 0 i
  fn U := f (slice i U)
  cont := c.comp (slice_cont i)
  bound U := u _
  depends U V h := by
    apply congrArg f
    funext a
    exact h _ _ rfl ((by decide : ∀ j : Fin 2, j.castSucc ≠ 2) a.2)

lemma eval_bound (D : Spatial N) (X : Plane.Links N) : ‖D.eval X‖ ≤ 1 :=
  D.bound (Spatial.fill X)

variable (C : ℕ → Spatial (rect a b t t))

def portLayers (r : ℕ) (w : Tape ℤ) (u : Stamp (rect a b r r) → Stamp (rect a b r r)) :
    List (Layer (rect a b r r) 2) :=
  w.map fun x : ℤ × ℕ =>
    let F : Plane.Links (rect a b r r) → ℂ := (C x.2).eval
    have h : Continuous F := by exact (C x.2).cont
    have p : ∀ y, ‖F y‖ ≤ 1 := by intro y; exact eval_bound (C x.2) y
    evaluator (u ((tap r x.1).val : ℤ)) F h p

lemma left_read (r : ℕ) (w : Tape ℤ) (U : Field (rect a b r r)) :
    strip r C w (Plane.early (N:=rect a b r r) (LengthChange.count a b r r) U) =
      Layer.eval (portLayers C r w id) U := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    let j : Fin (r+1+r+1) := ⟨(tap r x.1).val,by have := (tap r x.1).isLt;omega⟩
    change (C x.2).eval (Plane.links (N:=rect a b r r) (LengthChange.count a b r r) U j) *
      strip r C w _ = _ * _
    rw [clock_short,ih]
    rfl

lemma right_read (r : ℕ) (w : Tape ℤ) (U : Field (rect a b r r)) :
    conj (Layer.eval (portLayers C r w id) (LinkRP.reflectField U)) =
      Layer.eval (portLayers C r w (fun x => -x-1)) U := by
  induction w with
  | nil => exact map_one _
  | cons x w ih =>
    let j : Stamp (rect a b r r) := ((tap r x.1).val : ℤ)
    change conj ((C x.2).eval (slice (N:=rect a b r r) j (LinkRP.reflectField U)) *
      Layer.eval (portLayers C r w id) _) = _ * _
    rw [map_mul,ih,link_mirror]
    exact congrArg (· * Layer.eval (portLayers C r w (fun x => -x-1)) U)
      ((C x.2).real (Spatial.fill (slice (N:=rect a b r r) (-j-1) U)))

theorem port_bound (p : EvenBox (rect a b r r)) (β : ℝ) (l : ℕ) (w : Tape ℤ) :
    |square (N:=rect a b r r) (LengthChange.count a b r r) β l (strip r C w)| ≤ 1 := by
  rw [Padding.square_identify _ _ _ _ _ (left_read C r w),XJ.innerRP]
  refine (Complex.abs_re_le_norm _).trans ?_
  let L := portLayers C r w id ++ portLayers C r w (fun x => -x-1)
  have e (U) : Layer.eval L U = Layer.eval (portLayers C r w id) U *
      conj (Layer.eval (portLayers C r w id) (LinkRP.reflectField U)) := by
    rw [right_read,Layer.append]
  simp_rw [← e]
  exact Layer.expectation_bound p β _ L

end Bath

#print axioms Bath.eval_bound
#print axioms Bath.left_read
#print axioms Bath.right_read
#print axioms Bath.port_bound

end YMCS.Torus.WilsonLoop.Time
