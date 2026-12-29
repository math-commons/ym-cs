import CornerFinalTape

/-!
# Signed reflection positivity with arbitrary nonempty time padding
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

open Clover (endRow endView end_view end_cont mirrorField twice)
variable {D : Gate (model p j h) I} {A : WilsonSlice.Mat I} {q : Interior N r → ℂ}

def both (n r : ℕ) (f : Input → ℂ) (U : Input) := f U * conj (f (endView n r 2 U))

lemma both_cont (z : Continuous f) (n r : ℕ) : Continuous (both n r f) :=
  z.mul (Complex.continuous_conj.comp (z.comp (end_cont ..)))

set_option maxHeartbeats 550000 in
lemma padded [DecidableEq I] (e : (N 2).val = n+1) (c : n = r+1+s+1+r)
    (z : Local r 2 f) (g : Encodes D (sides N) (f ∘ tape (r:=r) N) A) :
    trace (Aᴴ * (D.heat (sides N) ^ (s+1) * A)) = raw β l j N (both n r f) := by
  have y := Sewing.Encodes.multiply c
    (Sewing.Encodes.multiply rfl g (Sewing.blank D (sides N) s)) g.reverse
  rw [Sewing.trace_marked e y]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [mul_one,match_left,match_right]
  rw [cut_crop _ _ _ (by omega),zero_add,show r+1+s+1 = n-r by omega]
  exact congrArg (charge β j l U * ·) (congrArg₂ (· * ·) (initial e z (by omega) U)
    (congrArg conj (final_tape e z (by omega) U)))

theorem both_nonneg (e : (N 2).val = n+1) (c : 2*(r+1) ≤ n) (z : Local r 2 f)
    (w : Continuous f) (v : 0 ≤ β) (l j : ℕ) :
    0 ≤ raw β l j N (both n r f) := by
  obtain ⟨J,g,d,b₀,F,h,_⟩ := unpaired (filled (Row N)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (Plane.model (N := N) v j h)
  obtain ⟨A,m⟩ := encode (N:=N) (p:=v) (h:=h) T w r
  let s := n-2*(r+1)
  have b : n = r+1+s+1+r := by unfold s; omega
  rw [← padded e b z m,← Matrix.mul_assoc]
  exact (((T.positive (μ:=sides N)).pow (s+1)).conjTranspose_mul_mul_same A).trace_nonneg

#print axioms both_cont
#print axioms padded
#print axioms both_nonneg

end YMCS.Marked.Corner
