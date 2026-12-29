import FreezeTape

/-!
# The exact two-insertion identity with arbitrary intervening and remaining lengths
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Freeze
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

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

lemma after_reverse [DecidableEq I] (a : Encodes G (sides N) (g ∘ tape (r:=r) N) M₀)
    (s : ℕ) : Encodes G (sides N) (fun x : Interior N (r+s) =>
      conj ((g ∘ tape N) (mirror (crop r x 0)))) ((G.heat (sides N))^s * M₀ᴴ) := by
  cases s with
  | zero =>
    rw [pow_zero,Matrix.one_mul]
    have k (x : Interior N r) : crop r x 0 = x := by
      ext i <;> simp [crop,Strip.read]
      rw [if_pos (Nat.le_of_lt_succ i.isLt)]
    simp_rw [Nat.add_zero,k]
    exact a.reverse
  | succ s =>
    have y := Sewing.Encodes.multiply (show r+s.succ = r+1+s by omega)
      a.reverse (Sewing.blank G (sides N) s)
    simpa only [mul_one,match_left] using y

set_option maxHeartbeats 550000 in
theorem sewn [DecidableEq I] (e : (N 2).val = n+1) (c : n = r+s+1+r+1+t)
    (a : Local r 2 f) (b : Local r 2 g)
    (u : Encodes G (sides N) (g ∘ tape (r:=r) N) M₀)
    (v : Encodes G (sides N) (f ∘ tape (r:=r) N) M₁) :
    trace (G.heat (sides N) ^ (t+1) * M₁ * G.heat (sides N) ^ s * M₀ᴴ) =
      Corner.raw β l j N (face 2 r s f g) := by
  have y := Sewing.Encodes.multiply c
    (Sewing.Encodes.multiply rfl (after_reverse u s) v) (Sewing.blank G (sides N) t)
  rw [Matrix.mul_assoc,Matrix.mul_assoc, Sewing.trace_marked e y]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [mul_one,match_left,match_right]
  rw [cut_crop _ _ _ (by omega),zero_add,cut_crop _ _ _ (by omega),zero_add,
    cut_crop _ _ _ (by omega),zero_add]
  have d := read_back e b (by omega) U
  have i := read_push (s:=r+s+1) e a (by omega) U
  exact congrArg (charge β j l U * ·)
    ((congrArg₂ (· * ·) (congrArg conj d) i).trans (mul_comm _ _))

#print axioms after_reverse
#print axioms sewn

end YMCS.Marked.Corner.Freeze
