import FrozenTraces

/-!
# Normalize the empty probe and evaluate all three tables on a common gate
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.FrozenRank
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

variable {ξ : ℂ} {ι : Type} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}


open Freeze
open Quantize (Fits Pairs Table)
open CrossTrace (Grid)
open Stress (bareList)
open Five.Exterior.Slab.AlongTime
variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}
variable {L₀ : Fin m → Input → ℂ} {i₀ : Fin m}

variable {T : WilsonSlice.Mat I} {W : Fin m → WilsonSlice.Mat I}

def crossed (r : ℕ) (L₀ : Fin m → Input → ℂ) (i : Pairs m) :=
  face 2 r 0 (L₀ i.1) (L₀ i.2)

lemma retained (y : Charted 2 r L₀) (i : Pairs m) :
    With 2 (r+1+r) (crossed r L₀ i) :=
  face_with (y.within i.1) (y.within i.2)

lemma realize [DecidableEq I] (G : Gate (model p j h) I)
    (v : Continuous f) (r : ℕ) :
    ∃ M₀, Encodes G (sides N) (f ∘ tape (r:=r) N) M₀ ∧
      (f = (fun _ => 1) → M₀ = G.heat (sides N) ^ (r+1)) := by
  by_cases z : f = fun _ => 1
  · rw [z]
    exact ⟨_,Sewing.blank G (sides N) r,fun _ => rfl⟩
  obtain ⟨A,e⟩ := encode G v r
  exact ⟨A,e,fun y => (z y).elim⟩

lemma measure [DecidableEq I] (e : (N 2).val = t) (p₀ : 0 < a)
    (c : t = 2*(r+1)+s+a) (v : Local r 2 f) (w : Local r 2 g)
    (u : Encodes G (sides N) (f ∘ tape (r:=r) N) M₀)
    (z : Encodes G (sides N) (g ∘ tape (r:=r) N) M₁) :
    markedTrace (G.heat (sides N)) M₀ M₁ a s = Corner.raw β l j N (face 2 r s f g) := by
  cases a with
  | zero => omega
  | succ a =>
    have d : (N 2).val = r+s+1+r+1+a+1 := by omega
    exact sewn d rfl v w z u

def unit (r n : ℕ) := r+1+n

def triplet (r n : ℕ) (L₀ : Fin m → Input → ℂ) (E : Shape → (Input → ℂ) → ℂ) :
    Quantize.Triple m :=
  let a := unit r n
  (fun i j => E (dim (4*a) a a) (face 2 r 0 (L₀ i) (L₀ j)),
   fun i j => E (dim (2*a) a a) (face 2 r 0 (L₀ j) (L₀ i)),
   fun i j => E (dim (6*a) a a) (face 2 (r+1+r) (2*n) (crossed r L₀ i) (crossed r L₀ j)))

#print axioms retained
#print axioms realize
#print axioms measure

end YMCS.Marked.Corner.FrozenRank
