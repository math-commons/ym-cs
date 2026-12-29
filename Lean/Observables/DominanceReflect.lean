import DominanceStrip

/-!
# Disjoint coordinate reflections commute and preserve transverse locality
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner.Dominance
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

open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
variable {V : Cutoff.Panel} {A : WilsonSlice.Mat V.J} {W : Fin m → WilsonSlice.Mat V.J}
variable {Y : ℕ → Cutoff.Panel} {q δ ε : ℝ} {k₀ K₁ : ℕ}

variable {c₀ : Fin m → ℂ}

variable {C₁ C₂ : ℝ}

variable {G : Gate (model p j h) I} {M₀ M₁ : WilsonSlice.Mat I}

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

variable {n₀ s₀ : ι → ℕ} {Z₀ : ι → Fin m → ℂ}

variable {Q : ℕ → Fin 2 → Fin 2 → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace
variable {A₀ : ℕ → Fin m → Fin m → ℂ}

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

variable {t₁ : ι → ℕ}

open Freeze
open Five.Exterior.Counts (RangeCost stretch distanceRate excessAt toll slope diag)
variable {M E : ℝ} {t₂ : ℕ}

lemma back_comm (h : e ≠ d) (r : ℕ) (f : Input → ℂ) :
    back d r (back e r f) = back e r (back d r f) := by
  funext U
  simp only [Freeze.back,starRingEnd_self_apply]
  refine congrArg f (funext fun z => ?_)
  have a : endRow r r d (endRow r r e z.1 z.2) z.2 =
      endRow r r e (endRow r r d z.1 z.2) z.2 := by
    funext k
    simp only [endRow]
    split_ifs <;> simp_all
  simp only [endView,a]
  split_ifs <;> rfl

lemma back_mul (d : Axis) (r : ℕ) (f g : Input → ℂ) :
    back d r (f * g) = back d r f * back d r g := by
  funext U
  simp only [Freeze.back,Pi.mul_apply,map_mul]

lemma push_mul (d : Axis) (r : ℕ) (f g : Input → ℂ) :
    push d r (f * g) = push d r f * push d r g := rfl

lemma double_comm (h : e ≠ d) (r : ℕ) (f : Input → ℂ) :
    double r d (double r e f) = double r e (double r d f) := by
  simp only [double,Freeze.face,push_mul,back_mul]
  rw [push_other h,push_back h,back_comm h,push_back (Ne.symm h)]
  exact mul_mul_mul_comm ..

lemma double_turn (P : Rigid.Order) (d : Axis) (r : ℕ) (f : Input → ℂ) :
    rename P (double r d f) = double r (P d) (rename P f) := by
  unfold double Freeze.face
  rw [← push_turn,← back_turn]
  rfl

lemma sidewise (v : With d r f) (u : e ≠ d) (s : ℕ) : With d r (double s e f) := by
  refine ⟨v.1.face v.1 _ _ _,fun U V h => ?_⟩
  refine congrArg₂ (· * ·) ((v.push u (s+0+1)).2 U V h) (congrArg conj (v.2 _ _ ?_))
  intro x i a b
  have z : endRow s s e x i d = x d := by simp [endRow,Ne.symm u]
  have y := h (endRow s s e x i) i (z.le.trans a) (by simpa only [z] using b)
  simp only [endView,y]

#print axioms back_comm
#print axioms back_mul
#print axioms push_mul
#print axioms double_comm
#print axioms double_turn
#print axioms sidewise

end YMCS.Marked.Corner.Dominance
