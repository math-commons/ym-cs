import FreezeSchwarz

/-!
# A transverse difference has vanishing correlations with every remote translate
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

def diff (e : Axis) (t : ℕ) (f : Input → ℂ) := push e t f - f

lemma With.diff (v : With d r f) (z : e ≠ d) (t : ℕ) : With d r (Freeze.diff e t f) :=
  (v.push z t).sub v

lemma limit_push (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (z : e ≠ d) (r s : ℕ) :
    ∃ x, Tendsto (fun k => pair β l d r s (push e k f) g) atTop (𝓝 x) := by
  obtain ⟨x,y⟩ := separate h (v.push d (r+s+1)) (w.back d r) e
  refine ⟨x,y.congr fun k => ?_⟩
  rw [pair,face,push_other z]

lemma diff_zero (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (z : e ≠ d) (r s t : ℕ) :
    Tendsto (fun k => pair β l d r s (push e k (diff e t f)) g) atTop (𝓝 0) := by
  obtain ⟨x,y⟩ := limit_push h v w z r s
  have a : Tendsto (fun k => k+t) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k t) tendsto_id
  have b := (y.comp a).sub y
  rw [sub_self] at b
  refine b.congr fun k => ?_
  have q : push e k (diff e t f) = push e (k+t) f - push e k f := by
    rw [push_add];rfl
  rw [q,pair_sub h (v.push ..) (v.push ..) w]
  rfl

def stack (f : Input → ℂ) (e : Axis) (m k : ℕ) (i : Fin m) := push e (i.val*k) f

lemma With.stack (v : With d r f) (z : e ≠ d) (m k : ℕ) :
    Charted d r (Freeze.stack f e m k) :=
  ⟨fun _ => (v.push z _).1,fun _ => (v.push z _).2⟩

lemma stack_pair (v : Supported f) (z : e ≠ d) (β : ℝ) (l r s k : ℕ)
    (i j : Fin m) (b : i ≤ j) :
    table β l d r (stack f e m k) s i j =
      pair β l d r s (push e ((j.val-i.val)*k) f) f := by
  change pair _ _ _ _ _ (push e (j.val*k) f) (push e (i.val*k) f) = _
  have u : j.val*k = i.val*k + (j.val-i.val)*k := by
    rw [← add_mul,Nat.add_sub_of_le b]
  rw [u,push_add,pair_shift (v.push ..) v z]

#print axioms With.diff
#print axioms limit_push
#print axioms diff_zero
#print axioms With.stack
#print axioms stack_pair

end YMCS.Marked.Corner.Freeze
