import FreezeDifference

/-!
# Cauchy–Schwarz and monotonicity for individual translated probes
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

def square (β : ℝ) (l : ℕ) (d : Axis) (r : ℕ) (f : Input → ℂ) (s : ℕ) :=
  (pair β l d r s f f).re

lemma Forms.positive (a : Forms A₀) (s : ℕ) : LinkRP.formPositive (A₀ s) := by
  intro z
  let D := ∑ i, ∑ j, z i * conj (z j) * A₀ s i j
  have b : conj D = D := by
    unfold D
    simp only [map_sum,map_mul,starRingEnd_self_apply,a.symm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  refine Complex.nonneg_iff.mpr ⟨a.nn s z,?_⟩
  have o := congrArg Complex.im b
  rw [Complex.conj_im] at o
  change 0 = D.im
  linarith

lemma adjoint (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g) (s : ℕ) :
    conj (pair β l d r s f g) = pair β l d r s g f :=
  (forms h (two v w)).symm s 0 1

lemma cs (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g) (s : ℕ) :
    ‖pair β l d r s f g‖^2 ≤ square β l d r f s * square β l d r g s := by
  obtain ⟨u,e⟩ := realize ((forms h (two v w)).positive s)
  change ‖table β l d r ![g,f] s 0 1‖^2 ≤
    (table β l d r ![g,f] s 1 1).re * (table β l d r ![g,f] s 0 0).re
  rw [← e,← e,← e,self_real,self_real,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma first_entry (A : Fin 2 → Fin 2 → ℂ) : quad A ![1,0] = (A 0 0).re := by
  simp [quad,Fin.sum_univ_two]

lemma nn (h : Thermodynamic β l m₀ μ) (v : With d r f) (s : ℕ) :
    0 ≤ square β l d r f s :=
  ((forms h (two v v)).nn s _).trans_eq (first_entry _)

lemma anti (h : Thermodynamic β l m₀ μ) (v : With d r f) :
    Antitone (square β l d r f) := by
  intro i j t
  have a := (forms h (two v v)).dec ![1,0] t
  simp only [first_entry] at a
  exact a

#print axioms Forms.positive
#print axioms adjoint
#print axioms cs
#print axioms first_entry
#print axioms nn
#print axioms anti

end YMCS.Marked.Corner.Freeze
