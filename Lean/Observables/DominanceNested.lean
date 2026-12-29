import DominanceResize

/-!
# One comparison factor suffices for any two boxes inside a long interval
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

open Five.Exterior.Counts (excess_line excess_rotate stretch_pos toll_nn toll_succ toll_zero)
variable {J₀ : ℕ}

open Five.Exterior.Counts (discarded split_heat retained_range size_hi)

open Clover (mirrorSite pointwise)

variable {j₀ s₀ s₁ t₀' : ℕ}

structure Frame (β : ℝ) (l k n s : ℕ) (M : ℝ) : Prop where
  low : n ≤ s
  reach : ∃ J, RangeCost β l k n J ∧ exp (stretch k M*n)*n ≤ (J:ℝ) ∧ s ≤ J

lemma Frame.edge (g : Frame β l k₀ n s₀ M)
    (h : Squared r f) (e : 2*(r+1) < n) (w : a ∈ Set.Icc n s₀)
    (v : b ∈ Set.Icc n s₀) (y : n ≤ t) (i : t ≤ s) (j : s ≤ s₀) :
    paid β l f a b s ≤ stretchCost k₀ M n s₀ * paid β l f a b t := by
  obtain ⟨_,b₀,u,t₁⟩ := g.reach
  exact along_edge b₀ u h e ⟨w.1,w.2.trans t₁⟩ ⟨v.1,v.2.trans t₁⟩ y i j

theorem Frame.nested (g : Frame β l k₀ n s₀ M) (h : Squared r f) (e : 2*(r+1) < n)
    (i : n ≤ a) (j : n ≤ b) (k : n ≤ t) (u : a ≤ x) (v : b ≤ y) (w : t ≤ z)
    (p : x ≤ s₀) (q : y ≤ s₀) (m : z ≤ s₀) :
    paid β l f x y z ≤ stretchCost k₀ M n s₀ ^ 3 * paid β l f a b t := by
  have b₀ := h.turn cyc
  have A := g.edge h e (a:=x) (b:=y) ⟨i.trans u,p⟩ ⟨j.trans v,q⟩ k w m
  have B := g.edge b₀ e (a:=t) (b:=x) ⟨k,w.trans m⟩ ⟨i.trans u,p⟩ j v q
  have C := g.edge (b₀.turn cyc) e (a:=b) (b:=t) ⟨j,v.trans q⟩ ⟨k,w.trans m⟩ i u p
  rw [← paid_turn h,← paid_turn h] at B
  rw [← paid_turn b₀,← paid_turn b₀,← paid_turn h,← paid_turn h] at C
  have o : 0 ≤ stretchCost k₀ M n s₀ := (exp_pos _).le
  rw [pow_succ,sq,mul_assoc,mul_assoc]
  exact A.trans (mul_le_mul_of_nonneg_left (B.trans (mul_le_mul_of_nonneg_left C o)) o)

lemma framed (a : Ready β l k₀ j₀ M) (b : Large k₀ M j₀) (h : j₀ ≤ n)
    (d : n ≤ s) (v : (s:ℝ) ≤ exp (stretch k₀ M*n)*n) :
    Frame β l k₀ n s M := by
  obtain ⟨J,g,u,_⟩ := reach a b h
  exact ⟨d,J,g,u,Nat.cast_le.mp (v.trans u)⟩

#print axioms Frame.edge
#print axioms Frame.nested
#print axioms framed

end YMCS.Marked.Corner.Dominance
