import FreezeFar

/-!
# Distant copies of a transverse difference have a scalar limiting Gram matrix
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

def copies (β : ℝ) (l : ℕ) (d e : Axis) (r m t : ℕ) (f : Input → ℂ) (s k : ℕ) :=
  table β l d r (stack (diff e t f) e m k) s

lemma above (h : Thermodynamic β l m₀ μ) (v : With d r f) (z : e ≠ d) (s t : ℕ)
    (i j : Fin m) (a : i < j) :
    Tendsto (fun k => copies β l d e r m t f s k i j) atTop (𝓝 0) := by
  have p : 1 ≤ j.val-i.val := by omega
  have w := (v.diff z t).1
  have b := diff_zero h v.1 w z r s t
  exact (b.comp (Five.Exterior.Counts.scale_top p)).congr fun k =>
    (stack_pair w z β l r s k i j a.le).symm

def identity (m : ℕ) (c : ℂ) (i j : Fin m) := if i=j then c else 0

lemma copies_limit (h : Thermodynamic β l m₀ μ) (v : With d r f) (z : e ≠ d) (s t : ℕ)
    (i j : Fin m) :
    Tendsto (fun k => copies β l d e r m t f s k i j) atTop
      (𝓝 (identity m (pair β l d r s (diff e t f) (diff e t f)) i j)) := by
  have w := v.diff z t
  rcases lt_trichotomy i j with a|a|a
  · rw [identity,if_neg a.ne]
    exact above h v z s t i j a
  · subst j
    rw [identity,if_pos rfl]
    refine tendsto_const_nhds.congr fun k => ?_
    rw [copies,stack_pair w.1 z β l r s k i i le_rfl,Nat.sub_self,zero_mul,push_zero]
  rw [identity,if_neg a.ne']
  have b := Complex.continuous_conj.continuousAt.tendsto.comp (above h v z s t j i a)
  rw [map_zero] at b
  exact b.congr fun k => (forms h (w.stack z m k)).symm s j i

lemma quad_identity (z : Fin m → ℂ) (c : ℂ) :
    quad (identity m c) z = (∑ i, ‖z i‖^2) * c.re := by
  simp [quad,identity,Complex.mul_conj,Complex.normSq_eq_norm_sq,Finset.sum_mul]
  simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sum_const_zero,
    sub_zero]

lemma weight_pos (p : ‖c₀‖ = 1) : 0 < ∑ i, ‖c₀ i‖^2 := by
  obtain ⟨i,a⟩ := Function.ne_iff.mp (show c₀ ≠ 0 by intro e;simp [e] at p)
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,pow_pos (norm_pos_iff.mpr a) _⟩

#print axioms above
#print axioms copies_limit
#print axioms quad_identity
#print axioms weight_pos

end YMCS.Marked.Corner.Freeze
