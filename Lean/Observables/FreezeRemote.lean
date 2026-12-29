import FreezeDamping

/-!
# The remote pairing ignores each fixed displacement parallel to its cut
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

theorem Band.remote (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (z : e ≠ d) :
    ∃ x, ∀ t, Tendsto (fun s => law β l (push d s (push e t f) * g)) atTop (𝓝 x) := by
  obtain ⟨r,u,y⟩ := enclose v w d
  obtain ⟨x,p⟩ := face_limit h u y.back
  have i : Tendsto (fun s : ℕ => s-(r+1)) atTop atTop := tendsto_atTop.2 fun j =>
    (eventually_ge_atTop (j+r+1)).mono fun _ _ => by omega
  refine ⟨x,fun t => ?_⟩
  have c := (b.replace a h u y.back z t).add p
  rw [zero_add] at c
  refine (c.comp i).congr' ?_
  filter_upwards [eventually_gt_atTop r] with j e
  simp only [Function.comp_apply,pair,sub_add_cancel,face,back_twice y.2,
    show r+(j-(r+1))+1=j by omega]

lemma Band.horizontal (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : Supported f) (w : Supported g)
    (z : e ≠ d) (r : ℕ) :
    ∃ x, ∀ s, Tendsto (fun t => pair β l d r s (push e t f) g) atTop (𝓝 x) := by
  obtain ⟨x,y⟩ := b.remote a h v (w.back d r) z.symm
  refine ⟨x,fun s => (y (r+s+1)).congr fun t => ?_⟩
  rw [pair,face,push_other z]

lemma change (h : Thermodynamic β l m₀ μ) (v : With d r f) (z : e ≠ d) (s t : ℕ) :
    square β l d r (diff e t f) s =
      2 * (square β l d r f s - (pair β l d r s (push e t f) f).re) := by
  have p := (v.push z t).1
  rw [square,diff,pair_sub h p v.1 (p.sub v.1),pair_sub_right h p v.1 p,
    pair_sub_right h p v.1 v.1,pair_shift v.1 v.1 z,← adjoint h (v.push z t) v s]
  simp only [Complex.sub_re,Complex.conj_re,square]
  ring

lemma perpendicular (d : Axis) : ∃ e : Axis, e ≠ d := exists_ne d

#print axioms Band.remote
#print axioms Band.horizontal
#print axioms change
#print axioms perpendicular

end YMCS.Marked.Corner.Freeze
