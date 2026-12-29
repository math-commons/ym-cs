import FreezeDiagonal

/-!
# The sharp exponential bound on every transverse difference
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

theorem Band.difference (b : Band β l k₀ q) (h : Thermodynamic β l m₀ μ)
    (v : With d r f) (z : e ≠ d) (s t : ℕ) :
    square β l d r (diff e t f) s ≤ q ^ s * square β l d r (diff e t f) 0 := by
  let m := k₀^2+1
  choose Z p g using fun j => bound h ((v.diff z t).stack z m j) b (by unfold m;omega) s
  obtain ⟨c,a,u,y,o⟩ := Padding.unit_subsequence p
  have e (s : ℕ) :=
    quad_limit (A:=fun i => copies β l d e r m t f s (u i))
      o (fun i j => (copies_limit h v z s t i j).comp y)
  have w := le_of_tendsto_of_tendsto (e s) ((e 0).const_mul (q^s)) (.of_forall fun i => g (u i))
  rw [quad_identity,quad_identity,mul_left_comm (q^s)] at w
  exact (mul_le_mul_iff_right₀ (weight_pos a)).mp w

theorem Band.decay (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g)
    (z : e ≠ d) (t : ℕ) :
    Tendsto (fun s => pair β l d r s (diff e t f) g) atTop (𝓝 0) := by
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one a.1 a.2).mul_const
    (square β l d r (diff e t f) 0)
  have y := u.mul_const (square β l d r g 0)
  rw [zero_mul,zero_mul] at y
  have p := y.sqrt
  rw [sqrt_zero] at p
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => le_sqrt_of_sq_le ?_) p
  exact (cs h (v.diff z t) w s).trans
    (mul_le_mul (b.difference h v z s t) (anti h w (Nat.zero_le s)) (nn h w _)
      ((nn h (v.diff z t) _).trans (b.difference h v z s t)))

theorem Band.replace (b : Band β l k₀ q) (a : q ∈ Set.Ico (0:ℝ) 1)
    (h : Thermodynamic β l m₀ μ) (v : With d r f) (w : With d r g)
    (z : e ≠ d) (t : ℕ) :
    Tendsto (fun s => pair β l d r s (push e t f) g - pair β l d r s f g) atTop (𝓝 0) :=
  (b.decay a h v w z t).congr fun s => pair_sub h (v.1.push e t) v.1 w.1 d r s

#print axioms Band.difference
#print axioms Band.decay
#print axioms Band.replace

end YMCS.Marked.Corner.Freeze
