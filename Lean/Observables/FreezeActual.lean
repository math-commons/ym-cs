import FreezeCross

/-!
# Uniform physical decay to the stationary term for every local link test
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

open Five.Exterior.Counts (Ready)
variable {ρ σ : ℝ}

lemma ready_band (p : Ready β l k₀ n ρ) : Band β l k₀ (exp (-ρ)) :=
  (eventually_ge_atTop n).mono fun _ i => p.gap i i le_rfl

lemma exponential (p : 0 < ρ) : exp (-ρ) ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(exp_pos _).le,exp_lt_one_iff.mpr (neg_neg_of_pos p)⟩

def Exclusion (β : ℝ) (l : ℕ) (ρ : ℝ) :=
  ∀ (d : Axis) (r : ℕ) (f g : Input → ℂ), With d r f → With d r g →
    ∀ s : ℕ, ‖pair β l d r s f g - remoteValue β l d r f g‖ ≤
      exp (-ρ * s) * √(square β l d r f 0) * √(square β l d r g 0)

theorem local_decay (p : Ready β l k₀ n ρ) : Exclusion β l ρ := by
  obtain ⟨_,_,_,h⟩ := p.stable
  intro d r f g v w s
  have u := (ready_band p).mixed (exponential p.rate) h v w s
  rw [mul_comm (-ρ),exp_nat_mul]
  refine le_of_sq_le_sq (u.trans_eq ?_) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (nn h v 0),Real.sq_sqrt (nn h w 0)]
  ring

theorem physical (p : ThermalBound.Scalar l r) :
    ∃ k₀ σ δ, 0 < k₀ ∧ k₀ ≤ r ∧ 0 < σ ∧ 0 < δ ∧
      ∀ w : Mesh 1, w.a < δ →
        (∃ m₀ μ, m₀ ≤ k₀ ∧ Thermodynamic (beta 1 w.a) l m₀ μ) ∧
        Band (beta 1 w.a) l k₀ (exp (-(σ*w.a))) ∧
        Exclusion (beta 1 w.a) l (σ*w.a) := by
  obtain ⟨k₀,σ,y,v,g,a⟩ := Five.Exterior.Counts.physical p
  obtain ⟨L,u⟩ := a.exists
  obtain ⟨δ,o,b⟩ := u.fine
  refine ⟨k₀,σ,δ,y,v,g,o,fun w t => ?_⟩
  have j := (b w t).1
  exact ⟨j.stable,ready_band j,local_decay j⟩

#print axioms ready_band
#print axioms exponential
#print axioms local_decay
#print axioms physical

end YMCS.Marked.Corner.Freeze
