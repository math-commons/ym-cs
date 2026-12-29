import FreezeBlend

/-!
# Normalize the signed tables in ground units before comparing with the thermal band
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

variable {L₀ : Fin m → Input → ℂ}

open InfiniteBox (quad quad_limit)
open Five.Exterior.Slab.AlongTime
variable {Z₁ : ℕ → Fin m → ℂ} {ψ : ℕ → ℕ}

def scaled (β : ℝ) (l a b r n : ℕ) (L₀ : Fin m → Input → ℂ) (s : ℕ) (z : Fin m → ℂ) :=
  exp (Lattice.error β l (ticks r n s) a b) * quad (pairAt β l a b r n L₀ s) z

lemma price (p : 0 ≤ β) (l a b t : ℕ) :
    exp (Lattice.error β l t a b) =
      (Z (dim t a b) β l).re / (bareList l β a b 0) ^ t := by
  rw [Lattice.error,Five.Exterior.Slab.AlongTime.residual,leafLog,exp_sub,exp_nat_mul,
    exp_log (bare_valid (l:ℤ) a b p).top,exp_log (strict_trace _ p _).2]

lemma raw_limit (p : 0 ≤ β) (l a b n s : ℕ)
    (u : ∀ i, Continuous (L₀ i)) (y : Tendsto ψ atTop atTop)
    (e : Tendsto Z₁ atTop (𝓝 c₀)) (r : ℕ) :
    Tendsto (fun i => quad (rawAt β l (ψ i) a b r n L₀ s) (Z₁ i)) atTop
      (𝓝 ((Z (dim (ticks r n s) a b) β l).re * quad (pairAt β l a b r n L₀ s) c₀)) := by
  rw [← quad_scale]
  refine quad_limit e fun i k => ?_
  unfold pairAt atBox
  rw [← marked_eq p]
  exact (marked_limit p _ _ (face_cont (u k) (u i) 2 r s)).comp y

variable {W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}

def sequence (Y : ℕ → Cutoff.Panel) (W₁ : ∀ j, Fin m → WilsonSlice.Mat (Y j).J)
    (r n s j : ℕ) (z : Fin m → ℂ) :=
  path (Y j) (Padding.combine (W₁ j) z) (n+1) s /
    (Cutoff.raw (Y j) 0)^(2*(r+1)+n+1)

lemma sequence_limit (p : 0 ≤ β) (h : ∀ j, Encoded (Y j) β l j a b r L₀ (W₁ j))
    (u : ∀ i, Continuous (L₀ i)) (y : Tendsto ψ atTop atTop)
    (o : Tendsto (fun j => Cutoff.raw (Y (ψ j)) 0) atTop (𝓝 (bareList l β a b 0)))
    (e : Tendsto Z₁ atTop (𝓝 c₀)) (n s : ℕ) :
    Tendsto (fun j => sequence Y W₁ r n s (ψ j) (Z₁ j)) atTop
      (𝓝 (scaled β l a b r n L₀ s c₀)) := by
  have z := raw_limit p l a b n s u y e r
  have q := z.div (o.pow (ticks r n s)) (pow_ne_zero _ (bare_valid _ _ _ p).top.ne')
  rw [scaled,price p,div_mul_eq_mul_div]
  refine q.congr fun j => ?_
  simp only [Pi.div_apply]
  rw [sequence,(h _).path,div_div,ticks,pow_add _ (2*(r+1)+n+1),mul_comm _ (_ ^ (2*s))]

#print axioms price
#print axioms raw_limit
#print axioms sequence_limit

end YMCS.Marked.Corner.Freeze
