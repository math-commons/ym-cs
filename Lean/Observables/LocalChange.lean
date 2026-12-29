import LocalSquare

/-!
# Exponential stability for a fixed local reading under changes of time period
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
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

def atBox (β : ℝ) (l : ℕ) (f : Input → ℂ) (a b t : ℕ) := signed β l (dim t a b) f

def rate (μ : ℝ) := exp (-μ/2)

lemma rate_range (a : 0 < μ) : rate μ ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith)⟩

lemma root_estimate (t : ℕ) (p : 0 ≤ D) (e : B^2 ≤ D * exp (-μ*t)) :
    B ≤ √D * rate μ ^ t := by
  have z := Real.sqrt_le_sqrt e
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_mul p,← Real.exp_half,
    show -μ*t/2=(t:ℝ)*(-μ/2) by ring,Real.exp_nat_mul] at z
  exact (le_abs_self B).trans z

lemma signed_rect (l a b r s : ℕ) (β : ℝ) (f : Input → ℂ) :
    signed β l (rect a b r s) f = atBox β l f a b (r+1+s+1) := rfl

theorem local_short (g : Thermodynamic β l m μ) (p : ∀ d, Local r d f)
    (w : Continuous f) (v : 1 ≤ K₀) :
    ∃ D > (0:ℝ), ∀ᶠ t in atTop, ∀ x ∈ Set.Icc t (K₀*t), ∀ y ∈ Set.Icc t (K₀*t),
      ∀ s ∈ Set.Icc (2*t) (K₀*t),
        dist (atBox β l f x y s) (atBox β l f x y (2*t)) ≤ D * rate μ ^ t := by
  obtain ⟨H,h,b⟩ := local_bound g (together_local p 2) (together_cont w r 2)
  obtain ⟨C,c,u⟩ := g.price v
  refine ⟨√(H*C),by positivity,?_⟩
  filter_upwards [b,u,eventually_gt_atTop r] with t b₀ u₀ j
  intro x a y e s k
  let i := t-1
  let n := s-t-1
  obtain ⟨kl,ku⟩ := k
  have z : i+1=t := by unfold i;omega
  have d : n+1 ∈ Set.Icc t (K₀*t) := by unfold n;constructor <;> omega
  have y₀ := u₀ x a y e i n z d
  have f₀ := port_change ((p 2).widen (show r ≤ i by omega)) w g.nn l x y n
  rw [signed_pair (LengthChange.count x y i i) (by omega) (p 2) w,
    signed_rect,signed_rect,show i+1+n+1=s by unfold n;omega,show i+1+i+1=2*t by omega] at f₀
  have h₀ := b₀ ![x,y,i+1+i+1] (by
    intro k
    fin_cases k
    · exact a.1
    · exact e.1
    exact show t ≤ i+1+i+1 by omega)
  rw [chart] at h₀
  rw [dist_eq_norm]
  apply root_estimate _ (by positivity)
  rw [mul_assoc]
  exact f₀.trans (mul_le_mul h₀ y₀ (abs_nonneg _) h.le)

#print axioms rate_range
#print axioms root_estimate
#print axioms signed_rect
#print axioms local_short

end YMCS.Marked.Corner
