import StripCutWordDouble
/-! A real trace of any cyclic product of positive factors dominated by T is at most the homogeneous trace of T at the same length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open YMCS.StripPrice.Cut (Mat)
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B T P Q : Mat I} {S : Finset (Mat I)} {d m l N : ℕ}

theorem trace_ceiling (t : T ∈ S) (p : ∀ X ∈ S, X.PosSemidef)
    (q : ∀ X ∈ S, (T-X).PosSemidef) (N : ℕ) : Ceiling S N (T^N).trace.re := by
  cases N with
  | zero =>
    intro X h
    rw [zero_product.mp h,pow_zero]
  | succ n =>
    obtain ⟨W,v,h⟩ := (products S (n+1)).exists_max_image (fun A => A.trace.re)
      ⟨T^(n+1),power_product t _⟩
    let C := W.trace.re
    have a : Ceiling S (n+1) C := h
    obtain ⟨X,k,Y,w,e⟩ := step_product.mp v
    have l : n+1 = (n+1)/2 + (n+1)%2 + (n+1)/2 := by omega
    have j := constant_top p a (by omega : (n+1)%2 ≤ 1) l k (r := 1)
      one_pos (by omega) w (by rw [pow_one,e])
    have y : (T^1*X^n).trace.re = C := by
      rw [pow_one]
      have z := trace_pair (q X k) ((p X k).pow n)
      rw [Matrix.sub_mul,trace_sub,Complex.sub_re,← pow_succ',j] at z
      exact le_antisymm (a _ (step_product.mpr ⟨T,t,_,power_product k n,rfl⟩)) (sub_nonneg.mp z)
    have b := constant_top p a (by omega : (n+1)%2 ≤ 1) l t (r := 1)
      one_pos (by omega) (power_product k n) y
    rw [b]
    exact a

lemma chain_in {X : Type} {f : X → Mat I} (a : Fin (d+1) → X) (u : ∀ i, f (a i) ∈ S) :
    chain f d a ∈ products S (d+1) := by
  induction d with
  | zero => exact unit_product.mpr (u 0)
  | succ n ih =>
    rw [chain]
    exact join_product (ih (fun i => a i.succ) (fun i => u i.succ)) (unit_product.mpr (u 0))

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
