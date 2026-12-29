import StripCutWordBandLong
/-! Reserve a fixed integer number of full unit intervals from the outer arc, eventually on every sufficiently large box. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}

def reserve (α : ℕ → ℝ) (R t : ℝ) (r j : ℕ) :=
  ticksAt α R t j - 1 - r * ticksAt α R 1 j

lemma fits (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (a : 0 < R)
    {r : ℕ} (e : (r:ℝ) < t) :
    (∀ᶠ j in atTop, r * ticksAt α R 1 j ≤ ticksAt α R t j - 1) ∧
    Tendsto (fun j => duration α R j (reserve α R t r j)) atTop (𝓝 (t-r)) := by
  have h := (reading_limit p z a ((Nat.cast_nonneg r).trans_lt e)).sub
    ((reading_limit p z a one_pos).const_mul (r:ℝ))
  rw [mul_one] at h
  have f : ∀ᶠ j in atTop, r * ticksAt α R 1 j ≤ ticksAt α R t j - 1 := by
    filter_upwards [h.eventually (lt_mem_nhds (sub_pos.mpr e))] with j u
    have v : ((r * ticksAt α R 1 j:ℕ):ℝ) < ticksAt α R t j := by
      apply lt_of_mul_lt_mul_left _ (div_pos (p j) a).le
      simp only [Cutoff.reading,Nat.cast_mul] at u ⊢
      linarith only [u]
    have b : r * ticksAt α R 1 j < ticksAt α R t j := by exact_mod_cast v
    omega
  refine ⟨f,h.congr' (f.mono fun j u => ?_)⟩
  have b : 1 ≤ ticksAt α R t j := positive_ticks _ _ _ _
  simp only [Cutoff.reading,duration,reserve,Nat.cast_add,Nat.cast_one,Nat.cast_sub u,
    Nat.cast_sub b,Nat.cast_mul]
  ring

lemma fill {M : ℕ → ℕ} (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (a : 0 < R)
    (e : Tendsto (fun j => duration α R j (M j)) atTop (𝓝 t)) (x : ℕ) :
    Tendsto (fun j => duration α R j (M j+x*ticksAt α R 1 j)) atTop (𝓝 (t+x)) := by
  have y := e.add ((reading_limit p z a one_pos).const_mul (x:ℝ))
  rw [mul_one] at y
  refine y.congr' (.of_forall fun _ => ?_)
  simp only [duration,Cutoff.reading,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
  ring

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
