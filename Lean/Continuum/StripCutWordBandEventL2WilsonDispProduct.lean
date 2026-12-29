import StripCutWordBandEventL2WilsonDispWeight
/-! The squared average trace is bounded by a product of single-edge retention factors. Unselected edges may occur repeatedly in the path. -/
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
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]

open Function
variable [Fintype I] [DecidableEq I] [Nonempty J]

lemma weight_le (L : (I → SU) → SU) (B : I → J → SU) :
    weight L B ^ 2 ≤ 1 := by
  let f := fun s => halfTrace (L (select B s))
  have q : (0:ℝ) < Fintype.card (I → J) := by exact_mod_cast Fintype.card_pos
  have u : |mean f| ≤ 1 := by
    rw [mean,abs_div,abs_of_pos q,div_le_one q]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum (s:=univ) (fun s _ => half_bounds (L (select B s)))).trans_eq (by simp)
  exact le_trans (sq_le_sq.mpr (u.trans (le_abs_self _))) (by norm_num)

theorem product (L : (I → SU) → SU) (E : Finset I) (a : ∀ i ∈ E, Once L i)
    (B : I → J → SU) :
    weight L B ^ 2 ≤ ∏ i ∈ E, (1-loss (B i)) := by
  induction E using Finset.induction_on generalizing B with
  | empty => simpa only [prod_empty] using weight_le L B
  | @insert e S h ih =>
    obtain ⟨k,_,G,q⟩ := factor (B e)
    have z := ih (fun i u => a i (mem_insert_of_mem u)) (update B e (fun _ => G))
    rw [prod_insert h,extract (a e (mem_insert_self _ _)) B q,mul_pow,← amplitude q]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine z.trans_eq (prod_congr rfl fun i u => ?_)
    rw [update_of_ne (show i ≠ e from fun t => h (t ▸ u))]

theorem exponential_bound (L : (I → SU) → SU) (E : Finset I) (a : ∀ i ∈ E, Once L i)
    (B : I → J → SU) :
    weight L B ^ 2 ≤ exp (-(∑ i ∈ E, loss (B i))) := by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  refine (product L E a B).trans (prod_le_prod (fun i _ => sub_nonneg.mpr (loss_le _)) ?_)
  intro i _
  linarith only [Real.add_one_le_exp (-loss (B i))]

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
