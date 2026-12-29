import StripCutWordBandEnergyTrace
/-! The delayed squared commutator bounds each compact forward band at its original time-two weight, without squaring the decay rate. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma Frame.delayed_energy (e : Frame β k j u H P) (m n : ℕ) (r : 0 < s) :
    energy s (delayed β k j u m n s) =
      powerCost H P m (s-1+n) s / den H d m (s-1+n) s := by
  rw [energy,e.delayed_read m n (by omega : 2*s-2 ≤ 4*s-1) r,
    e.delayed_read m n (by omega : 2*s ≤ 4*s-1) r,
    e.delayed_read m n (by omega : 2*s-1 ≤ 4*s-1) r,← add_div,← mul_div_assoc,
    ← sub_div,← mul_div_assoc,← expand_cost P m _ r,pulse_norm]
  simp only [show m+(4*s-1-(2*s-2))+1=m+2*s+2 by omega,
    show m+(4*s-1-2*s)+1=m+2*s by omega,
    show m+(4*s-1-(2*s-1))+1=m+2*s+1 by omega,
    show n+(2*s-2)+1=s-1+n+s by omega,
    show n+2*s+1=s-1+n+s+2 by omega,
    show n+(2*s-1)+1=s-1+n+s+1 by omega]

lemma shifted_cost (P : WilsonSlice.Mat H.J) (m n s r : ℕ) :
    powerCost H P m (n+r*s) s =
    total H P m n 1 (fun a b => (b^s)^r * linkSquare s a b) := by
  unfold powerCost total
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [weight,ratioPower,pow_one,show n+r*s+1=n+1+s*r by ring,pow_add,pow_mul]
  ring

theorem Frame.energy_lower {l v : ℝ} (e : Frame β k j u H P) (p : 0 ≤ β)
    (h : 0 ≤ l) (b : v ≤ 1) (m r : ℕ) (z : 0 < s) :
    l^r*(1-v)^2 * sector H P d (m+r*s) (s-1) s l v ≤
      energy s (delayed β k j u m (r*s) s) := by
  rw [e.delayed_energy _ _ z,shifted_cost,same_den,sector,shift_left,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (e.pos p _ _ _).le
  simp only [total,mul_sum,ratioPower,pow_one]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (link_lower ((basis H).nn _) ((basis H).nn _) h b r z)
    (weight_nonneg _ _ _)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
