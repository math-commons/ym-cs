import BellHigher
/-!
# Removing a moving quadratic polynomial on half the convergence disk
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

variable {f : ℂ → ℂ} {F : I → ℂ → ℂ} {A : I → ℝ}

def cubicPart (f : ℂ → ℂ) (R : ℝ) (d : ℕ) := if d < 3 then 0 else Micro.coef f R d

def jet (f : ℂ → ℂ) (R : ℝ) (z : ℂ) := Micro.coef f R 0 + Micro.coef f R 1 * z + Micro.coef f R 2 * z^2

lemma split (f : ℂ → ℂ) (R : ℝ) (z : ℂ) (m : ℕ) :
    (∑ i ∈ range (m+3), Micro.coef f R i * z^i) =
      jet f R z + ∑ i ∈ range (m+3), cubicPart f R i * z^i := by
  induction m with
  | zero => simp [sum_range_succ,cubicPart,jet]
  | succ m ih =>
    rw [show m+1+3 = m+3+1 by omega,sum_range_succ _ (m+3),sum_range_succ _ (m+3),ih]
    simp only [cubicPart,show ¬m+3 < 3 by omega,if_false,add_assoc]

lemma cubic_bound (h : Micro.Disk f R) (a : ‖z‖ ≤ 1/2) (m : ℕ) :
    ‖f ((R:ℂ)*z) - jet f R z‖ ≤
      (∑ i ∈ range (m+3), ‖cubicPart f R i‖) + 2*(1/2)^(m+3)*(1-1/2)⁻¹ := by
  have b := h.tail a (by norm_num) (m+3)
  rw [split,← sub_sub] at b
  have e : ‖∑ i ∈ range (m+3), cubicPart f R i * z^i‖ ≤
      ∑ i ∈ range (m+3), ‖cubicPart f R i‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith))
  linarith only [(norm_sub_norm_le _ _).trans b,e]

theorem remainder (a : ∀ᶠ i in lmt, Micro.Disk (F i) (A i))
    (e : ∀ m : ℕ, 3 ≤ m → Tendsto (fun i => Micro.coef (F i) (A i) m) lmt (𝓝 0)) (p : 0 < δ) :
    ∀ᶠ i in lmt, ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖F i ((A i:ℂ)*z) - jet (F i) (A i) z‖ < δ := by
  have b : Tendsto (fun n : ℕ => 2*(1/2:ℝ)^(n+3)*(1-1/2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero,zero_mul] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp (tendsto_add_atTop_nat 3)).const_mul 2).mul_const (1-1/2)⁻¹
  obtain ⟨m,q⟩ := (b.eventually_lt_const (half_pos p)).exists
  have t (d : ℕ) (_ : d ∈ range (m+3)) :
      Tendsto (fun i => ‖cubicPart (F i) (A i) d‖) lmt (𝓝 0) := by
    rcases lt_or_ge d 3 with v|v
    · simp [cubicPart,v]
      exact tendsto_const_nhds
    simpa only [cubicPart,if_neg (not_lt.mpr v),norm_zero] using (e d v).norm
  have s := tendsto_finsetSum (range (m+3)) t
  rw [sum_const_zero] at s
  filter_upwards [a,s.eventually_lt_const (half_pos p)] with i r u z w
  linarith only [cubic_bound r w m,q,u]

#print axioms split
#print axioms cubic_bound
#print axioms remainder

end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
