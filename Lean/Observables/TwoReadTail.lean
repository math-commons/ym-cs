import TwoReadEstimate

/-!
# Control the unmarked remainder at every later time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type} [Fintype ι]
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}

lemma leftOver_eq (h : HeatList f W) (p : 0 < T) (d : ℕ) :
    leftOver f W d T = ∑' i : ℕ, unitWeight W (i+d) ^ T := by
  have b := heat_mass_sum h p
  rw [leftOver,← b.tsum_eq,← b.summable.sum_add_tsum_nat_add d,add_sub_cancel_left]

lemma leftOver_decreases (h : HeatList f W) (d : ℕ) (p : 0 < U) (u : U ≤ T) :
    leftOver f W d T ≤ leftOver f W d U := by
  have q := p.trans_le u
  rw [leftOver_eq h q,leftOver_eq h p]
  refine Summable.tsum_le_tsum (fun i => ?_)
    ((summable_nat_add_iff d).mpr (heat_mass_sum h q).summable)
    ((summable_nat_add_iff d).mpr (heat_mass_sum h p).summable)
  rcases (unit_bounds h (i+d)).1.eq_or_lt with b|b
  · rw [← b,zero_rpow q.ne',zero_rpow p.ne']
  exact rpow_le_rpow_of_exponent_ge b (unit_bounds h _).2 u

lemma leftOver_two (h : HeatList f W) (T : ℝ) :
    leftOver f W 2 T = heatMass f W T - (1 + unitWeight W 1 ^ T) := by
  rw [leftOver,sum_range_succ,sum_range_succ,sum_range_zero,Stress.unit_top h,one_rpow,zero_add]

lemma leftOver_pos (h : HeatList f W) (d : ℕ) (p : 0 < U) :
    0 ≤ leftOver f W d U := by
  rw [leftOver_eq h p]
  exact tsum_nonneg fun _ => rpow_nonneg (unit_bounds h _).1 _

lemma first_two (h : HeatList f W) (p : 0 < unitWeight W 1) (y : SeriesSpace) (T R : ℝ) :
    Partial W y 2 (T-R/2) = conj (y 0) +
      ((unitWeight W 1 ^ T : ℝ):ℂ) * (((unitWeight W 1 ^ (-(R/2)) : ℝ):ℂ)*conj (y 1)) := by
  rw [Partial,sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  simp only [markedTerm,Stress.unit_top h,one_rpow,Complex.ofReal_one,one_mul,
    sub_eq_add_neg,rpow_add p,Complex.ofReal_mul,mul_assoc]

#print axioms leftOver_eq
#print axioms leftOver_decreases
#print axioms leftOver_two
#print axioms leftOver_pos
#print axioms first_two

end YMCS.Marked.InfiniteBox.Cylinder
