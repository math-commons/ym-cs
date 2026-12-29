import LoopTimeBathSeries
/-!
# Uniform control in every Wilson channel from a matched thermal cost
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bath
open InfiniteBox Rigid
open LengthChange (Port rect square)
open BoxControl (full unit cut fine)
open Five.Exterior.LimitRank (Fast pref)
variable {a b c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

variable {I : Type} {f : Filter I} {L : I → ℕ} {W : I → Mesh 1}
    {C : Choices L W}

lemma bill_unweight {B : ℝ} {u : ℝ} (p : timeWeight μ n * u ≤ B) :
    u ≤ B * (Real.exp (-μ))^(2*n) := by
  rw [← Real.exp_nat_mul]
  push_cast
  rw [show 2*(n:ℝ)*(-μ) = -(2*n*μ) by ring,Real.exp_neg,← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact p

lemma Prepared.clamp (a : Prepared f l μ L W) (C : Choices L W) :
    ∃ D : ℝ, ∀ᶠ j in f, ∀ v : Tape ℤ, fit (cut (W j) (3*L j)) v →
      ∀ m, m ≤ 2*L j →
        secondDifference (linked (beta 1 (W j).a) l (C j) v (step (W j))) m ≤
          D * (Real.exp (-μ))^m := by
  obtain ⟨B,h⟩ := a.cost
  refine ⟨max 4 B,?_⟩
  filter_upwards [h,a.larger.eventually (eventually_gt_atTop 0),(a.grows C).thermal]
    with j q p b v r
  exact linked_compare l (C j) (cube_even _ _) b (fit_window _ v p r)
    (Real.exp_pos _) ((measured _ (C j) v l p r).trans (bill_unweight q))

lemma Prepared.fits (a : Prepared f l μ L W) (C : Choices L W) (x : History) :
    ∀ᶠ j in f, fit (cut (W j) (3*L j))
      (retime ((series L W C).symClock j) x.word) := by
  have g := a.grows C
  have b : ∀ᶠ j in f, ∀ u ∈ x.word.toFinset, (series L W C).symClock j u.1 <
      (L j:ℤ) * step (W j) := by
    apply (eventually_all_finset _).mpr
    intro y _
    have r := (g.odd_at y.1)
    filter_upwards [Tendsto.eventually_lt_const (lt_add_one _) r,
      a.duration.eventually (eventually_gt_atTop (y.1+1))] with j u v
    have p := (mul_lt_mul_iff_right₀ (W j).pos).mp (u.trans v)
    exact_mod_cast p
  filter_upwards [b,g.front x.forward,a.larger.eventually (eventually_gt_atTop 0)]
    with j h z p u q
  refine ⟨(z u q).1,?_⟩
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp q
  have v := h y (List.mem_toFinset.mpr k)
  rw [← width _ p] at v
  dsimp only
  omega

def shiftedRow (C : Choices L W) (l : ℕ) (v : TestWord) (j : I) (m : ℕ) :=
  linked (beta 1 (W j).a) l (C j)
    (retime ((series L W C).symClock j) (witness v).word) (step (W j)) m

lemma Prepared.all_channels (a : Prepared f l μ L W) (C : Choices L W) :
    ∃ D : ℝ, ∀ v : TestWord, ∀ᶠ j in f, ∀ m, m ≤ 2*L j →
      secondDifference (shiftedRow C l v j) m ≤ D * Real.exp (-μ)^m := by
  obtain ⟨D,h⟩ := a.clamp C
  refine ⟨D,fun v => ?_⟩
  filter_upwards [h,a.fits C (witness v)] with j b k
  exact b _ k

end Bath

#print axioms Bath.bill_unweight
#print axioms Bath.Prepared.clamp
#print axioms Bath.Prepared.fits
#print axioms Bath.Prepared.all_channels

end YMCS.Torus.WilsonLoop.Time
