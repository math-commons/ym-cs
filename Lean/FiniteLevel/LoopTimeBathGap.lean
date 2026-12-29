import LoopTimeBathClamp
/-!
# Passage of the thermal trace exponent to the reduced Wilson dynamics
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
variable {c d r s n t l m : ℕ} {w : Mesh 1} {μ z : ℝ} {P : Period → ℝ}

variable {I : Type} {f : Filter I} {L : I → ℕ} {W : I → Mesh 1}
    {C : Choices L W}

variable (a : Prepared f l μ L W) (b : (series L W C).HasLimit f l S)

include a b

lemma positive_row (v : TestWord) (p : 0 < m) :
    Tendsto (fun j => shiftedRow C l v j m) f (𝓝 (channel S v m)) := by
  have y : (series L W C).At f (fun _ => 1) 0 := by
    simpa only [Grid.At,series,Int.cast_one,mul_one] using a.finer
  have h := y.add ((a.clock C).scale m)
  rw [zero_add,← NNReal.coe_natCast] at h
  exact (Complex.continuous_re.tendsto _).comp (b.splice (witness v) (witness v)
    (s:=(m:ℝ≥0)) (by positivity) h)

lemma positive_bend (v : TestWord) (p : 0 < m) :
    Tendsto (fun j => secondDifference (shiftedRow C l v j) m) f (𝓝 (bendAt S v m)) :=
  ((positive_row a b v p).sub (positive_row a b v (by omega : 0 < m+1))).sub
    ((positive_row a b v (by omega : 0 < m+1)).sub (positive_row a b v (by omega : 0 < m+2)))

theorem common_bound [f.NeBot] :
    ∃ D : ℝ, ∀ v : TestWord, ∀ m : ℕ, 0 < m → bendAt S v m ≤ D * Real.exp (-μ)^m := by
  obtain ⟨D,h⟩ := a.all_channels C
  refine ⟨D,fun v n p => le_of_tendsto (positive_bend a b v p) ?_⟩
  filter_upwards [h v,a.larger.eventually (eventually_ge_atTop n)] with j c k
  exact c n (by omega)

theorem bath_decay [f.NeBot] : Time.Decay S μ := by
  obtain ⟨D,h⟩ := common_bound a b
  exact fun v => ⟨D,((eventually_gt_atTop (0:ℕ)).mono (h v)).frequently⟩

theorem bath_gap [f.NeBot] (p : 0 < μ) : Grid.HasGap μ S :=
  fun _ _ _ _ A => (A.gap_iff_sparse p).mpr (bath_decay a b)

omit a b in
theorem every {L : ℕ → ℕ} {W : ℕ → Mesh 1} (d : Prepared atTop l μ L W) (p : 0 < μ)
    (C : Choices L W) : (series L W C).Every l (Grid.HasGap μ) :=
  fun φ e _ h => bath_gap (C := fun j => C (φ j)) (d.along e.tendsto_atTop) h p

end Bath

#print axioms Bath.positive_row
#print axioms Bath.positive_bend
#print axioms Bath.common_bound
#print axioms Bath.bath_decay
#print axioms Bath.bath_gap
#print axioms Bath.every

end YMCS.Torus.WilsonLoop.Time
