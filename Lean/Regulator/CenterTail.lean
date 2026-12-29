import WhiteningSeries
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)

lemma dilate_vanish {J : Type} (w : Weight (J →₀ ℕ)) {G : Series J}
    (f : entry 0 G = 0) (p : 0 < d) (e : d ≤ 1) :
    cost w (dilate d G) ≤ d * cost w G := by
  have h := dilated_constant p.le e G
  rw [f,show atom (0:J →₀ ℕ) 0 = 0 from norm_eq_zero.mp (by rw [norm_atom,norm_zero]),
    sub_zero] at h
  rw [h]
  simpa using dilate_cost p.le e w G 1

lemma base_one (B : Branch l M β τ A) : basePoint B 1 = 0 := by
  rw [basePoint,coord_one,center_one]
  have h : rawCoord l M 1 = 0 := by
    rw [← raw_zero (l := l),raw_coords]
  rw [h]; rfl

namespace Realization

def send (i : MixedIndex l M) := inputRows j.X s.σ t s.b P.y i

theorem send_zero (p : 0 < t) (i : MixedIndex l M) : entry 0 (j.send i) = 0 := by
  have v : Propagation.Box (0 : AngleSlot M → ℝ) := fun _ => by simp
  have e := input_read (y := P.y) j.choice.series 0 v (width_pos s p) i
  have z : lift (atField (s.σ*(s.b/4)*t) (0:AngleSlot M → ℝ)) = 1 := by simp [atField,lift_zero]
  rw [graph_real j.choice _ z (small_one s.next.real),base_one,codeAt,Prod.mk_zero_zero,
    map_zero,smul_zero,Pi.zero_apply,Complex.ofReal_zero] at e
  exact (read_zero _ v).symm.trans e

def static (d : ℝ) (i : Letter l M) :=
  (1/16:ℝ) • extendLow (dilate d (j.send (.inr i))) l

theorem static_price (p : 0 < t) (a : t ≤ 1/2)
    (pd : 0 < d) (ed : d ≤ P.cap) :
    Rows (marks l M) (marks l M) P.ha.le d (j.static d) := by
  have e := ed.trans P.small
  have f : P.α ≤ r := P.le.trans (by linarith)
  have c := fits_input P.recipe j.choice.series s.factor p a P.fit.1 P.ha.le f
  intro i
  rw [static,scaleCost,abs_of_pos (by norm_num : (0:ℝ) < 1/16)]
  have h := (extend_cost P.ha.le _ {marks l M i}).trans
    (dilate_vanish _ (j.send_zero p (.inr i)) pd e)
  have m₀ := h.trans (mul_le_of_le_one_right pd.le (c (.inr i)))
  exact (mul_le_of_le_one_left (SpatialCost.nonneg _ _) (by norm_num : (1:ℝ)/16 ≤ 1)).trans m₀
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
