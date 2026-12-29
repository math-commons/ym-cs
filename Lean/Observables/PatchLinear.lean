import PatchExp

/-!
# Linear approximation of a compact link on a moving patch
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}


lemma Fast.present (m : Fast R n A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in R.along,
      ∃ X : Two (Series (AngleSlot (R.grid a))),
        (∀ i j, cost (siteCost p.s₂.r p.s₂.disk.data.pos.le (R.base a)) (X i j) ≤
          C * R.t a ^ n) ∧
        ∀ u : AngleSlot (R.grid a) → ℝ, ‖u‖ ≤ p.c → ∀ h : ∀ i, |u i| ≤ 1,
          MeanSeries.read (unitPoint u h) X = A a (expPoint p.t u) := by
  unfold Fast Holds at m
  choose C c w using m
  have f i := Finset.sum_pos (fun j (_ : j ∈ univ) => c i j) univ_nonempty
  refine ⟨∑ i, ∑ j, C i j,Finset.sum_pos (fun i _ => f i) univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (w i))] with a b
  choose X s v using b
  refine ⟨Matrix.of X,fun i j => (s i j).trans ?_,fun u q h => ?_⟩
  · exact mul_le_mul_of_nonneg_right
      ((single_le_sum (f:=C i) (fun j _ => (c i j).le) (mem_univ j)).trans
        (single_le_sum (f:=fun i => ∑ j, C i j) (fun i _ => (f i).le) (mem_univ i)))
      (pow_nonneg (R.pos a).le _)
  ext i j
  exact v i j u q h

open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
lemma Fast.exponential (m : Fast R 2 A) :
    Fast R 4 ((fun a U => NormedSpace.exp (A a U) : Blocks R) - 1 - A) := by
  obtain ⟨C,c,h⟩ := m.present
  have t : Tendsto (fun a => C*R.t a^2) R.along (𝓝 0) := by
    simpa using (R.tends.pow 2).const_mul C
  intro i j
  refine ⟨8*C^2,by positivity,?_⟩
  filter_upwards [h,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with a x e
  obtain ⟨X,b,y⟩ := x
  refine ⟨(NormedSpace.exp X - 1 - X) i j,(row_tail b e.le i j).trans_eq (by ring),?_⟩
  intro u q g
  have w := read_exp (unitPoint u g) X
  rw [y u q g] at w
  rw [Matrix.sub_apply,Matrix.sub_apply,map_sub,map_sub]
  change MeanSeries.read (unitPoint u g) (NormedSpace.exp X) i j -
    MeanSeries.read (unitPoint u g) 1 i j - MeanSeries.read (unitPoint u g) X i j = _
  rw [w,MeanSeries.read_one,y u q g]
  rfl

#print axioms Fast.present
#print axioms Fast.exponential

end YMCS.Marked.XJ.Match.Compatible.LocalLift
