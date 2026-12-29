import LoopTimeSlabGram
/-!
# Raw and cutoff Wilson rows on an odd sampling clock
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

abbrev RowsAt (I : Type) := I → TestWord → ℤ → ℂ

def stamp (G : Grid I) (j : I) (a : TestWord) := retime (G.symClock j) (witness a).word

def rowsAt (G : Grid I) (l : ℕ) : RowsAt I :=
  fun j a => UnitTime.channel (G.beta j) l (G.loops j) (G.stamp j a)

structure RowLimit (G : Grid I) (f : Filter I) (S : Data) (D : RowsAt I) : Prop where
  grows : G.Grows f
  bounded : ∃ C : ℝ, ∀ᶠ j in f, ∀ a r, ‖D j a r‖ ≤ C
  first : ∀ a, Tendsto (fun j => D j a 0) f (𝓝 (scan S a 0))
  positive : ∀ a {s : ℝ≥0} {z : I → ℤ}, 0 < s → G.At f z s →
    Tendsto (fun j => D j a (z j)) f (𝓝 (scan S a s))

theorem HasLimit.row_limit (h : G.HasLimit f l S) : G.RowLimit f S (G.rowsAt l) := by
  refine ⟨h.grows,⟨1,h.grows.even.mono fun _ d _ _ => pair_le _ _ _ d _ _⟩,fun a => ?_,
    fun a _ _ p b => h.splice (witness a) (witness a) p b⟩
  simp only [rowsAt,UnitTime.channel,move_zero,scan,History.later_zero]
  exact h.kernel _ _

open MomentCap

def cutoffRows (G : Grid I) (l m : ℕ) : RowsAt I :=
  fun j a r => regular (G.beta j) l (radiusAt m (G.beta j))
    (read (G.loops j) (reverse (G.stamp j a) ++ move r (G.stamp j a)))

variable {m : ℕ} {D : RowsAt I}

lemma cutoff_error {j : I} (h : Layer.Control (G.box j) (G.beta j) (l:ℤ) m m)
    (a : TestWord) (r : ℤ) :
    ‖G.cutoffRows l m j a r - G.rowsAt l j a r‖ ≤ charge m (G.beta j) := h.estimate _

theorem HasLimit.cutoff_row_limit (h : G.HasLimit f l S) (b : Tendsto G.beta f atTop)
    (c : ∀ᶠ j in f, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    G.RowLimit f S (G.cutoffRows l m) := by
  have q (a : TestWord) (z : I → ℤ) {x : ℂ} (k : Tendsto (fun j => G.rowsAt l j a (z j)) f (𝓝 x)) :
      Tendsto (fun j => G.cutoffRows l m j a (z j)) f (𝓝 x) := by
    have d : Tendsto (fun j => G.cutoffRows l m j a (z j) - G.rowsAt l j a (z j)) f (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (c.mono fun _ p => cutoff_error p _ _) ((charge_small m).comp b)
    simpa only [sub_add_cancel,zero_add] using d.add k
  refine ⟨h.grows,⟨2,?_⟩,fun a => q a (fun _ => 0) (h.row_limit.first a),
    fun a _ z p k => q a z (h.row_limit.positive a p k)⟩
  filter_upwards [c,((charge_small m).comp b).eventually (gt_mem_nhds zero_lt_one)]
    with j d p _ _
  exact (regular_le d _).trans ((add_le_add_right (show charge m (G.beta j) ≤ 1 from p.le) 1)
    |>.trans_eq (by norm_num))

end Grid

#print axioms Grid.HasLimit.row_limit
#print axioms Grid.cutoff_error
#print axioms Grid.HasLimit.cutoff_row_limit

end YMCS.Torus.WilsonLoop.Time
