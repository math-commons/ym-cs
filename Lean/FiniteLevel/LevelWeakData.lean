import LevelWeakSplit
/-!
# Exact reconstruction by two repeated slots at the winning mode
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Weak
open YMCS.Contour YMCS.Assignment YMCS.Monomials
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    {r : ℝ}
variable (T : Terms ι α E r)
variable [LinearOrder ι] [Fintype ι] [Fintype α] [BorelSpace E]

def data (hr : 0 < r) : Data ι (Owners T) E ℂ where
  S w := T.S w.1
  H w := {w.2.val}
  sub w := singleton_subset_iff.mpr w.2.property
  some w := singleton_nonempty _
  Q := Q r
  measQ := Q_meas r
  Qnn _ := zero_le_one.trans (le_max_left _ _)
  B := max 1 r
  Bnn := zero_le_one.trans (le_max_left _ _)
  top x := max_le_max le_rfl (cut_size hr x)
  d _ := 2
  slot w _ := w.2.val
  mem _ _ := mem_singleton_self _
  C w := T.B w.1
  Cnn w := T.nn w.1
  abs := (hasSum_fintype _).summable
  term := piece T
  meas := piece_meas T
  dep := piece_dep T
  bound w X := by simpa using piece_bound T hr w X
  degree _ := 2
  s := 1
  pos := one_pos
  small := le_rfl

theorem recover (hr : 0 < r) (X : ι → E) (inb : ∀ i, ‖X i‖ ≤ r) :
    (data T hr).sum univ X = ∑ a, T.f a X := by
  simp only [Data.sum,subset_univ,ite_true,tsum_fintype]
  change (∑ w : Σ a, ↥(T.S a), piece T w X) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  change (∑ e ∈ (T.S a).attach, part (T.S a) (Q r) e.val (pull T a) X) = _
  rw [sum_attach (T.S a) (fun i => part (T.S a) (Q r) i (pull T a) X)]
  rw [reconstruct (T.some a) (Subset.refl _)]
  unfold pull
  congr 1
  exact funext fun i => if_pos (inb i)

#print axioms recover

end Weak

end YMCS.Level.PureGuard
