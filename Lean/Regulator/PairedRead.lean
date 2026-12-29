import CenterRead
import PatchMoment
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
open Cells
variable {l : ℕ+} {J : Laws (fine l M)} {D : Window l M} {τ t r n C w : ℝ}

variable {o : Quantity} {β : ℝ} {k : ℤ} {Y' : Laws N}

/-- Two finite histories at the same cutoff. The left site count is w
times the right one. At a loss comparison the initial values coincide
exactly. At a signed comparison the free determinant must be included. -/
inductive PairedRead (o : Quantity) (w C : ℝ) :
    {M N : Shape} → Laws M → Laws N → ℝ → Prop where
  | bare {M N : Shape} {β : ℝ} {k : ℤ} {n : ℝ}
      (a : 0 < n)
      (v : o = .signed → Nonempty (PairedPatch
        (log ‖(Laws.start M β k).a 1‖) (log ‖(Laws.start N β k).a 1‖) w n C)) :
      PairedRead o w C (Laws.start M β k) (Laws.start N β k) n
  | next {M N : Shape} {l : ℕ+} {J : Laws (fine l M)} {I : Laws (fine l N)}
      {D : Window l M} {E : Window l N} {s n m : ℝ}
      (step : PairedRead o w C J I m) (h : 0 ≤ s)
      (a : 0 < n) (down : 2*n ≤ m)
      (u : CenterRead J D s) (v : CenterRead I E s)
      (p : PairedPatch (u.cost o) (v.cost o) w n C) :
      PairedRead o w C (J.out D.cut h) (I.out E.cut h) n

theorem PairedRead.inputs (d : PairedRead o w C Y Y' n) :
    Y.Regular ∧ Y.good ∧ Y'.Regular ∧ Y'.good := by
  induction d with
  | bare => exact ⟨Laws.start_regular _ _ _,Laws.initial _ _ _,
      Laws.start_regular _ _ _,Laws.initial _ _ _⟩
  | next _ h _ _ _ _ _ j =>
    exact ⟨j.1.step _ h,Laws.holds j.2.1 _ h,j.2.2.1.step _ h,Laws.holds j.2.2.2 _ h⟩

theorem PairedRead.control (d : PairedRead o w C Y Y' n) (g : 0 ≤ w) (c : 0 ≤ C) :
    0 < n ∧ n*|o.value Y - w*o.value Y'| ≤ w*(32*C) := by
  induction d with
  | bare a v =>
    refine ⟨a,?_⟩
    cases o with
    | signed =>
      obtain ⟨e⟩ := v rfl
      exact (e.delta a g c).trans (mul_le_mul_of_nonneg_left (by linarith only [c]) g)
    | loss =>
      simp only [Quantity.value,Laws.zero_loss _ _ (Laws.nonzero _ _ _),mul_zero,
        sub_zero,abs_zero]
      positivity
  | @next M N l J I D E s n m before h a b u v p ih =>
    obtain ⟨f,i,j,t⟩ := before.inputs
    refine ⟨a,?_⟩
    rw [u.read h i f,v.read h t j,
      show ∀ x y z r : ℝ, x+y-w*(z+r) = x-w*z+(y-w*r) by intros; ring]
    have k := mul_le_mul_of_nonneg_right b (abs_nonneg (o.value J-w*o.value I))
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) a.le).trans ?_
    linarith only [ih.2,k,p.delta a g c]

theorem PairedRead.cover (d : PairedRead .loss w C Y Y' n) (g : 0 ≤ w) (c : 0 ≤ C) :
    Y.loss 1 - w*Y'.loss 1 ≤ w*(32*C/n) := by
  obtain ⟨h,v⟩ := d.control g c
  rw [← mul_div_assoc]
  exact (le_abs_self _).trans ((le_div_iff₀' h).mpr v)

theorem PairedRead.thermal (d : PairedRead .signed (1/2) C Y Y' n) (c : 0 ≤ C) :
    2*log ‖Y.a 1‖ - log ‖Y'.a 1‖ ≤ 32*C/n := by
  obtain ⟨h,v⟩ := d.control (by norm_num) c
  have a := (le_abs_self _).trans ((le_div_iff₀' h).mpr v)
  simp only [Quantity.value] at a
  rw [mul_div_assoc] at a
  linarith only [a]

end
end YMCS.Torus.Vacuum.Forest
