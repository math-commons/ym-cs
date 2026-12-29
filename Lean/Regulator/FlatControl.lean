import PhaseRead
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

/-- The phase of each flat output is compared to the phase at identity,
so there is no estimate on the field-independent imaginary scalar. -/
def PhaseBound (Y : Laws M) (A F : ℝ) := ∀ V, energy V = 0 →
  Y.a V ≠ 0 ∧ ‖ph (Y.a V) - ph (Y.a 1)‖ ≤ 2*A/F

lemma phase_bare (M : Shape) (β : ℝ) (k : ℤ) (a : 0 ≤ A) (b : 0 < F) :
    PhaseBound (Laws.start M β k) A F := by
  have u (V : Field M) (h : energy V = 0) : 0 < (Laws.start M β k).a V := by
    change 0 < density β k V
    rw [density,gauge,h]
    simpa using WilsonFlat.phase h k
  intro V h
  refine ⟨(u V h).ne',?_⟩
  rw [ph_positive (u V h),ph_positive (u 1 (by simp [energy,face])),sub_self,norm_zero]
  positivity

structure FlatLog (J : Laws (fine l M)) (D : Window l M) (τ t r A B : ℝ) : Prop where
  identity : ∃ z, Reading J D τ t r 1 1 z ∧
    ∀ V, energy V = 0 → ∃ U w, energy U = 0 ∧ Reading J D τ t r V U w ∧
      |w.im-z.im| ≤ A/B

theorem FlatLog.step (a : FlatLog J D τ t r A B) (hs : 0 ≤ heat τ t)
    (p : 0 < t) (d : 0 < r) (x : J.Regular) (b : 0 < B) (v : 0 ≤ A)
    (y : 2*B ≤ F) (u : PhaseBound J A F) :
    PhaseBound (J.out D.cut hs) A B := by
  intro V h
  obtain ⟨⟨z,k,m⟩⟩ := a
  obtain ⟨U,w,q,e,j⟩ := m V h
  have l := u U q
  have i := k.phase hs p d x (u 1 (by simp [energy,face])).1
  have f := e.phase hs p d x l.1
  refine ⟨f.1,?_⟩
  rw [f.2,i.2]
  refine (ph_pair l.1).trans ((add_le_add j l.2).trans ?_)
  have o := div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) v)
    (by positivity : 0 < 2*B) y
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)] at o
  exact (add_le_add_right o _).trans_eq (by ring)

end
end YMCS.Torus.Vacuum.Forest
