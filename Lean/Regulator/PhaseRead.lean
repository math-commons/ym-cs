import PhaseAlgebra
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

/-- Exact log of the relative integral in one small output frame. -/
structure Reading (J : Laws (fine l M)) (D : Window l M) (τ t r : ℝ) (V : Field M)
    (U : Field (fine l M)) (z : ℂ) : Prop where
  give : ∃ (g : Frames M) (L : Field (fine l M) → ℝ)
    (H : Form (Slice.bare l M τ L (rotate g V) U))
    (ν : Measure Colour.Triple) (_ : ν.IsAddHaarMeasure),
    Identifies D H t r ∧ Complex.exp z = relative ν H t r J.a

theorem Reading.phase {U : Field (fine l M)} {z : ℂ} (a : Reading J D τ t r V U z)
    (hs : 0 ≤ heat τ t) (p : 0 < t) (d : 0 < r) (k : J.Regular) (e : J.a U ≠ 0) :
    (J.out D.cut hs).a V ≠ 0 ∧
    ph ((J.out D.cut hs).a V) = ph (J.a U) * ph (Complex.exp z) := by
  obtain ⟨⟨g,L,H,ν,inst,m,y⟩⟩ := a
  have j := m.absolute H ν p d k.a e
  rw [← y] at j
  have b := common_pos H ν p d
  have q := (k.step D hs).a.inv g V
  rw [← q]
  change D.cut.applyK _ _ _ ≠ 0 ∧ ph (D.cut.applyK _ _ _) = _
  rw [j,ph_mul,ph_mul,ph_positive ((Complex.pos_iff (z := (common ν H t r : ℂ))).mpr ⟨b,rfl⟩),one_mul]
  exact ⟨mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr b.ne') e)
    (Complex.exp_ne_zero _),rfl⟩

lemma ph_pair {u v z w : ℂ} (a : u ≠ 0) :
    ‖ph u * ph (Complex.exp z) - ph v * ph (Complex.exp w)‖ ≤
      |z.im-w.im| + ‖ph u - ph v‖ := by
  have h := dist_triangle (ph u * ph (Complex.exp z)) (ph u * ph (Complex.exp w))
    (ph v * ph (Complex.exp w))
  simp only [dist_eq_norm] at h
  refine h.trans ?_
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul,norm_ph a,norm_ph (Complex.exp_ne_zero w),
    one_mul,mul_one]
  exact add_le_add_left (ph_log z w) _

end
end YMCS.Torus.Vacuum.Forest
