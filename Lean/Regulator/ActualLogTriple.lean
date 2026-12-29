import FifthMoment
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

variable {K H T C L δ q d : ℝ} {w : ℕ → ℝ} {R : ℕ}
    {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}

structure Triple where
  a : ℂ
  e : ℂ
  p : ℂ

def Triple.diff (z : Triple) := z.a.re - (z.e.re+z.p.re)/2

structure Measured (J : Laws (fine l M)) (D : Window l M)
    (P : Field (fine l M) → ℝ) (τ t δ : ℝ)
    (V : Field M) (U : Field (fine l M)) (z : Triple) : Prop where
  live : J.live U
  chart : ∃ (H : Form (Slice.bare l M τ P V U))
      (ν : Measure Colour.Triple) (_ : ν.IsAddHaarMeasure),
    Identifies D H t δ ∧
    Complex.exp z.a = relative ν H t δ J.a ∧
    Complex.exp z.e = relative ν H t δ (ec J) ∧
    Complex.exp z.p = relative ν H t δ (pc J)

variable {I : Field (fine l M)} {z : Triple}

theorem Measured.actual (m : Measured J D P τ t δ V I z)
    (p : 0 < t) (a : 0 < δ) (hs : 0 ≤ heat τ t) (h : J.Regular) (y : J.good) :
    (J.out D.cut hs).live V ∧ (J.out D.cut hs).loss V = J.loss I + z.diff := by
  obtain ⟨W,ν,inst,j,e,b,c⟩ := m.chart
  have q := j.increment W ν p a hs h y m.live
    (e ▸ Complex.exp_ne_zero _) (b ▸ Complex.exp_ne_zero _) (c ▸ Complex.exp_ne_zero _)
  rw [← e,← b,← c,logGap,gap,Complex.norm_exp,Complex.norm_exp,Complex.norm_exp,
    Real.log_exp,Real.log_exp,Real.log_exp] at q
  exact ⟨q.1,by rw [Triple.diff,add_comm,← q.2]; abel⟩

theorem Measured.reading {g : Frames M} (m : Measured J D P τ t δ (rotate g V) I z) :
    Reading J D τ t δ V I z.a := by
  obtain ⟨W,ν,inst,j,e,_⟩ := m.chart
  exact ⟨g,P,W,ν,inst,j,e⟩

end
end YMCS.Torus.Vacuum.Forest
