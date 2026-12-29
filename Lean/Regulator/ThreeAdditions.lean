import ActualLogTriple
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
variable {G : Field M → Triple} {I : Field (fine l M)}

def scaledLog (z : Field M → ℂ) (B : ℝ) (V : Field M) : ℂ := B * (z V - z 1)

structure Additions (G : Field M → Triple) (r B C : ℝ) (R : ℕ) (w : ℕ → ℝ) where
  signed : Fold.LocalSum (scaledLog (fun V => (G V).a) B) r C R w
  empty : Fold.LocalSum (scaledLog (fun V => (G V).e) B) r C R w
  paired : Fold.LocalSum (scaledLog (fun V => (G V).p) B) r C R w

lemma parts {z : Field M → ℂ}
    (s : Fold.LocalSum (scaledLog z B) r C R w) (m : Small r V) :
    |B*((z V).re-(z 1).re)| ≤ C*energy V + count M*(w R*r^2) ∧
    |B*((z V).im-(z 1).im)| ≤ C*energy V + count M*(w R*r^2) := by
  have a := s.estimate m
  have b := (Complex.abs_re_le_norm _).trans a
  have d := (Complex.abs_im_le_norm _).trans a
  simpa only [scaledLog,Complex.re_ofReal_mul,Complex.im_ofReal_mul,Complex.sub_re,
    Complex.sub_im] using And.intro b d

theorem Additions.change (g : Additions G r B C R w) (m : Small r V) :
    |B*((G V).diff-(G 1).diff)| ≤ 2*(C*energy V + count M*(w R*r^2)) := by
  have a := abs_le.mp (parts g.signed m).1
  have b := abs_le.mp (parts g.empty m).1
  have d := abs_le.mp (parts g.paired m).1
  unfold Triple.diff
  exact abs_le.mpr ⟨by linarith only [a,b,d],by linarith only [a,b,d]⟩

theorem Additions.flat (g : Additions G r B C R w) (m : Small r V)
    (e : energy V = 0) (d : count M*(w R*r^2) ≤ A) (p : 0 < B) :
    |(G V).a.im-(G 1).a.im| ≤ A/B := by
  have u := (parts g.signed m).2
  rw [abs_mul,abs_of_pos p,e,mul_zero,zero_add,mul_comm] at u
  exact (le_div_iff₀ p).mpr (u.trans d)

end
end YMCS.Torus.Vacuum.Forest
