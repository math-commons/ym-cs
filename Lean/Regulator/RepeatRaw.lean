import RepeatIntegrand
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}

theorem Double.circle (a : Double M N) (h : ∃ v : Space M, ∃ g : Frames M,
    ‖v‖ ≤ ε ∧ U = rotate g (lift v)) : Circle a ε U (a.copy U) := by
  obtain ⟨v,g,w,rfl⟩ := h
  refine ⟨v,g,g ∘ a.project,w,rfl,?_⟩
  funext i
  simp only [Double.copy,rotate,Function.comp_apply,a.step]

theorem Double.entry (a : Double M N) (s : ℝ) (U : Field (fine l M)) (V : Field M)
    (X : Modes l M) (f : Slice.Free l M → ℝ)
    (F : Field (fine l M) → ℝ) (G : Field (fine l N) → ℝ) (p : 0 < c) (q : 0 < C)
    (j : 0 < F (Slice.displace l M U X))
    (w : 0 < G ((a.finer l).copy (Slice.displace l M U X)))
    (g : 0 < localFactors s U V X f)
    (sat : ∃ v : Space (fine l M), ∃ b : Frames (fine l M),
      ‖v‖ ≤ ε ∧ Slice.displace l M U X = rotate b (lift v)) :
    let base := packet s c F U V X f
    let folded := √(packet s C G ((a.finer l).copy U) (a.copy V) (X ∘ a.slot) (f ∘ a.slot))
    0 < base ∧ 0 < folded ∧ ∃ P Q, Circle (a.finer l) ε P Q ∧
      log base - log folded = log (F P) - log (G Q)/2 + (log c - log C/2) := by
  refine ⟨mul_pos (mul_pos p j) g,?_,_,_,(a.finer l).circle sat,a.raw s U V X f F G p q j w g⟩
  rw [packet,a.displace,a.factors]
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos q w) (pow_pos g 2))

end Repeated

end
end YMCS.Torus.Vacuum.Forest
