import JetRefineSources
import ParityRelay
/-!
# The exact clover at level one is real before the first integration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

lemma field_real (a β : ℝ) (k : ℤ) (m : ℕ+) (d : ℝ) (p : Label) (x : Site N) (U : Field N) :
    (Bare.field a β k m d p x U).im = 0 := by
  have c : star (center β k m p) = center β k m p :=
    Reversal.target_real β k p (0 : Site (cube m))
  have h : star (Bare.field a β k m d p x U) = Bare.field a β k m d p x U := by
    rw [Bare.field,Q,star_mul,star_div₀,star_sub,Y_real,c,star_pow,star_pow,
      Complex.star_def,Complex.conj_ofReal,Complex.conj_ofReal,mul_comm]
  have y := congrArg Complex.im h
  rw [Complex.star_def,Complex.conj_im] at y
  exact neg_eq_self.mp y

theorem real_start : t.RealStart := by
  intro x j
  rw [Frame.mark,t.start.2]
  exact field_real ..

theorem comparison (hg : 0 < g) (small : L*g/4 ≤ 1) (q : t.Readings) (c : t.Expansions) :
    let z := running (L:=L) (separationIndex v l u) g
    ∑ i, |(q i).total - t.responseAt q c i| ≤ 2*probeCost r*z^3 := by
  dsimp only
  simp_rw [← t.response_eq q c (A.real_start t)]
  exact t.propagated_error q c (A.empty t) (run_small _ hL hg small)

#print axioms real_start
#print axioms comparison
end Aligned
end YMCS.Torus.ParityClover.Grid
end
