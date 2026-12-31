import ParitySourceLadder
import JetFirstStep
/-!
# A first step on genuine ladders of every positive depth
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster
variable {r : Rule p} {X : Locations 2} {z R ρ m T γ ξ G C : ℝ}
  {I J : Laws M} {W : Laws N} {j n : ℕ} {s : Sample} {initial : Frame r X z → Prop}

lemma genuine_zero (path : Ladder p γ ξ G C ρ W 0 F Y I J) (gen : SourcePath path) :
    I = Laws.start M F k ∧ J = Laws.start M F k := by
  cases path with
  | bare => exact gen.2

variable (a₀ : Plan r X z R) (hρ : 0 < ρ) (hm : 0 ≤ m)
include hρ hm

set_option maxHeartbeats 1250000 in
theorem opening_at (path : Ladder p γ ξ G C ρ W j F Y I J) (gen : SourcePath path)
    (tall : Forest.Tall a₀.size M) (side : ∀ i, ((M i).val:ℝ) = R*F)
    (floor : r.threshold ≤ F) (seed : Seed r X z ρ j M F s initial)
    (back : AllBack r X z m Y F I) (nonempty : 0 < j) :
    Nonempty (Opening r X z ρ m s initial (F*(l.val:ℝ)^(j-1))) := by
  induction path with
  | bare => omega
  | @step j M β ε Y P I J D E U old he rad sq hs form src ad loss here ih =>
    rw [SourcePath] at gen
    have t : Forest.Tall a₀.size (Cells.fine l M) :=
      fun i => (tall i).trans (Nat.le_mul_of_pos_left _ l.pos)
    have f := side_down side
    obtain ⟨Z,edge⟩ := actual_edge form.2 form.1 src he rad sq
    let w : Layer r X z ρ := ⟨M,β,ε,γ,ξ,Y,P,D,E,U,I,J,N,W,j,G,C,he,sq,hs,form.1,
      src,gen.2,Z,edge,old.here,here,loss,hρ,a₀.hz,floor,a₀.inside M tall,a₀.gap old.here.pos f t⟩
    cases j with
    | zero =>
      obtain ⟨i,q⟩ := genuine_zero old gen.1
      have start := seed.down _ (fun _ => by simp) Y
      rw [pow_zero,mul_one] at start
      obtain ⟨d,e,b,_,a⟩ := start
      rw [← i] at e b
      obtain ⟨y,u,g⟩ := w.tight d
      exact ⟨⟨w,d,y,a,e,q,i,b,by simp [w,Layer.F],u,g,back⟩⟩
    | succ j =>
      have u := ih gen.1 t f (r.previous floor) seed.down (w.backward_all hm back) (by omega)
      simp only [Nat.add_sub_cancel] at u ⊢
      rw [pow_succ',← mul_assoc,div_mul_cancel₀ _ (by positivity)]
      exact u

theorem opening (path : Ladder p γ ξ G C ρ W (n+1) F Y I J) (gen : SourcePath path)
    (tall : Forest.Tall a₀.size M) (side : ∀ i, ((M i).val:ℝ) = R*F)
    (floor : r.threshold ≤ F) (seed : Seed r X z ρ (n+1) M F s initial)
    (mass : 1+exp (massPrice p G C F M) ≤ m) :
    Nonempty (Opening r X z ρ m s initial (F*(l.val:ℝ)^n)) := by
  exact opening_at a₀ hρ hm path gen tall side floor seed
    (fun _ h _ => back_stop h hρ path.here mass) (by omega)

#print axioms opening_at
#print axioms opening
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
