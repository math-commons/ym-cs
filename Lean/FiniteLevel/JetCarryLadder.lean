import ParitySourceLadder
import JetCarrySeed
/-!
# Propagation by induction over genuine signed ladders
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

variable (a₀ : Plan r X z R) (hρ : 0 < ρ) (hm : 0 ≤ m) (ht : 0 ≤ T)

set_option maxHeartbeats 1400000 in
theorem propagate (path : Ladder p γ ξ G C ρ W j F Y I J) (gen : SourcePath path)
    (tall : Forest.Tall a₀.size M) (side : ∀ i, ((M i).val:ℝ) = R*F)
    (floor : r.threshold ≤ F) (seed : Seed r X z ρ j M F s initial) (back : Back r X z m Y F I) :
    ∃ d : State r X z Y F, Front ρ I d ∧ OddState d ∧
      Nonempty (Route ρ initial (r.controls hρ hm ht) j s (d.sample I) F
        (1+exp (massPrice p G C F M)) d.frame ⟨M,J⟩) := by
  induction path with
  | @bare M β Y I J here =>
    rw [SourcePath] at gen
    have u := seed M (fun _ => by simp) Y
    rw [pow_zero,mul_one] at u
    obtain ⟨d,eq,q,od,origin⟩ := u
    rw [gen.2.1,gen.2.2]
    exact ⟨d,q,od,by rw [eq]; exact ⟨Route.zero origin gen.1⟩⟩
  | @step j M β ε Y P I J D E U old he rad sq hs form src ad loss here ih =>
    rw [SourcePath] at gen
    have t : Forest.Tall a₀.size (Cells.fine l M) :=
      fun i => (tall i).trans (Nat.le_mul_of_pos_left _ l.pos)
    have f := side_down side
    obtain ⟨Z,edge⟩ := actual_edge form.2 form.1 src he rad sq
    let w : Layer r X z ρ := ⟨M,β,ε,γ,ξ,Y,P,D,E,U,I,J,N,W,j,G,C,he,sq,hs,form.1,
      src,gen.2,Z,edge,old.here,here,loss,hρ,a₀.hz,floor,a₀.inside M tall,a₀.gap old.here.pos f t⟩
    obtain ⟨d,v,od,⟨route⟩⟩ := ih gen.1 t f (r.previous floor) seed.down (w.backward hm back)
    obtain ⟨e,u⟩ := w.grow d
    obtain ⟨tick,b,c,y,h,same⟩ := w.tick d e u hm back v od a₀.small hρ ht
    exact ⟨e,w.forward d e u v,w.grow_odd d e u od,route.append
      (rate_down r.block old.here.pos) tick b c y h ⟨w,d,e,u,od⟩ rfl same rfl⟩

theorem history (path : Ladder p γ ξ G C ρ W (n+1) F Y I J) (gen : SourcePath path)
    (tall : Forest.Tall a₀.size M) (side : ∀ i, ((M i).val:ℝ) = R*F)
    (floor : r.threshold ≤ F) (seed : Seed r X z ρ (n+1) M F s initial)
    (stop : F ≤ T) (mass : 1+exp (massPrice p G C F M) ≤ m) :
    ∃ h : Cluster.History k (r.controls hρ hm ht) z s,
      h.n = n ∧ (h.T (Fin.last h.n)).output = F ∧ Nonempty (Linked r X ρ initial h) := by
  obtain ⟨_,_,_,⟨v⟩⟩ := propagate a₀ hρ hm ht path gen tall side floor seed
    (back_stop a₀.hz hρ path.here mass)
  obtain ⟨q,b,_,d⟩ := v.history a₀.hz stop mass
  exact ⟨q,b,d⟩

#print axioms propagate
#print axioms history
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
