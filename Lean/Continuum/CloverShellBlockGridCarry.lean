import CloverShellBlockGridIntegrate
/-! Transport the two positive companions on precisely the same acceptance events as the signed mark. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}

def Channel.carry (T : Field N → ℝ) (keep : Bool) :
    {M : Shape} → Channel N M → Field M → ℝ
  | _, .stay => T
  | _, @Channel.step _ l M s before c _ =>
    (if keep then c else Cut.whole l M).applyK s (Channel.carry T keep before)

def Fits (A : Channel N M) (W : Laws N) (J : Laws M) (b : Bool) :=
  Channel.pass W.a b A = J.a ∧ Channel.carry W.e b A = J.e ∧ Channel.carry W.p b A = J.p

lemma fits_run (r : Run W I J) :
    ∃ A : Channel N M, Fits A W I false ∧ Fits A W J true := by
  induction r with
  | start => exact ⟨.stay,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
  | @step l M s X Y _ c hs ih =>
    obtain ⟨A,⟨x,y,z⟩,u,v,w⟩ := ih
    refine ⟨.step A c hs,?_,?_⟩
    · simp only [Fits,Channel.pass,Channel.carry,Bool.false_eq_true,↓reduceIte,Laws.out,x,y,z,
        and_self]
    simp only [Fits,Channel.pass,Channel.carry,↓reduceIte,Laws.out,u,v,w,and_self]

lemma Channel.evolve (A : Channel N M) (W : Laws N) :
    ∃ X Y : Laws M, Run W X Y ∧ Fits A W X false ∧ Fits A W Y true := by
  induction A with
  | stay => exact ⟨_,_,.start,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩⟩
  | @step l M s before c hs ih =>
    obtain ⟨X,Y,r,⟨x,y,z⟩,u,v,w⟩ := ih
    exact ⟨_,_,.step r c hs,
      ⟨congrArg ((Cut.whole l M).applyK s) x,congrArg ((Cut.whole l M).applyK s) y,
        congrArg ((Cut.whole l M).applyK s) z⟩,
      ⟨congrArg (c.applyK s) u,congrArg (c.applyK s) v,congrArg (c.applyK s) w⟩⟩
end MarkFlow

end YMCS.Marked.Shell
end
