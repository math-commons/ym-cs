import LoopTimeDates
/-!
# Closing vanishing gaps from the last insertion to the first
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

open History

variable [f.NeBot] (a : G.HasLimit f l S) (c : NoJump S)

include a c

lemma synchronize (L : Script I) (p : G.Fits f L) (q : ∀ᶠ j in f, InOrder L j)
    (r : ∀ᶠ j in f, Ahead L j) :
    ∃ (X : Film I) (x : History), x.word = target L ∧ G.Aligned f X x ∧
      G.Matches f l (perform L) X := by
  generalize b₀ : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases L with _|⟨⟨d,i⟩,L⟩
    · exact ⟨_,_,rfl,a.grows.aligned_nil,Matches.refl _ _ _ _⟩
    obtain ⟨Y,y,e,h,k⟩ := ih (rebase d L).length (by rw [rebase_length,← b₀]; simp) (rebase d L)
      (Fits.rebase p) (q.mono fun _ t => InOrder.rebase t)
      (q.mono fun _ t => InOrder.ahead t) rfl
    have u : ∀ᶠ j in f, 0 ≤ d.2 j := r.mono fun _ m => m _ List.mem_cons_self
    have b := Fits.head p
    have w : 0 ≤ d.1 :=
      ge_of_tendsto b ((a.grows.pos.and u).mono fun _ z =>
        mul_nonneg z.1.le (by exact_mod_cast z.2))
    let Z := fun j => put i (Y j)
    let x := History.mark i y
    have H : G.Aligned f Z x := Aligned.insert h i
    have K : G.Matches f l (perform ((d,i)::L)) (fun j => move (d.2 j) (Z j)) := by
      rw [show perform ((d,i)::L) = fun j => move (d.2 j) (put i (perform (rebase d L) j)) from
        funext (perform_cons d i L)]
      exact Matches.shift (Matches.insert k a.grows i) b u
    have E : target ((d,i)::L) = move d.1 x.word := by
      rw [target_cons,← e]
      rfl
    rcases w.eq_or_lt with m|m
    · rw [← m,move_zero] at E
      rw [← m] at b
      exact ⟨Z,x,E.symm,H,Matches.trans K (Aligned.heal H a (c x) b u)⟩
    let s : ℝ≥0 := ⟨d.1,w⟩
    exact ⟨_,later s x,E.symm,Aligned.shift H (show 0 < s from m) b,K⟩

theorem ordered_limit (L : Script I) (p : G.Fits f L) (q : ∀ᶠ j in f, InOrder L j) :
    Tendsto (fun j => moment (G.beta j) l (G.loops j) (perform L j)) f (𝓝 (S (target L))) := by
  rcases L with _|⟨⟨d,i⟩,L⟩
  · exact a.all []
  obtain ⟨X,x,e,h,k⟩ := synchronize a c (rebase d L)
    (Fits.rebase p) (q.mono fun _ m => InOrder.rebase m) (q.mono fun _ m => InOrder.ahead m)
  have u := Matches.moment (Matches.insert k a.grows i)
  have v := Aligned.limit (Aligned.insert h i) a
  simp only [History.mark,e] at v
  rw [target_cons,a.stationary]
  have t := u.add v
  simp only [zero_add,sub_add_cancel] at t
  exact t.congr fun j => by
    simp only [perform_cons,moment_move]

end Grid

#print axioms Grid.synchronize
#print axioms Grid.ordered_limit

end YMCS.Torus.WilsonLoop.Time
