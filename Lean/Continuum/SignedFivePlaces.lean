import SignedFiveSchedule
/-! Distinct transverse-time addresses are preserved when a prefix is removed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

structure Placed (q : Mesh 1) (S : Finset ι) (x : ι → Index) : Prop where
  inj : Set.InjOn x ↑S
  fits : ∀ i ∈ S, ∀ d : Axis, d ≠ 2 → x i d < (q.sides d).val

lemma Placed.less (g : Placed q S x) (a : A ⊆ S) : Placed q A x :=
  ⟨g.inj.mono (show (A:Set ι) ⊆ ↑S from a),fun i v => g.fits i (a v)⟩

lemma Placed.after (g : Placed q S x) (b : ℕ) :
    Placed q (late S (instant x) b) (rewind x b) := by
  constructor
  · intro i a j z y
    obtain ⟨v,p⟩ := mem_filter.mp a
    obtain ⟨h,t⟩ := mem_filter.mp z
    apply g.inj v h
    funext d
    have l := congrFun y d
    simp only [rewind] at l
    split at l
    next e =>
      subst d
      unfold instant at *
      omega
    exact l
  intro i a d e
  simp only [rewind,if_neg e]
  exact g.fits _ (mem_filter.mp a).1 _ e

lemma fits_line (p : 0 < w) (a : ∀ i ∈ S, instant x i+w ≤ b)
    (h : ∀ i ∈ S, block (w-1) 2 (u i)) : block (b-1) 2 (line S x u) := by
  intro U V e
  refine prod_congr rfl fun i z => ?_
  have v := a i z
  unfold instant at v
  exact carry_block (a:=x i) (s:=b-1) (h i z) (by omega) U V e

end YMCS.Marked.Shell.LocalPhase
end
