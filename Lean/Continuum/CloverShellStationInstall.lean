import CloverShellStationPlaced
/-! Choosing successively larger output windows leaves every preceding finer integration intact. -/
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
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}

lemma side_before (l : ℕ+) {h : ℕ} (y : Tall h M) (e : δ*F ≤ h) :
    Tall (l.val*h) (Torus.Cells.fine l M) ∧ δ*(l.val*F) ≤ ((l.val*h : ℕ):ℝ) := by
  refine ⟨fun i => Nat.mul_le_mul_left l.val (y i),?_⟩
  rw [Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem Route.install (route : Route p n F W I J A) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (a : PrefixAt plan₀ ε δ n F) {h : ℕ} (j : 0 < h) (y : Tall h M) (e : δ*F ≤ h) :
    ∃ rule C R, Placed plan₀ ε N n M F C R (A.protectedBy rule F) := by
  induction route generalizing h with
  | bare =>
    exact ⟨core,_,_,.start a.1⟩
  | @next i N M F s W I J A past c hs clock _ ih =>
    obtain ⟨o,z⟩ := side_before l y e
    obtain ⟨rule,C,R,r⟩ := ih (prefix_step a) (Nat.mul_pos l.pos j) o z
    obtain ⟨B,E,k⟩ := Torus.Vacuum.Slice.Continuation.Available.advance (plan₀.ready i) ht hl r.ready
    obtain ⟨⟨Y,w⟩,f⟩ := a.2 i (by omega) F le_rfl j y e r.ready k
    have x : F < l.val*F := lt_mul_of_one_lt_left a.1 (by exact_mod_cast (by omega : 1 < l.val))
    refine ⟨rule.swap (f Y w),Schur.step l M τ C,E.output,?_⟩
    rw [Channel.protectedBy,Protection.here,Protection.earlier _ _ x (a.1.trans x)]
    exact .next r k hs clock a.1 w (f Y w)

end MarkFlow

end YMCS.Marked.Shell
end
