import CloverShellFailRateRatio
/-! A single pair carries signed insertions, flat scalar comparability and the first failure estimates simultaneously. -/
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

abbrev num (q : Mesh 1) (k : ℤ) := Z q.sides (beta 1 q.a) k

structure Chosen (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (n m : ℕ) (F : ℝ) (q s : Mesh 1)
    (A : Channel q.sides M) (B : Channel s.sides M) (J I : Laws M) (ε : ℝ) : Prop where
  old : Active p A (beta 1 q.a) J
  fresh : Active p B (beta 1 s.a) I
  first : Eligible p m₀ ρ n F q J A
  second : Eligible p m₀ ρ m F s I B
  compare : Relative p J I ε
  left : Proportional p J (num q k) (terminalFactor l ρ F)
  right : Proportional p I (num s k) (terminalFactor l ρ F)
  ratio : ‖I.a 1 / num s k‖ / ‖J.a 1‖ ≤ 8 / ‖num q k‖

lemma choose_pair {A : Channel q.sides M} {B : Channel s.sides M}
    (a : Active p A (beta 1 q.a) J) (b : Active p B (beta 1 s.a) I)
    (u : Eligible p m₀ ρ n F q J A) (v : Eligible p m₀ ρ m F s I B)
    (h : Proportional p J (num q k) (terminalFactor l ρ F))
    (w : Proportional p I (num s k) (terminalFactor l ρ F))
    (r : Relative p J I t) (e : 0 < t) (z : t ≤ ε) (f : t * terminalFactor l ρ F ≤ 1/4) :
    Chosen p m₀ ρ n m F q s A B J I ε :=
  ⟨a,b,u,v,fun U => (r U).trans (mul_le_mul_of_nonneg_right z (norm_nonneg _)),h,w,
    h.ratio w r a.origin b.origin (grid_nz k q) (grid_nz k s) e.le f⟩

end MarkFlow

end YMCS.Marked.Shell
end
