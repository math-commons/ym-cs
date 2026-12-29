import CloverShellFailRateSmall
/-! Both comparisons on one pair of actual signed histories, after absorbing the explicit front cost into any prescribed tolerance. -/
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

theorem TestedAt.both {o : Mesh 1} {δ : ℝ} (a : TestedAt p m₀ ρ j n o)
    (h : 2 ≤ l.val) (e : 0 < ε) (u : 0 < δ) :
    ∃ d : ℕ, ∀ b m : ℕ, d ≤ b → b ≤ m → ∀ q s, Refines l b o q → Refines l m o s →
      ∃ (J I : Laws o.sides) (A₁ : Channel q.sides o.sides) (A₂ : Channel s.sides o.sides),
        Chosen p m₀ ρ b m (beta 1 o.a) q s A₁ A₂ J I ε ∧
        |firstReal k s - firstReal k q| ≤ δ + diagonalResidual p j q s A₁ A₂ J I ε ∧
        ∀ (P : Fin n → Label) (x : Fin n → Site q.sides) (y : Fin n → Site s.sides)
          (t v : Fin n → Axis → ℤ),
        ‖localRead k P ⟨s,y,v⟩ - localRead k P ⟨q,x,t⟩‖ ≤ δ +
          productResidual p j q s A₁ A₂ J I ε P x y t := by
  obtain ⟨d,g⟩ := a.1 ε e
  obtain ⟨d₁,x⟩ := small_front h j o 18 u
  obtain ⟨d₂,y⟩ := small_front h j o (17^n+1) u
  refine ⟨max d (max d₁ d₂),fun b m z w q s i t => ?_⟩
  obtain ⟨J,I,A₁,A₂,c⟩ := g b m (by omega) (by omega) q s i t
  obtain ⟨r,l⟩ := a.2 b m w q s i t
  exact ⟨J,I,A₁,A₂,c,(r c e.le).trans (add_le_add (x b m (by omega) w q s i t) le_rfl),
    fun P X Y T V => (l c e.le P X Y T V).trans
      (add_le_add (y b m (by omega) w q s i t) le_rfl)⟩

end MarkFlow

end YMCS.Marked.Shell
end
