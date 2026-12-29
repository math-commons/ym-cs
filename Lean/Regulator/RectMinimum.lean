import RectDescent
import DeckMinimum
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
open YMCS.HighForm

variable (a : Rect M N)
  {β : ℝ} {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {C₀ : Schur.Cov (fine l M)} {C₁ : Schur.Cov (fine l N)}
  (B₀ : Branch l M β τ A₀) (B₁ : Branch l N β τ D₀)


def Rect.restricts (A : Field M → ℝ) (D : Field N → ℝ) :=
  ∀ᶠ U in 𝓝 (1:Field M), D (a.copy U) = a.degree*A U

lemma Rect.charge_copy (g : (a.finer l).restricts A₀ D₀) :
    ∀ᶠ Z in 𝓝 (1:Field (fine l M)), ∀ V,
      Vacuum.charge l N β τ D₀ (a.copy V) ((a.finer l).copy Z) =
      a.degree*Vacuum.charge l M β τ A₀ V Z := by
  filter_upwards [g] with Z h V
  rw [Vacuum.charge,Vacuum.charge,h,a.distance,a.finer_degree]
  ring

def Rect.periodic (A : Field N → ℝ) :=
  ∀ w : Translation a, ∀ᶠ V in 𝓝 (1:Field N), A (w.roll V) = A V

variable {a} (w : Translation a)

def Translation.invariant (A : Field N → ℝ) :=
  ∀ᶠ V in 𝓝 (1:Field N), A (w.roll V) = A V

lemma Translation.charge_turn (g : (w.finer l).invariant D₀) :
    ∀ᶠ Z in 𝓝 (1:Field (fine l N)), ∀ V,
      Vacuum.charge l N β τ D₀ (w.roll V) ((w.finer l).roll Z) =
      Vacuum.charge l N β τ D₀ V Z := by
  filter_upwards [g] with Z h V
  rw [Vacuum.charge,Vacuum.charge,h,w.roll_distance]

theorem Translation.stationary_turn (g : (a.finer l).periodic D₀)
    (s : Solved τ (fine l N) β C₁ D₀) (ht : 0 < τ) :
    ∀ᶠ V in 𝓝 (1:Field N), B₁.center (w.roll V) = (w.finer l).roll (B₁.center V) ∧
      B₁.output (w.roll V) = B₁.output V := by
  have u := center_tends B₁
  have v := u.comp w.roll_limit
  have h := (w.finer l).roll_limit
  have j := w.charge_turn (β := β) (τ := τ) (g _)
  have j' := w.rev.charge_turn (β := β) (τ := τ) (g _)
  filter_upwards [minimum B₁ s ht w.roll_limit (h.comp u),
    minimum B₁ s ht tendsto_id ((w.rev.finer l).roll_limit.comp v),center_tree B₁,
    w.roll_limit.eventually (center_tree B₁),u.eventually j,v.eventually j'] with V y z d e p q
  have k := y (w.roll_tree _ d)
  have l := (z (w.rev.roll_tree _ e)).1
  simp only [Function.comp_apply,id_eq] at k l q
  rw [p] at k
  have q₁ := q (w.roll V)
  rw [w.unroll] at q₁
  rw [q₁] at l
  exact ⟨(k.2 l).symm,le_antisymm k.1 l⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest
