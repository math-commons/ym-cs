import DeckDescent
import AnalyticTower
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

variable (a : Double M N)
  {β : ℝ} {A₀ : Field (fine l M) → ℝ} {D₀ : Field (fine l N) → ℝ}
  {C₀ : Schur.Cov (fine l M)} {C₁ : Schur.Cov (fine l N)}
  (B₀ : Branch l M β τ A₀) (B₁ : Branch l N β τ D₀)


def Double.invariant (A : Field N → ℝ) :=
  ∀ᶠ V in 𝓝 (1:Field N), A (a.roll V) = A V

def Double.restricts (A : Field M → ℝ) (D : Field N → ℝ) :=
  ∀ᶠ U in 𝓝 (1:Field M), D (a.copy U) = 2*A U

lemma Double.charge_turn (g : (a.finer l).invariant D₀) :
    ∀ᶠ Z in 𝓝 (1:Field (fine l N)), ∀ V,
      Vacuum.charge l N β τ D₀ (a.roll V) ((a.finer l).roll Z) =
      Vacuum.charge l N β τ D₀ V Z := by
  filter_upwards [g] with Z h V
  rw [Vacuum.charge,Vacuum.charge,h,a.roll_distance]

lemma Double.charge_copy (g : (a.finer l).restricts A₀ D₀) :
    ∀ᶠ Z in 𝓝 (1:Field (fine l M)), ∀ V,
      Vacuum.charge l N β τ D₀ (a.copy V) ((a.finer l).copy Z) =
      2*Vacuum.charge l M β τ A₀ V Z := by
  filter_upwards [g] with Z h V
  rw [Vacuum.charge,Vacuum.charge,h,a.distance]
  ring

lemma minimum (s : Solved τ (fine l M) β C₀ A₀) (ht : 0 < τ)
    {X : Type} {r : Filter X} {f : X → Field M} {g : X → Field (fine l M)}
    (a : Tendsto f r (𝓝 1)) (b : Tendsto g r (𝓝 1)) :
    ∀ᶠ x in r, OnTree l M (g x) →
      B₀.output (f x) ≤ Vacuum.charge l M β τ A₀ (f x) (g x) ∧
      (Vacuum.charge l M β τ A₀ (f x) (g x) ≤ B₀.output (f x) → g x = B₀.center (f x)) := by
  obtain ⟨o,w,y,_⟩ := Slice.data s
  exact (a.prodMk_nhds b).eventually (strict_pair B₀ w o ht y)

theorem Double.stationary_turn (g : (a.finer l).invariant D₀)
    (s : Solved τ (fine l N) β C₁ D₀) (ht : 0 < τ) :
    ∀ᶠ V in 𝓝 (1:Field N), B₁.center (a.roll V) = (a.finer l).roll (B₁.center V) ∧
      B₁.output (a.roll V) = B₁.output V := by
  have u := center_tends B₁
  have v := u.comp a.roll_limit
  have h := (a.finer l).roll_limit
  have j := a.charge_turn (β := β) (τ := τ) g
  filter_upwards [minimum B₁ s ht a.roll_limit (h.comp u),
    minimum B₁ s ht tendsto_id (h.comp v),center_tree B₁,
    a.roll_limit.eventually (center_tree B₁),u.eventually j,v.eventually j] with V y z d e w q
  have k := y (a.roll_tree _ d)
  have l := (z (a.roll_tree _ e)).1
  simp only [Function.comp_apply,id_eq] at k l q
  rw [w] at k
  have q₁ := q (a.roll V)
  rw [a.turn_twice] at q₁
  rw [q₁] at l
  exact ⟨(k.2 l).symm,le_antisymm k.1 l⟩

end Repeated

end
end YMCS.Torus.Vacuum.Forest
