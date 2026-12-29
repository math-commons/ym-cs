import StripCutWordBandAdvance
/-! The signed regulator readout uses exactly one neighboring free transfer link on each side, at any even delay. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

abbrev Test := ℕ → (ℕ → ℝ) → ℝ

def readout (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r : ℕ) (f : Test) (a j : ℕ) :=
  let s := ticksAt α R 1 (ψ j)
  f s (advanced (Torus.beta g (α (ψ j))) k (U i (φ a) (ψ j))
    (reserve α R (L (φ a)-2*H i-4) (2*r) (ψ j)) s r)

def difference (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r x y : ℕ) (a j : ℕ) :=
  late g k U H ψ φ i (2*r) (x+1) y a j - late g k U H ψ φ i (2*r) x (y+1) a j

lemma Scales.bounds (w : Scales α R g L ψ φ) (k : ℤ) (U : ListWords α R L D)
    (H : ℕ → ℝ) (i r a j : ℕ) :
    let D := difference g k U H ψ φ i r
    let J := fun f => readout g k U H ψ φ i r f a j
    D 1 1 a j ≤ J speed ∧ J speed ≤ D 2 0 a j ∧
    J speed ^ 2 ≤ J energy ∧ J energy ≤ D 2 0 a j - D 1 1 a j ∧
    |J speed| ≤ 1 ∧ J energy ≤ 2 := by
  let m := reserve α R (L (φ a)-2*H i-4) (2*r) (ψ j)
  have z := positive_ticks α R 1 (ψ j)
  obtain ⟨v,h,y,e⟩ := advanced_compare (w.beta j) k (U i (φ a) (ψ j)) m r z
  obtain ⟨u,l,q⟩ := advanced_at (Torus.beta g (α (ψ j))) k (U i (φ a) (ψ j)) m r z
  have x := v.ahead
  have b := v.behind
  have c := v.smooth
  rw [l,q] at x
  rw [u,l] at b
  rw [u,q,l,show ∀ a b c : ℝ, a+b-2*c = a-c-(c-b) by intros; ring] at c
  exact ⟨x,b,y,c,h,e⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
