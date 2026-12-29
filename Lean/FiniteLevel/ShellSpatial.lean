import ShellEstimate
/-!
# Uniform spatial decoupling for every Schwartz function of the intensive energy
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace EnergyShell
open scoped FourierTransform SchwartzMap
variable {i : Axis} {a h : ℝ} {ψ : 𝓢(ℝ, ℂ)}
open Strips

theorem decouple (q : Family lmt W b L) (k : ℤ) (m : ℕ) (ψ : 𝓢(ℝ, ℂ)) (e : 0 < δ) :
    ∀ᶠ j in lmt, ∀ A : History (W j), (dates A).card ≤ m →
      ‖expectation (b j) k (fun U => Layer.eval A U * ψ (centeredEnergy k (b j) U)) -
        expectation (b j) k (Layer.eval A) * ψ 0‖ < δ := by
  obtain ⟨n,a⟩ := width ψ e
  have v : 0 < 1/((n:ℝ)+1) := by positivity
  filter_upwards [q.parity,Strips.compact q k m (Nat.cast_nonneg (α:=ℝ) n) v]
    with j d y A h
  let X := centeredEnergy (N:=W j) k (b j)
  let Y := Seam.witness A
  let Q := expectation (b j) k (Layer.eval A)
  have z : ∀ t, ‖char (b j) k Y X t‖ ≤ 1 := wave d (b j) k A _ _
  have u : ∀ t, ‖freq t‖ ≤ n → ‖char (b j) k Y X t - Q‖ < 1/((n:ℝ)+1) := by
    intro t ht
    rw [show X = centeredEnergy k (b j) from rfl,centered]
    exact y ⟨A,h⟩ _ ht
  change ‖expectation (b j) k (fun U => Y U * ψ (X U)) - Q * ψ 0‖ < δ
  rw [smear _ _ _ (center_cont _ _ _),← at_zero]
  exact (estimate (g:=fun _ => Q) ψ (char_integrable (b j) k Y (center_cont _ _ _) ψ)
    ((weight ψ).integrable.const_mul _) z (fun _ => Layer.expectation_bound d (b j) k A) u).trans_lt a

#print axioms decouple
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
