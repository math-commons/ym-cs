import WSignedBands
/-! A simultaneous physical pair and a common directed energy interval, for either level orientation. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

open SpectralOrder BandSignal
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {L : ℕ → ℕ → ℕ} {R : Responses}
    {W : ℕ → ℕ → ℝ → ℂ} {p : ℕ} {m : Index} {c γ r w ε : ℝ}

structure MeasuredPair (M : ℕ → Shape) (b : ℕ → ℝ) (j : ℤ) (a : ℕ → ℕ)
    (G D : ℝ → ℝ) (m : Index) (c γ r w ε : ℝ) : Prop where
  limits : PairLimit M b j a G D m
  point : SymmetricWeight G r w ε
  mode : Weight (fun s => D (1/2+s)) r w ε
  early : ∀ t : ℝ, 0 < t → t ≤ c →
    γ ≤ D t - D (1/2) ∧ deriv (fun s => D (1/2+s)) (t-1/2) < -2*γ

theorem measured (A : TorusLimit M b₀ j.natAbs L θ R)
    (v : Records M b₀ j.natAbs (sidesWithPoint L) (weightsWithPoint M) W)
    (f : RefinesSpace M) (c₀ : 0 < c) (c₁ : c < 1/2) (e : 0 < γ)
    (u : DirectedMode R p m c c γ r w ε) :
    MeasuredPair M b₀ j (fun i => L i p) (sharp W p) (fun t => (curve R p m t).re)
      (signed j m) c γ r w ε := by
  have g := sharp_rep A v p
  have d : Weight (transform R p m) r w ε := ⟨u.chosen.law,u.chosen.lower⟩
  refine ⟨?_,inherit_mass A g f m d,d,u.early⟩
  have i : c ∈ Set.Ioo (0:ℝ) 1 := ⟨c₀,by linarith only [c₁]⟩
  have a := e.trans_le (u.early _ c₀ le_rfl).1
  have y := sharp_gain A v i a
  refine ⟨?_,?_,dynamical ((A.tests p).interior g) i y,?_,?_,
    signed_odd _ u.chosen.active.1,c,⟨c₀,c₁⟩,sub_pos.mp a,y⟩
  · filter_upwards [priced_later (A.tests p)] with n x
    exact fun b => live x b
  · intro t d x q
    exact ⟨axis_limit A p g d q,mode_limit A p m d q⟩
  · exact Complex.continuous_re.comp_continuousOn u.chosen.active.2.1
  · exact fun t h => (Complex.nonneg_iff.mp (u.chosen.active.2.2.1 t h)).1

#print axioms measured

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
