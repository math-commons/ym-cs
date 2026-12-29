import ShellNormal
/-!
# Convergence of the actual signed integral for arbitrary Schwartz tests to a Gaussian integral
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
open ProbabilityTheory Bell

def variableAt (k : ℤ) (β : ℝ) (U : Torus.Field N) :=
  shifted (unitStep N k β) (energySum k N β) U

lemma unmarked (N : Shape) (k : ℤ) (β t : ℝ) :
    char β k (Seam.witness ([] : List (Layer N 2))) (variableAt k β) t =
      tr N k β (unitStep N k β) (freq t) := by
  simp [char,expectation,Seam.witness,tr,generating,MarkedIntegral.response,
    atom,variableAt,shifted,oscillate]

theorem convergence (u : Standard lmt W k b) (q : Family lmt W b L) (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun j => expectation (N:=W j) (b j) k (fun U => ψ (variableAt k (b j) U)))
      lmt (𝓝 (∫ x, ψ x ∂gaussianReal 0 1)) := by
  refine Metric.tendsto_nhds.mpr fun δ e => ?_
  obtain ⟨n,a⟩ := width ψ e
  have v : 0 < 1/((n:ℝ)+1) := by positivity
  filter_upwards [q.parity,u.normal q n v] with j d y
  let X := variableAt (N:=W j) k (b j)
  let Y := Seam.witness ([] : List (Layer (W j) 2))
  have z : ∀ t, ‖char (b j) k Y X t‖ ≤ 1 := wave d (b j) k [] _ _
  have w : ∀ t, ‖freq t‖ ≤ n → ‖char (b j) k Y X t - gaussian 1 (freq t)‖ < 1/((n:ℝ)+1) := by
    intro t ht
    rw [show X = variableAt k (b j) from rfl,show Y = Seam.witness [] from rfl,unmarked]
    exact y _ ht
  have h : Continuous X := shifted_cont _ _ _
  have l := estimate (g:=fun t => gaussian 1 (freq t)) ψ (char_integrable (b j) k Y h ψ)
    (reference_integrable ψ) z reference_bound w
  rw [normal_integral,← smear _ _ _ h] at l
  rw [dist_eq_norm]
  simpa only [Y,Seam.witness,ContinuousMap.coe_mk,Layer.nil,one_mul] using l.trans_lt a

#print axioms unmarked
#print axioms convergence
end EnergyShell
end Physical
end YMCS.Marked.FiniteLevel.Flow
