import CloverResponseProjection
import CloverResponseCriterion
/-! Separated two-point bounds in terms of the boundary signal alone, decreasing with the radius. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

def signal (ρ a β : ℝ) (x : Site N) (p : Label) :=
  power β (observable ρ a β 0 x p)

lemma pure_relax (ρ a β : ℝ) (x : Site N) (p : Label) :
    relax (Region ρ x) β (localQ a β 0 p x) = observable ρ a β 0 x p := by
  funext U
  simp only [recenter,shiftCost,price_zero,zero_div,sub_zero]

lemma q_cont (a β : ℝ) (k : ℤ) (x : Site N) (p : Label) : Continuous (localQ a β k p x) :=
  ((Y_continuous _ _ _).sub continuous_const).div_const _

theorem signal_mono (b : ρ ≤ σ) (a β : ℝ) (x : Site N) (p : Label) :
    signal σ a β x p ≤ signal ρ a β x p := by
  rw [signal,signal,← pure_relax,← pure_relax]
  exact monotone (fun _ e => enlarge e b) β (q_cont _ _ _ _ _)

theorem two_bound {X : Samples 2} (h : X ∈ separated 2) (b : 0 < δ)
    (v : Spacing X δ) (p : Fin 2 → Label) :
    ∀ᶠ o : Observation 1 2 in approach fieldNode X,
      let s := signal (3*δ) o.grid.a (beta 1 o.grid.a)
      ‖localRead 0 p o‖^2 ≤ s (o.node 0) (p 0) * s (o.node 1) (p 1) := by
  filter_upwards [pure_coarse h b v p] with o e
  simp only [e,coarse,prodMean,Fin.prod_univ_two,signal,← pure_relax]
  exact schwarz _ (relax_cont _ _ (q_cont _ _ _ _ _)) (relax_cont _ _ (q_cont _ _ _ _ _))

end YMCS.Marked.Replicas
end
