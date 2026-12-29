import CloverShellTensor
/-! Exact fixed-domain identity for the actual centered n-mark regulator on every sufficiently fine separated moving grid. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}

def nthLaw (k : ℤ) (o : Observation 1 n) (W : Tiles n) :=
  central o.node (beta 1 o.grid.a) k W / ((o.grid.a:ℂ)^4)^n

lemma nth_cont (k : ℤ) (o : Observation 1 n) : Continuous (nthLaw k o) :=
  (central_cont _ _ _).div_const _

lemma slot_chart {o : Observation 1 n} (h : Fits o.node) (e : Wide o.grid.sides)
    (k : ℤ) (p : Fin n → Label) (i : Fin n) (W : Tiles n) (U : Field o.grid.sides) :
    probes k p o i (paste o.node W U) =
      (4 / (o.grid.a:ℂ)^4) * (feature i (p i) W -
        coordinate (p i) (singleLaw (beta 1 o.grid.a) k (o.node i))) := by
  rw [probes,localQ,chart h,target_tile e,← mul_sub,mul_div_right_comm,scale]

theorem product_formula (k : ℤ) (p : Fin n → Label) (h : X ∈ separated n) :
    ∀ᶠ o in approach fieldNode X, localRead k p o = 4^n * packet p (nthLaw k o) := by
  filter_upwards [tiles_fit h,(grid_tends X).eventually (wide_eventually h.1)] with o y e
  let β := beta 1 o.grid.a
  let G := fun W => ∏ i, (feature i (p i) W -
    coordinate (p i) (singleLaw β k (o.node i)))
  have v (W : Tiles n) (U : Field o.grid.sides) :
      bundle (probes k p o) (paste o.node W U) = (4/(o.grid.a:ℂ)^4)^n * G W := by
    simp only [bundle,slot_chart y e,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    rfl
  have b : Continuous (bundle (probes k p o)) := bundle_cont fun _ => q_cont _ _ _ _ _
  refine (law_read o.node β k b v).trans ?_
  have t : packet p (nthLaw k o) = packet p (central o.node β k) / ((o.grid.a:ℂ)^4)^n := by
    simp only [packet,nthLaw,div_mul_eq_mul_div,integral_div,β]
  rw [t,central_pair,← integral_div,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun W => ?_)
  simp only [G,div_pow]
  ring

end YMCS.Marked.Shell
end
