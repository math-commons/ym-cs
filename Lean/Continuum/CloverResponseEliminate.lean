import CloverResponseOne
import CloverResponseInterior
/-! Eliminate even the original one-point constants from the pure exterior products. -/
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

lemma relax_center (S : Set (Site N)) (β : ℝ) (b : Continuous f) (c d : ℂ) (U : Field N) :
    relax S β (fun V => (f V-c)/d) U = (relax S β f U-c)/d := by
  have y : Continuous (refresh S U) :=
    (refresh_cont S).comp (continuous_const.prodMk continuous_id)
  have w : Continuous (fun V => density β 0 (refresh S U V)) :=
    (density_continuous _ _).comp y
  have t : Continuous (fun V => density β 0 (refresh S U V) * f (refresh S U V)) :=
    w.mul (b.comp y)
  have u : Continuous (fun V => density β 0 (refresh S U V) * c) :=
    w.mul continuous_const
  unfold relax
  conv_lhs =>
    lhs
    unfold patch
    simp only [← mul_div_assoc,mul_sub]
    rw [integral_div,integral_sub (cont_int t) (cont_int u),integral_mul_const]
  rw [div_right_comm,sub_div]
  change (patch S (fun V => density β 0 V*f V) U / patch S (density β 0) U -
    patch S (density β 0) U * c / patch S (density β 0) U) / d = _
  rw [mul_div_cancel_left₀ _ (denominator S β U)]

def observable (ρ a β : ℝ) (k : ℤ) (x : Site N) (p : Label) (U : Field N) :=
  (relax (Region ρ x) β (fun V => Y β V x p) U - exteriorMean ρ β k x p)/(a:ℂ)^3

theorem recenter (ρ a β : ℝ) (k : ℤ) (x : Site N) (p : Label) (U : Field N) :
    relax (Region ρ x) β (localQ a β k p x) U =
      observable ρ a β k x p U - shiftCost ρ β k x p / (a:ℂ)^3 := by
  rw [observable,← sub_div,sub_sub,← mean_split]
  exact relax_center _ _ (Y_continuous _ _ _) _ _ _

def coarse (δ : ℝ) (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  prodMean (beta 1 o.grid.a) k (fun i =>
    observable (3*δ) o.grid.a (beta 1 o.grid.a) k (o.node i) (p i))

theorem pure_coarse (h : X ∈ separated n) (b : 0 < δ) (v : Spacing X δ)
    (p : Fin n → Label) :
    localRead 0 p =ᶠ[approach fieldNode X] coarse δ 0 p := by
  filter_upwards [pure_scoped h b v] with o u
  rw [u p]
  unfold exteriorRead coarse
  apply congrArg (prodMean _ _)
  funext i U
  simp only [rooms,probes,recenter,shiftCost,price_zero,zero_div,sub_zero]

end YMCS.Marked.Replicas
end
