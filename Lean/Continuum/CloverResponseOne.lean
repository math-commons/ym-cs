import CloverResponseCharge
import CloverResponseNear
/-! Remove the central region in each of the two one-point integrals, keeping the signed corrections separately. -/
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

def price (S : Set (Site N)) (β : ℝ) (k : ℤ) (f : Field N → ℂ) :=
  debit S β k f (fun _ => 1)

theorem single_patch (S : Set (Site N)) (β : ℝ) (k : ℤ) (b : Continuous f) :
    expectation β k f = expectation β k (relax S β f) + price S β k f := by
  have w := swap_cost S β k b (h:=fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one] at w
  exact sub_eq_iff_eq_add'.mp w

lemma price_zero (S : Set (Site N)) (β : ℝ) (f : Field N → ℂ) : price S β 0 f = 0 := by
  simp [price,debit,defect_zero]

def exteriorMean (ρ : ℝ) (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :=
  expectation β k (relax (Region ρ x) β (fun U => Y β U x p))

def shiftCost (ρ : ℝ) (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :=
  price (Region ρ x) β k (fun U => Y β U x p)

theorem mean_split (ρ β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    target β k p x = exteriorMean ρ β k x p + shiftCost ρ β k x p :=
  single_patch _ _ _ (Y_continuous β x p)

def gap (ρ : ℝ) (k : ℤ)
    (G : {N : Shape} → ℝ → ℝ → ℤ → Site N → Label → ℂ) (r : Mesh 1) : ℝ :=
  ((G ρ (beta 1 r.a) k (0 : Site r.sides) (diag 0)).re -
    (G ρ (beta 1 r.a) k (0 : Site (cube r.ref)) (diag 0)).re) / r.a^3

theorem gap_identity (ρ : ℝ) (k : ℤ) (r : Mesh 1) :
    firstReal k r = gap ρ k (@exteriorMean) r + gap ρ k (@shiftCost) r := by
  change ((target (beta 1 r.a) k (diag 0) (0 : Site r.sides)).re -
    (target (beta 1 r.a) k (diag 0) (0 : Site (cube r.ref))).re) / r.a^3 = _
  simp only [mean_split ρ,Complex.add_re,gap]
  ring

end YMCS.Marked.Replicas
end
