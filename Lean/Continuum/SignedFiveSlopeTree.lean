import SignedFiveAnchorCriterion
/-! Evaluate the response by a polynomial of raw signed moments. No derivatives of the selection are needed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

def siteDrive (J : (Field N → ℂ) → ℂ) (y : Site N) (F : Field N → ℂ) :=
  J F * J (siteEnergy y) - J (fun U => siteEnergy y U * F U)

def rawTree (J : (Field N → ℂ) → ℂ) (x : Fin n → Site N) (p : Fin n → Label) :
    List (Fin n) → (Field N → ℂ) → ℂ
  | [], F => J F
  | i::l, F => rawTree J x p l (fun U => baseY (x i) (p i) U * F U) -
      J (baseY (x i) (p i)) * rawTree J x p l F

def slopeTree (J : (Field N → ℂ) → ℂ) (x : Fin n → Site N) (p : Fin n → Label) (y : Site N) :
    List (Fin n) → (Field N → ℂ) → ℂ
  | [], F => siteDrive J y F
  | i::l, F => slopeTree J x p y l (fun U => baseY (x i) (p i) U * F U) -
      (siteDrive J y (baseY (x i) (p i)) * rawTree J x p l F +
        J (baseY (x i) (p i)) * slopeTree J x p y l F)

def sumSlope (J : (Field N → ℂ) → ℂ) (x : Fin n → Site N) (p : Fin n → Label)
    (l : List (Fin n)) (F : Field N → ℂ) := 6 * ∑ y, slopeTree J x p y l F

lemma sum_step (J : (Field N → ℂ) → ℂ) (i : Fin n) :
    sumSlope J x p (i::l) F =
    sumSlope J x p l (fun U => baseY (x i) (p i) U * F U) -
      (6*(∑ y, siteDrive J y (baseY (x i) (p i))) * rawTree J x p l F +
        J (baseY (x i) (p i)) * sumSlope J x p l F) := by
  simp only [sumSlope,slopeTree,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum]
  ring

lemma tree_value (a : l.Nodup) (h₀ : Continuous F) (k : ℤ) (b : ℝ) :
    rawTree (Torus.expectation b k) x p l F = polyWord k x p l.toFinset F b := by
  induction l generalizing F with
  | nil => simp only [rawTree,List.toFinset_nil,polyWord,prod_empty,mul_one]
  | cons i l ih =>
    obtain ⟨e,v₁⟩ := List.nodup_cons.mp a
    rw [rawTree,List.toFinset_cons,peel_mean i (by simpa using e) h₀,
      ih (F:=fun U => baseY (x i) (p i) U * F U) v₁ ((base_cont _ _).mul h₀),ih v₁ h₀]
    rfl

end YMCS.Marked.Shell.LocalPhase
end
