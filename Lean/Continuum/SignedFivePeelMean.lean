import SignedFiveCloverJet
/-! Expand one centered factor while leaving the signed measure unchanged. -/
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

def polyWord (k : ℤ) (x : Fin n → Site N) (p : Fin n → Label)
    (S : Finset (Fin n)) (F : Field N → ℂ) (b : ℝ) :=
  Torus.expectation b k (fun U => F U * ∏ i ∈ S,
    (baseY (x i) (p i) U - baseMean b k (x i) (p i)))

lemma peel_mean (i : Fin n) (a : i ∉ S) (u : Continuous F) (k : ℤ) (b : ℝ) :
    polyWord k x p (insert i S) F b =
      polyWord k x p S (fun U => baseY (x i) (p i) U * F U) b -
        baseMean b k (x i) (p i) * polyWord k x p S F b := by
  let M := baseMean b k (x i) (p i)
  let W := fun U => ∏ j ∈ S, (baseY (x j) (p j) U - baseMean b k (x j) (p j))
  have v : Continuous W := continuous_finsetProd _ fun j _ =>
    (Y_continuous _ _ _).sub continuous_const
  have f (U : Field N) : density b k U * (F U * ((baseY (x i) (p i) U - M) * W U)) =
      density b k U * (baseY (x i) (p i) U * F U * W U) -
        M * (density b k U * (F U * W U)) := by ring
  have g (G : Field N → ℂ) (l : Continuous G) :
      Integrable (fun U => density b k U * (G U * W U)) (prior N) :=
    ((density_continuous _ _).mul (l.mul v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [polyWord,Torus.expectation,prod_insert a]
  change (∫ U, density b k U * (F U * ((baseY (x i) (p i) U - M) * W U)) ∂prior N) /
    Z N b k = _
  simp_rw [f]
  rw [integral_sub (g (fun U => baseY (x i) (p i) U * F U) ((Y_continuous 1 (x i) (p i)).mul u)) ((g _ u).const_mul M),
    integral_const_mul,sub_div,mul_div_assoc]

end YMCS.Marked.Shell.LocalPhase
end
