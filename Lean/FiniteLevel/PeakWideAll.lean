import PeakWideStep
/-!
# Pass from a single fresh link to all simultaneous increments by summing at the original field
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

lemma bill_sum (paths : Axis → List (Tap Axis)) (U W : Field M) (a : Agrees T U W) :
    (∑ e ∈ T ×ˢ (univ : Finset Axis), billAt paths U W e) = work paths U W := by
  refine (sum_subset (f:=billAt paths U W) (subset_univ _) ?_).trans ?_
  · rintro ⟨x,i⟩ _ h
    have y : x ∉ T := fun hx => h (mem_product.mpr ⟨hx,mem_univ i⟩)
    simp only [billAt,spin_off (a x y i),inner_zero_right,neg_zero]
  simp only [Fintype.sum_prod_type,work,billAt,sum_neg_distrib]
  rw [sum_comm]

theorem EdgeLaw.simultaneous (a : EdgeLaw paths A₀ r J) :
    CurrentAt paths A₀ r (3*J) := by
  intro U z W T d hd low p e
  have q := a.partial_cost z hd low p (T ×ˢ (univ : Finset Axis))
  have t : onLinks U W (T ×ˢ (univ : Finset Axis)) = W := by
    funext ⟨x,i⟩
    by_cases u : x ∈ T
    · simp [onLinks,u]
    simp [onLinks,u,e x u i]
  rw [t,sum_add_distrib,bill_sum paths _ _ e,sum_const,nsmul_eq_mul,card_product,card_univ,
    show Fintype.card Axis = 3 by decide,Nat.cast_mul,Nat.cast_ofNat] at q
  exact q.trans_eq (by ring)

#print axioms bill_sum
#print axioms EdgeLaw.simultaneous

end YMCS.Peak.Lattice
