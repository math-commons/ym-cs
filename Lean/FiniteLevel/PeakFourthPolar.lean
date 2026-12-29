import PeakFourthBill
/-!
# Polarization on a single changed link gives the two endpoint works exactly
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

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
variable {C : Schur.Cov M} {β τ : ℝ}
def linearEnergy (C : Schur.Cov M) (v : Space M) :=
  quadratic (plaquetteMap C) 1 (rawCurl 1 (colors v))

lemma angular_pair (C : Schur.Cov M) (F E : Axis → Uniform M) :
    pairing 1 (actionForce C F) E = form (plaquetteMap C) 1 (rawCurl 1 F) (rawCurl 1 E) := by
  rw [schur_identity,form,parts]
  simp only [pairing,pair,Pi.neg_apply,map_neg,inner_neg_left,sum_neg_distrib]

lemma AtEdge.pair (p : AtEdge U Y₀ W e d) (C : Schur.Cov M) (V : Field M) :
    angularWork C Y₀ W V e =
      form (plaquetteMap C) 1 (angleCurl V) (angleCurl W) -
      form (plaquetteMap C) 1 (angleCurl V) (angleCurl Y₀) := by
  unfold angleCurl
  rw [← angular_pair,← angular_pair,← pairing_sub,paired_links,sum_eq_single e]
  · simp [angularWork,differenceAt,Pi.sub_apply,angleVec_at]
  · intro f _ hf
    simp only [Pi.sub_apply,angleVec_at,Prod.mk.eta,p.same _ hf,sub_self,inner_zero_right]
  simp

theorem AtEdge.polar (p : AtEdge U Y₀ W e d) (C : Schur.Cov M) :
    linearEnergy C (Vacuum.coord W) - linearEnergy C (Vacuum.coord Y₀) =
      (angularWork C Y₀ W W e + angularWork C Y₀ W Y₀ e)/2 := by
  rw [p.pair C W,p.pair C Y₀,plaquette_symm C (angleCurl W) (angleCurl Y₀)]
  unfold angleCurl linearEnergy quadratic
  ring

#print axioms angular_pair
#print axioms AtEdge.polar

end YMCS.Peak.Lattice
