import PeakBareSum
/-!
# The first-variation hypothesis holds uniformly for the bare Wilson action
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

def trivialPaths (_ : Axis) : List (Tap Axis) := []

lemma trivial_lift (F : Axis → Uniform M) (U : Field M) :
    liftKernel trivialPaths U F = F := by
  funext i
  simp [liftKernel,trivialPaths,correction]

theorem bare_current (M : Shape) : CurrentEstimate trivialPaths (@energy M) 1 5304 := by
  intro r hr sm U hu W T d hd low p e
  have z := Moved.sum_error p hr sm hd low hu.cap e
  simp only [changeError,sum_sub_distrib] at z
  rw [work_eq,fieldResponse,trivial_lift,pairing_sum zero_lt_one,one_pow,one_mul,sum_comm]
  exact sub_le_iff_le_add'.mp z

theorem bare_matched (M : Shape) :
    Matched (M:=M) LinearMap.id trivialPaths 0 :=
  ⟨fun i => by simp [pathMoment,trivialPaths],fun F => (trivial_lift F _).symm⟩

theorem bare_data (M : Shape) :
    CurrentData LinearMap.id trivialPaths (@energy M) 0 1 1 5304 := by
  have sym : SymmetricForm (M:=M) LinearMap.id 1 := fun F D => pairing_comm 1 F D
  have pos : PositiveExact (M:=M) LinearMap.id 1 1 := by
    intro F _
    simp only [LinearMap.id_apply,pair_norm_sq,one_mul,le_refl]
  exact ⟨sym,bare_matched M,pos,bare_current M⟩

#print axioms bare_current
#print axioms bare_matched
#print axioms bare_data

end YMCS.Peak.Lattice
