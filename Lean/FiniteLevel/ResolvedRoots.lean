import ResolvedFace
/-!
# A nonzero polynomial in a diffuse Wilson reading vanishes only on a null set
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}


def value (f : Field N → ℝ) (P : ℂ[X]) (U : Field N) := P.eval ↑(f U)

lemma value_cont (h : Continuous f) (P : ℂ[X]) : Continuous (value f P) := by
  unfold value
  exact P.continuous.comp (Complex.continuous_ofReal.comp h)

lemma exists_ceiling (h : Continuous f) (P : ℂ[X]) :
    ∃ C : ℝ, 0 < C ∧ ∀ U, ‖value f P U‖^2 < C := by
  obtain ⟨U,_,a⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (((value_cont h P).norm.pow 2).continuousOn)
  exact ⟨‖value f P U‖^2+1,by positivity,fun V =>
    lt_of_le_of_lt (a (Set.mem_univ V)) (lt_add_one _)⟩

theorem nonzero (m : Nonatomic f) (p : P ≠ 0) :
    ∀ᵐ U ∂prior N, value f P U ≠ 0 := by
  have h : ∀ᵐ U ∂prior N, ∀ z : ↥P.roots.toFinset, f U ≠ z.val.re := by
    apply ae_all_iff.mpr
    intro z
    rw [ae_iff]
    simp only [not_not]
    exact m _
  filter_upwards [h] with U t
  intro u
  have b : (f U:ℂ) ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots p).mpr u)
  exact t ⟨_,b⟩ (Complex.ofReal_re _).symm

lemma conjugate (f : Field N → ℝ) (P : ℂ[X]) (U : Field N) :
    value f (P.map (starRingEnd ℂ)) U = conj (value f P U) := by
  simpa only [value,Complex.conj_ofReal] using (eval_map_apply (p:=P) (starRingEnd ℂ) (f U:ℂ))

#print axioms value_cont
#print axioms exists_ceiling
#print axioms nonzero
#print axioms conjugate

end YMCS.Resolved
