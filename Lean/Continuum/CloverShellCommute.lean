import CloverShellAnnuli
/-! If the extra integrated links are separated by a collar, a second conditioning preserves the first exterior measurability. -/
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

lemma project_union (a : Isolated T S) (β : ℝ) (b : Continuous f) :
    Projects (S ∪ T) β f (relax T β (relax S β f)) := by
  refine ⟨b,relax_cont _ _ (relax_cont _ _ b),detached_union
    (relax_away a β (relax_fixed _ _ _)) (relax_fixed _ _ _),?_⟩
  intro d e v
  exact (test_against S β b e (nested Set.subset_union_left v)).trans
    (test_against T β (relax_cont _ _ b) e (nested Set.subset_union_right v))

lemma project_sub (a : Projects S β f h) {p q : Field N → ℂ} (b : Projects S β p q) :
    Projects S β (fun U => f U - p U) (fun U => h U - q U) := by
  refine ⟨a.src.sub b.src,a.dst.sub b.dst,detached_sub a.fixed b.fixed,?_⟩
  intro d c t
  simp only [sub_mul]
  rw [avg_sub (f:=fun U => f U * d U) (h:=fun U => p U * d U) (a.src.mul c) (b.src.mul c),
    avg_sub (f:=fun U => h U * d U) (h:=fun U => q U * d U) (a.dst.mul c) (b.dst.mul c),
    a.test _ c t,b.test _ c t]

theorem same_power (p : 0 ≤ β) (a : Projects S β f h) (b : Projects S β f D) :
    power β h = power β D := by
  have x : pairing β h D = pairing β D D :=
    (a.test _ b.dst.star (conjugate_detached b.fixed)).symm.trans
      (b.test _ b.dst.star (conjugate_detached b.fixed))
  have y : pairing β D h = pairing β h h :=
    (b.test _ a.dst.star (conjugate_detached a.fixed)).symm.trans
      (a.test _ a.dst.star (conjugate_detached a.fixed))
  apply Complex.ofReal_injective
  rw [← pairing_power p,← pairing_power p,← y,← pairing_star β h D,x,pairing_star]

end YMCS.Marked.Shell
end
