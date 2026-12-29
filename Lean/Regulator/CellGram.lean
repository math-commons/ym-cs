import CellPolynomial
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

/-- Finite continuous expansion at an open bond, with the target
as the first argument. -/
def Expansion (K : X → X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (φ : I → X → ℂ),
    (∀ i, Continuous (φ i)) ∧ ∀ x y, K x y = ∑ i, conj (φ i x) * φ i y

namespace Expansion

lemma add (h : Expansion K) (g : Expansion L) :
    Expansion (fun x y => K x y + L x y) := by
  obtain ⟨I,i,φ,p,e⟩ := h
  obtain ⟨J,j,ψ,q,d⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim φ ψ,?_,?_⟩
  · rintro (i | j)
    · exact p i
    · exact q j
  · intro x y
    dsimp only
    rw [e,d,Fintype.sum_sum_type]
    rfl

lemma mul (h : Expansion K) (g : Expansion L) :
    Expansion (fun x y => K x y * L x y) := by
  obtain ⟨I,i,φ,p,e⟩ := h
  obtain ⟨J,j,ψ,q,d⟩ := g
  refine ⟨I × J,inferInstance,fun i x => φ i.1 x * ψ i.2 x,
    fun i => (p _).mul (q _),?_⟩
  intro x y
  dsimp only
  rw [e,d,Fintype.sum_prod_type,sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [map_mul]
  ring

lemma const {a : ℝ} (h : 0 ≤ a) : Expansion (fun _ _ : X => (a : ℂ)) := by
  refine ⟨Unit,inferInstance,fun _ _ => (Real.sqrt a : ℂ),fun _ => continuous_const,?_⟩
  intro x y
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt h]

lemma one : Expansion (fun _ _ : X => (1 : ℂ)) := by
  simpa using (const (X := X) zero_le_one)

lemma pow (h : Expansion K) (n : ℕ) : Expansion (fun x y => (K x y)^n) := by
  induction n with
  | zero => simpa using (one (X := X))
  | succ n ih => simp_rw [pow_succ]; exact ih.mul h

lemma prod {ι : Type} (s : Finset ι) {f : ι → X → X → ℂ} (h : ∀ i, Expansion (f i)) :
    Expansion (fun x y => ∏ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (X := X))
  | @insert a s ha ih => simp_rw [prod_insert ha]; exact (h a).mul ih

lemma pull (h : Expansion K) {f : Y → X} (c : Continuous f) :
    Expansion (fun x y => K (f x) (f y)) := by
  obtain ⟨I,i,φ,p,e⟩ := h
  exact ⟨I,i,fun i => φ i ∘ f,fun i => (p i).comp c,fun _ _ => e _ _⟩

lemma conjugate (h : Expansion K) : Expansion (fun x y => conj (K x y)) := by
  obtain ⟨I,i,φ,p,e⟩ := h
  refine ⟨I,i,fun i x => conj (φ i x),fun i => (p i).star,?_⟩
  intro x y
  dsimp only
  rw [e]
  simp only [map_sum,map_mul]

end Expansion

end
end YMCS.Torus
