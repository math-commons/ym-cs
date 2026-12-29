import MarkedGram

/-!
# Multiple empty lengths in the signed theory
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {ι : Type} [Fintype ι]

lemma charge_mass (v : 0 ≤ β) (l a b r s : ℕ) :
    Tendsto (fun j => total (rect a b r s) β j l) atTop (𝓝 (mass β l a b r s : ℂ)) := by
  unfold mass
  rw [← (strict_trace _ v _).1]
  exact charge_limit v _ _

theorem signed_exterior (v : 0 ≤ β) (l a b r : ℕ) (s : ι → ℕ)
    (f : Port a b r → ℂ) (c : Continuous f) (x : ι → ℂ) :
    ‖∑ i, x i * rawEntry (LengthChange.count a b r (s i)) β l f‖^2 ≤
    (LengthChange.rawNorm (LengthChange.count a b r r) β l f).re *
      (∑ i, ∑ k, conj (x i)*x k * (mass β l a b (s i) (s k) : ℂ)).re := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have z : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  have o := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (LengthChange.count a b r r)) v l c.measurable z)
  apply le_of_tendsto_of_tendsto
    ((tendsto_finsetSum univ fun i _ =>
      (entry_limit v l (LengthChange.count a b r (s i)) c.measurable z).const_mul (x i)).norm.pow 2)
    (o.mul ((Complex.continuous_re.tendsto _).comp
      (tendsto_finsetSum univ fun i _ => tendsto_finsetSum univ fun k _ =>
        (charge_mass v l a b (s i) (s k)).const_mul (conj (x i)*x k))))
  obtain ⟨B,g,rfl⟩ := separate u c.measurable z
  exact .of_forall fun j => polynomial_exterior v j l a b r s B g x

#print axioms charge_mass
#print axioms signed_exterior

end YMCS.Marked.InfiniteBox.Cylinder
