import SlabPadGram

/-!
# The slab estimate for the original signed weight
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

set_option maxHeartbeats 800000 in
lemma polynomial_pad (v : 0 ≤ β) (j l a b : ℕ) (e : t = r+1+s)
    (f : S → Mask (Port a b r)) (z : S → ℂ) :
    (normEntry (count a b t t) β j l (mixture f z ∘ left e)).re ≤
      (normEntry (count a b r r) β j l (mixture f z)).re *
        (total (rect a b s s) β j l).re := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) v j h)
  let g := fun i => concat e (f i) Mask.empty
  erw [← pad_read (N:=D) e f z,
    ← norm_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=v) (h:=h) T g z,
    ← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T f z,
    ← total_eq (N:=rect a b s s) (F:=F) (j:=j) (count a b s s) (p:=v) (h:=h) T]
  have x := gram_pad (testMatrix T f z) (emptyMatrix T s)
  rw [← pad_matrix T e] at x
  exact x

lemma signed_pad (v : 0 ≤ β) (l a b : ℕ) (e : t = r+1+s)
    (f : Port a b r → ℂ) (c : Continuous f) :
    (rawNorm (count a b t t) β l (f ∘ left e)).re ≤
      (rawNorm (count a b r r) β l f).re * mass β l a b s s := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have z : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  have p : Continuous (f ∘ left e) := c.comp (by unfold left; fun_prop)
  have a₀ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b t t)) v l p.measurable (fun x => z (left e x)))
  have a₁ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b r r)) v l c.measurable z)
  have a₂ : Tendsto (fun j => (total (rect a b s s) β j l).re) atTop (𝓝 (mass β l a b s s)) :=
    (Complex.continuous_re.tendsto _).comp (charge_limit v _ _)
  apply le_of_tendsto_of_tendsto a₀ (a₁.mul a₂)
  obtain ⟨g,w,rfl⟩ := separate u c.measurable z
  exact .of_forall fun j => polynomial_pad v j l a b e g w

#print axioms polynomial_pad
#print axioms signed_pad

end YMCS.Marked.Padding
