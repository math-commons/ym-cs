import SlabSwapMask

/-!
# A difference of two placements with the signed regulator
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

set_option maxHeartbeats 1000000 in
lemma polynomial_swap (v : 0 ≤ β) (j l a b : ℕ) (e : t = s+1+(r+1+n))
    (f : S → Mask (Port a b r)) (z : S → ℂ) :
    (normEntry (count a b t t) β j l (swapRead e (mixture f z))).re ≤
      4 * ((total (rect a b s s) β j l).re * (total (rect a b n n) β j l).re -
        (total (rect a b s n) β j l).re^2) *
      (normEntry (count a b r r) β j l (mixture f z)).re := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) v j h)
  erw [← swap_read (N:=D) e f z,
    ← norm_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=v) (h:=h) T (swapMask e f) _,
    ← total_eq (N:=rect a b s s) (F:=F) (j:=j) (count a b s s) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b n n) (F:=F) (j:=j) (count a b n n) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b s n) (F:=F) (j:=j) (count a b s n) (p:=v) (h:=h) T,
    ← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T f z]
  have x := swap_gram (emptyMatrix T s) (emptyMatrix T n) (testMatrix T f z)
  rw [← swap_matrix T e] at x
  exact x

theorem signed_swap (v : 0 ≤ β) (l a b : ℕ) (e : t = s+1+(r+1+n))
    (f : Port a b r → ℂ) (c : Continuous f) :
    (rawNorm (count a b t t) β l (swapRead e f)).re ≤
      4 * (mass β l a b s s * mass β l a b n n - mass β l a b s n ^ 2) *
        (rawNorm (count a b r r) β l f).re := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have z : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  have p : Continuous (swapRead (N:=dim 1 a b) e f) := by
    unfold swapRead segment left right
    fun_prop
  have y (x : Port a b t) : ‖swapRead e f x‖ ≤ max B 1 + max B 1 :=
    (norm_sub_le _ _).trans (add_le_add (z _) (z _))
  have a₀ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b t t)) v l p.measurable y)
  have a₁ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b r r)) v l c.measurable z)
  have m (i k) : Tendsto (fun j => (total (rect a b i k) β j l).re) atTop
      (𝓝 (mass β l a b i k)) := (Complex.continuous_re.tendsto _).comp (charge_limit v _ _)
  apply le_of_tendsto_of_tendsto a₀
    (((((m s s).mul (m n n)).sub ((m s n).pow 2)).const_mul 4).mul a₁)
  obtain ⟨B,g,rfl⟩ := separate u c.measurable z
  exact .of_forall fun j => polynomial_swap v j l a b e B g

#print axioms polynomial_swap
#print axioms signed_swap

end YMCS.Marked.Padding
