import TightCost

/-!
# The sharp doubling estimate for the original signed expectation
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding.Tight
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

open Quantize (hs hs_sub empty_hermitian empty_twice)

set_option maxHeartbeats 1200000 in
lemma polynomial (v : 0 ≤ β) (j l a b : ℕ) (e : t = r+1+r)
    (f : S → Mask (Port a b r)) (z : S → ℂ) :
    (total (rect a b r r) β j l).re *
      (normEntry (count a b t t) β j l (mixture f z ∘ left e)).re ≤
    cost (total (rect a b r r) β j l).re (total (rect a b t t) β j l).re
      (total (rect a b r t) β j l).re *
        (normEntry (count a b r r) β j l (mixture f z)).re := by
  let D := dim 1 a b
  obtain ⟨J,f₀,d,k₀,F,h,_⟩ := unpaired (filled (Row D)) l
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) v j h)
  let g := fun i => concat e (f i) Mask.empty
  erw [← pad_read (N:=D) e f z,
    ← norm_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=v) (h:=h) T g z,
    ← norm_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T f z,
    ← total_eq (N:=rect a b r r) (F:=F) (j:=j) (count a b r r) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b t t) (F:=F) (j:=j) (count a b t t) (p:=v) (h:=h) T,
    ← total_eq (N:=rect a b r t) (F:=F) (j:=j) (count a b r t) (p:=v) (h:=h) T]
  have x := estimate (testMatrix T f z) _ _ (empty_hermitian T r) (empty_twice T e)
  rw [← pad_matrix T e] at x
  exact x

theorem signed (v : 0 ≤ β) (l a b : ℕ) (e : t = r+1+r)
    (f : Port a b r → ℂ) (c : Continuous f) :
    mass β l a b r r * (rawNorm (count a b t t) β l (f ∘ left e)).re ≤
    cost (mass β l a b r r) (mass β l a b t t) (mass β l a b r t) *
      (rawNorm (count a b r r) β l f).re := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have u : 0 < max B 1 := one_pos.trans_le (le_max_right _ _)
  have z : ∀ x, ‖f x‖ ≤ max B 1 := fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _)
  have p : Continuous (f ∘ left e) := c.comp (by unfold left; fun_prop)
  have a₀ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b t t)) v l p.measurable (fun x => z (left e x)))
  have a₁ := (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b r r)) v l c.measurable z)
  have m (i k) : Tendsto (fun j => (total (rect a b i k) β j l).re) atTop
      (𝓝 (mass β l a b i k)) := (Complex.continuous_re.tendsto _).comp (charge_limit v _ _)
  have w := cost_continuous.continuousAt.tendsto.comp
    ((m r r).prodMk_nhds ((m t t).prodMk_nhds (m r t)))
  apply le_of_tendsto_of_tendsto ((m r r).mul a₀) (w.mul a₁)
  obtain ⟨g,w,rfl⟩ := separate u c.measurable z
  exact .of_forall fun j => polynomial v j l a b e g w

theorem doubled (v : 0 ≤ β) (l a b : ℕ) (e : t = r+1+r)
    (f : Port a b r → ℂ) (c : Continuous f) :
    square (count a b t t) β l (f ∘ left e) ≤
      cost (mass β l a b r r) (mass β l a b t t) (mass β l a b r t) / mass β l a b t t *
        square (count a b r r) β l f := by
  have u := mass_pos v l a b t
  have q := mass_pos v l a b r
  rw [squared v,squared v,Complex.div_ofReal_re,Complex.div_ofReal_re]
  have k := signed v l a b e f c
  field_simp
  linarith

#print axioms polynomial
#print axioms signed
#print axioms doubled

end YMCS.Marked.Padding.Tight
