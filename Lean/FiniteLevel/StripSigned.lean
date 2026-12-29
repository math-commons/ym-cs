import StripSchwarz
/-!
# Removing the regulator with complex functions on both unequal strips
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {f : Port a b r → ℂ} {g : Port a b s → ℂ}

lemma pos_bound {A : Type} [TopologicalSpace A] [CompactSpace A] {f : A → ℂ}
    (c : Continuous f) : ∃ B, 0 < B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact ⟨max B 1,one_pos.trans_le (le_max_right _ _),fun x =>
    (H x (Set.mem_univ _)).trans (le_max_left _ _)⟩

lemma diagonal (v : 0 ≤ β) (l : ℕ) (c : Continuous f) :
    Tendsto (fun j => (normEntry (count a b r r) β j l f).re) atTop
      (𝓝 (rawNorm (count a b r r) β l f).re) := by
  obtain ⟨_,_,h⟩ := pos_bound c
  exact (Complex.continuous_re.tendsto _).comp
    (gram_limit (cuts (count a b r r)) v l c.measurable h)

theorem raw_bound (v : 0 ≤ β) (l : ℕ) (c : Continuous f) (d : Continuous g) :
    ‖unscaled (count a b r s) β l f g‖^2 ≤
      (rawNorm (count a b r r) β l f).re * (rawNorm (count a b s s) β l g).re := by
  apply le_of_tendsto_of_tendsto (((remove v l (count a b r s) c d).norm).pow 2)
    ((diagonal v l c).mul (diagonal v l d))
  obtain ⟨_,u,x⟩ := pos_bound c
  obtain ⟨_,w,y⟩ := pos_bound d
  obtain ⟨F,z,rfl⟩ := separate u c.measurable x
  obtain ⟨G,t,rfl⟩ := separate w d.measurable y
  exact .of_forall fun j => polynomial v j l a b r s F z G t

def weight (β : ℝ) (l a b r s : ℕ) :=
  LengthChange.mass β l a b r r * LengthChange.mass β l a b s s /
    (LengthChange.mass β l a b r s)^2

lemma mass_pos (v : 0 ≤ β) (l a b r s : ℕ) :
    0 < LengthChange.mass β l a b r s := (strict_trace _ v _).2

lemma weight_pos (v : 0 ≤ β) (l a b r s : ℕ) : 0 < weight β l a b r s :=
  div_pos (mul_pos (mass_pos v ..) (mass_pos v ..)) (pow_pos (mass_pos v ..) _)

def joinMean (e : (N 2).val = r+1+s+1) (β : ℝ) (l : ℕ)
    (f : Interior N r → ℂ) (g : Interior N s → ℂ) :=
  expectation β l (fun U => f (front e U) * conj (g (back e U)))

lemma join_eq (v : 0 ≤ β) (l : ℕ) (f : Port a b r → ℂ) (g : Port a b s → ℂ) :
    joinMean (count a b r s) β l f g =
      unscaled (count a b r s) β l f g / (LengthChange.mass β l a b r s : ℂ) := by
  rw [joinMean,expectation,(strict_trace _ v _).1,unscaled]
  simp only [mul_assoc,LengthChange.mass]

theorem schwarz (v : 0 ≤ β) (l : ℕ) (c : Continuous f) (d : Continuous g) :
    ‖joinMean (count a b r s) β l f g‖^2 ≤
      LengthChange.square (count a b r r) β l f *
      LengthChange.square (count a b s s) β l g * weight β l a b r s := by
  have x := mass_pos v l a b r s
  have y := mass_pos v l a b r r
  have z := mass_pos v l a b s s
  rw [join_eq v,squared v,squared v,weight,norm_div,Complex.norm_real,Real.norm_of_nonneg x.le,
    div_pow,Complex.div_ofReal_re,Complex.div_ofReal_re]
  refine (div_le_div_of_nonneg_right (raw_bound v l c d) (sq_nonneg _)).trans_eq ?_
  field_simp

#print axioms diagonal
#print axioms raw_bound
#print axioms weight_pos
#print axioms join_eq
#print axioms schwarz

end YMCS.Marked.FiniteLevel.Flow.Strips
