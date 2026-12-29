import WindowUnsmooth
/-! Room for both positive-side representatives, including unequal square widths. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}


theorem split_gap {a b d : ℤ}
    (ha : a+2*R+2 ≤ (r:ℤ)+1) (hb : b+2*R+2 ≤ (r:ℤ)+1)
    (gap : 2*R ≤ d) (across : 2*R+4 ≤ 2*(r+1:ℤ)-a-b-d) :
    ∃ x y : ℤ, x+y=d ∧ R ≤ x ∧ R ≤ y ∧ x+a ≤ r-R-1 ∧ y+b ≤ r-R-1 := by
  let x := max R (d-(r-R-1-b))
  refine ⟨x,d-x,?_⟩
  dsimp [x]
  omega

lemma Slab.enlarge {a b c d : ℤ} {F : Field N → ℂ} (s : Slab a b F)
    (v : c ≤ a) (w : b ≤ d) : Slab c d F := by
  intro U V h
  exact s U V (fun i j k => h i (v.trans j) (k.trans w))

lemma Slab.linear {α : Type} [Fintype α] {a b : ℤ} {F : α → Field N → ℂ}
    (s : ∀ i, Slab a b (F i)) (p : α → ℂ) : Slab a b (fun U => ∑ i, p i * F i U) := by
  intro U V h
  exact sum_congr rfl (fun i _ => congrArg (p i * ·) (s i U V h))

#print axioms split_gap
#print axioms Slab.enlarge
#print axioms Slab.linear

end YMCS.Torus.WilsonLoop.Time.Separation

