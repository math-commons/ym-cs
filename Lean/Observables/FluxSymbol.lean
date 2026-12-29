import CellGermLimit

/-!
# Uniform exponential decay of the force multiplier before the curl
-/
set_option autoImplicit false
open Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Descent.Flux
open Torus Torus.Cells Torus.Schur Schur.Window AliasStrip IntervalSymbol Aliases MeshCauchy
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

open YMCS.FourierMinimum
variable {τ β : ℝ} {C : Cov M}

def symbol (C : Cov M) (q : Mode M) (i b : Axis) : ℂ :=
  (FourierMinimum.face (Schur.h C q) (Schur.k q) b i:ℂ) * conj (Schur.k q b)

def part (x : Datum) (τ : ℝ) (z : ℂ) (i b : Axis) :=
  x.metric τ z b i * x.negK z b

theorem piece (ht : 0 ≤ τ) (i b : Axis) :
    Uniform (fun y : Datum => fun z => part y τ z i b) :=
  (Datum.metric_uniform τ ht b i).mul (Datum.neg_uniform b)

theorem on_mesh (x : Datum) {C : Cov x.grid} {a : Mode x.grid} (hc : Positive C)
    (f : x.Realizes τ C) (g : Along a x.dir z) (d : x.den τ z ≠ 0) (i b : Axis) :
    part x τ z i b = symbol C (x.q+a) i b := by
  rw [part,x.neg_mesh g,symbol]
  by_cases p : x.q+a = 0
  · simp [p,zero_k]
  rw [x.metric_mesh τ hc f g p d]

theorem all_parts (ht : 0 < τ) :
    Uniform (fun y : Datum × (Axis × Axis) => fun z => part y.1 τ z y.2.1 y.2.2) := by
  choose r b h t w using fun j : Axis × Axis => piece ht.le j.1 j.2
  obtain ⟨a,_,u⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨d,_,v⟩ := exists_max_image univ b univ_nonempty
  refine ⟨r a,b d,h a,t d,?_⟩
  rintro ⟨x,j⟩ z hz
  have e := w j x z (hz.trans (u j (mem_univ _)))
  exact ⟨e.1,e.2.trans (v j (mem_univ _))⟩

def coefficients (C : Cov M) (x : Site M) (i j : Axis) :=
  rowCoef x fun q => symbol C q i j

theorem coefficients_axis (ht : 0 < τ) :
    ∃ s B : ℝ, 0 < s ∧ 0 < B ∧
    ∀ {M : Shape} {β : ℝ} {C : Cov M}, Orbit τ M β C →
    ∀ (x : Site M) (i j k : Axis),
      Real.exp (|((x k).valMinAbs:ℝ)| * s/(2*Real.pi)*Real.log 2) *
      ‖coefficients C x i j‖ ≤ 2*B := by
  obtain ⟨r,B,h,e,w⟩ := all_parts ht
  obtain ⟨b,p,g⟩ := Datum.separated τ ht.le
  refine ⟨min (min r b) 1,B,by positivity,e,?_⟩
  intro N y D o x i j k
  obtain ⟨n,d,a,_,t,f⟩ := o.formula_all
  let X : Mode N → Datum := fun q => ⟨N,q,k,n,d,a,t⟩
  refine axis_coefficient x _ (fun q z => part (X q) τ z i j)
    (by positivity) e.le (min_le_right _ _) ?_ ?_
  · exact fun q z l => w (X q,i,j) z (le_min_iff.mp (le_min_iff.mp l).1).1
  intro c z u l q
  exact on_mesh (X q) (C := D) (Schur.history (o.history ht)).2.1 f u
    (g (X q) z (le_min_iff.mp (le_min_iff.mp l).1).2) i j

open YMCS.Ward.Path Real
theorem spatial_coefficients (ht : 0 < τ) :
    ∃ γ D : ℝ, 0 < γ ∧ 0 < D ∧
    ∀ {M : Shape} {β : ℝ} {C : Cov M}, Orbit τ M β C →
    ∀ (x y : Site M) (i j : Axis),
      ‖coefficients C (y-x) i j‖ ≤ D * exp (-γ * dist (locate y) (locate x)) := by
  obtain ⟨s,B,h,b,t⟩ := coefficients_axis ht
  have a : 0 < log 2 := log_pos (by norm_num)
  refine ⟨s/(2*π)*log 2/3,2*B,by positivity,by positivity,?_⟩
  intro N y C o u v i j
  obtain ⟨k,g⟩ := max_side u v
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (t o (v-u) i j k)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply exp_le_exp.mpr
  have e := mul_le_mul_of_nonneg_left g (show 0 ≤ s/(2*π)*log 2/3 by positivity)
  exact e.trans_eq (by ring)

#print axioms piece
#print axioms on_mesh
#print axioms all_parts
#print axioms coefficients_axis
#print axioms spatial_coefficients

end YMCS.Descent.Flux
