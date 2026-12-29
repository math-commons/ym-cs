import ForceMatrix
import AxisCoefficient

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

open YMCS.FourierMinimum
variable {τ β : ℝ} {C : Cov M}

theorem all_matrices (ht : 0 < τ) :
    Uniform (fun y : Datum × (Axis × Axis) => fun z => y.1.matrix τ z y.2.1 y.2.2) := by
  choose r b h t w using fun j : Axis × Axis => Datum.matrix_uniform ht.le j.1 j.2
  obtain ⟨a,_,u⟩ := exists_min_image univ r univ_nonempty
  obtain ⟨d,_,v⟩ := exists_max_image univ b univ_nonempty
  refine ⟨r a,b d,h a,t d,?_⟩
  rintro ⟨x,j⟩ z hz
  have e := w j x z (hz.trans (u j (mem_univ _)))
  exact ⟨e.1,e.2.trans (v j (mem_univ _))⟩

def kernel (C : Cov M) (x : Site M) (i j : Axis) :=
  rowCoef x fun q => mat C q i j

theorem kernel_axis (ht : 0 < τ) :
    ∃ s B : ℝ, 0 < s ∧ 0 < B ∧
    ∀ {M : Shape} {β : ℝ} {C : Cov M}, Orbit τ M β C →
    ∀ (x : Site M) (i j k : Axis),
      Real.exp (|((x k).valMinAbs:ℝ)| * s/(2*Real.pi)*Real.log 2) *
      ‖kernel C x i j‖ ≤ 2*B := by
  obtain ⟨r,B,h,e,w⟩ := all_matrices ht
  obtain ⟨b,p,g⟩ := Datum.separated τ ht.le
  refine ⟨min (min r b) 1,B,by positivity,e,?_⟩
  intro N y D o x i j k
  obtain ⟨n,d,a,_,t,f⟩ := o.formula_all
  let X : Mode N → Datum := fun q => ⟨N,q,k,n,d,a,t⟩
  refine axis_coefficient x _ (fun q z => (X q).matrix τ z i j)
    (by positivity) e.le (min_le_right _ _) ?_ ?_
  · exact fun q z l => w (X q,i,j) z (le_min_iff.mp (le_min_iff.mp l).1).1
  intro c z u l q
  exact (X q).matrix_mesh (C := D) (Schur.history (o.history ht)).2.1 f u
    (g (X q) z (le_min_iff.mp (le_min_iff.mp l).1).2) i j
end
end YMCS.Torus.Schur.Window
