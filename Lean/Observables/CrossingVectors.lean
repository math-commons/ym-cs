import SlabRankSpace
import HorizonProject

/-!
# A finite Hilbert realization of reflected words in a continuum cube
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Crossing
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open scoped MatrixOrder

lemma vectors (M : Matrix ι ι ℂ) (g : M.PosSemidef) :
    ∃ v : ι → EuclideanSpace ℂ ι, ∀ i j, ⟪v i,v j⟫_ℂ = M i j := by
  let A := CFC.sqrt M
  have a : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have s : A.conjTranspose * A = M := by
    rw [a.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self M g.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => A j i),fun i j => ?_⟩
  have e := congrArg (fun B : Matrix ι ι ℂ => B i j) s
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply] at e
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply]
  simpa only [mul_comm] using e

theorem realize {D : ι → ι → ℂ} (g : formPositive D) :
    ∃ v : ι → EuclideanSpace ℂ ι, ∀ i j, ⟪v j,v i⟫_ℂ = D i j := by
  let M := Matrix.of (fun i j => D j i)
  have h : M.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j
      exact (adjoint_entry g i j).symm
    intro x
    rw [dotProduct]
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,M,Matrix.of_apply,Finset.mul_sum]
    rw [sum_comm]
    refine (g x).trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    rw [Complex.star_def]
    ring
  obtain ⟨v,e⟩ := vectors M h
  exact ⟨v,fun i j => e j i⟩

def entry (l : ℕ) (H : ℝ) (x y : StateWord) : ℂ :=
  sign y.data * physical l (pair x.data y.data) (sides H)

theorem entries (l : ℕ) (q : 0 < H) {W : ι → StateWord} (p : ∀ i, Fits (W i).data H) :
    ∃ v : ι → EuclideanSpace ℂ ι, ∀ i j, ⟪v j,v i⟫_ℂ = entry l H (W i) (W j) :=
  realize (variable_form l (by positivity : 0 < 2*H)
    (fun i => (W i).count) (fun i => (W i).data) p)

lemma self_real (x : E) : (⟪x,x⟫_ℂ).re = ‖x‖^2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((↑‖x‖:ℂ)^2).re = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]

#print axioms vectors
#print axioms realize
#print axioms entries
#print axioms self_real

end YMCS.Marked.InfiniteBox.Crossing
