import InfiniteCloverSignal

/-!
# Exponential clustering of arbitrary reflected products in the one-state case
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

def ClusterBound (l : ℕ) (μ : ℝ) :=
  ∀ (x y : StateWord) (s : ℝ≥0),
    ‖kernel l (advance x s) y - kernel l x empty * kernel l empty y‖ ≤
      exp (-(s:ℝ)*μ) * √(varianceAt l x) * √(varianceAt l y)

lemma Theory.centered_kernel (t : Theory l A φ) (x y : StateWord) (s : ℝ≥0) :
    ⟪removeMean φ y,A.T s (removeMean φ x)⟫_ℂ =
      kernel l (advance x s) y - kernel l x empty * kernel l empty y := by
  have h : ⟪φ empty,A.T s (removeMean φ x)⟫_ℂ = 0 := by
    rw [← A.symm,t.vacuum.2,t.centered]
  rw [removeMean,_root_.inner_sub_left,inner_smul_left,h,mul_zero,sub_zero,
    removeMean,map_sub,map_smul,t.vacuum.2,t.shifts.2,_root_.inner_sub_right,
    inner_smul_right,t.products.inner,t.products.inner,t.products.inner]

lemma Theory.cluster_of_gap (t : Theory l A φ) (g : Gap A μ)
    (u : UniqueVacuum A φ) : ClusterBound l μ := by
  intro x y s
  have h : excited A (removeMean φ x) := by
    intro w v
    obtain ⟨c,rfl⟩ := u w v
    rw [inner_smul_left,t.centered,mul_zero]
  rw [← t.centered_kernel,t.variance_eq,t.variance_eq,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_comm _ ‖removeMean φ y‖]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (g _ h s) (norm_nonneg _))

theorem trace_cluster (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z 1 (pref 1) μ) (v : 0 < μ) : ClusterBound l μ := by
  have s : Scalar l 1 := ⟨_,_,_,_,f,one_pos,le_rfl,v,a⟩
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  exact t.cluster_of_gap (t.trace_gap f a one_pos v) (t.unique s)

theorem one_state_cluster (s : Scalar l 1) : ∃ μ, 0 < μ ∧ ClusterBound l μ := by
  obtain ⟨_,_,d,μ,f,p,b,v,a⟩ := s
  obtain rfl : d = 1 := by omega
  exact ⟨μ,v,trace_cluster f a v⟩

theorem two_cubes_cluster {S R : ℝ} (p : 0 < S) (v : 0 < R)
    (q : Five.Exterior.Slab.TwoCubes 1 l S R) :
    Separated l ∧ (∃ μ, 0 < μ ∧ ClusterBound l μ) ∧
      (Survives l ↔ ∃ x, 0 < varianceAt l x) := by
  have s := two_cubes_scalar p v q
  exact ⟨scalar_gap s,one_state_cluster s,variance_iff s⟩

#print axioms Theory.centered_kernel
#print axioms Theory.cluster_of_gap
#print axioms trace_cluster
#print axioms one_state_cluster
#print axioms two_cubes_cluster

end YMCS.Marked.InfiniteBox
