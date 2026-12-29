import CylRankSignal

/-!
# Clustering at every positive separation bound for a simple top weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}
open CommonTime (excited Active Gap)
variable {F : CommonTime.Flow E}


def ClusterBound (S : Base) (l : ℕ) (μ : ℝ) :=
  ∀ (x y : Word S) (s : ℝ≥0),
    ‖kernel l (advance x s) y - kernel l x (vacuum S) * kernel l (vacuum S) y‖ ≤
      exp (-(s:ℝ)*μ) * √(varianceAt l x) * √(varianceAt l y)

lemma Theory.centered_kernel (t : Theory l F φ) (x y : Word S) (s : ℝ≥0) :
    ⟪removeMean φ y,F.T s (removeMean φ x)⟫_ℂ =
      kernel l (advance x s) y - kernel l x (vacuum S) * kernel l (vacuum S) y := by
  have h : ⟪φ (vacuum S),F.T s (removeMean φ x)⟫_ℂ = 0 := by
    rw [← F.symm,t.vacuum_state.2,t.centered]
  rw [removeMean,_root_.inner_sub_left,inner_smul_left,h,mul_zero,sub_zero,
    removeMean,map_sub,map_smul,t.vacuum_state.2,t.shifts.2,_root_.inner_sub_right,
    inner_smul_right,t.products.inner,t.products.inner,t.products.inner]

lemma Theory.cluster_of_gap (t : Theory l F φ) (g : Gap F μ)
    (u : UniqueVacuum F φ) : ClusterBound S l μ := by
  intro x y s
  have h : excited F (removeMean φ x) := by
    intro w v
    obtain ⟨c,rfl⟩ := u w v
    rw [inner_smul_left,t.centered,mul_zero]
  rw [← t.centered_kernel,t.variance_eq,t.variance_eq,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _),mul_comm _ ‖removeMean φ y‖]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (g _ h s) (norm_nonneg _))

theorem simple_cluster (f : Replicas.Profile l F₀)
    (h₀ : HeatList (fun t => Stress.rect F₀ t S.x S.y) W₀) (e : Stress.Edge W₀ 1)
    (v : 0 < μ) (b : Stress.Beyond W₀ μ) :
    ClusterBound S l μ ∧ (Survives S l ↔ ∃ x : Word S, 0 < varianceAt l x) := by
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  exact ⟨t.cluster_of_gap ((from_spectrum (S:=S) f h₀ v b).2.2 t) (t.unique f h₀ e),
    variance_iff f h₀ e⟩

#print axioms Theory.centered_kernel
#print axioms Theory.cluster_of_gap
#print axioms simple_cluster

end YMCS.Marked.InfiniteBox.Cylinder
