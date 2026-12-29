import LatticePositions

/-!
# Physical limits of fixed cubes with integer marks and all their reflected subsets
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}
variable {L₀ : Period} {ξ : Locations m} {X : ι → Fin m → Axis → ℕ} {B₀ : ι → Mesh 1}
variable {F : Fin n → Vertex × Fin m} {U : Plan m}

def block (G : ι → Mesh 1) (N : ι → ℕ) (b : ∀ i, 2 ≤ N i) (i : ι) :=
  Stress.submesh (G i) (N i) (N i) (N i) (b i) (b i) (b i)

lemma block_limit (b : ∀ i, 2 ≤ N i) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L) :
    Tendsto (block G N b) φ (approach thermalNode (fun _ => L)) := by
  refine tendsto_comap_iff.mpr (v.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
  have e (i) : ((block G N b i).sides j).val = N i := by
    have s := b i
    fin_cases j <;> exact length_val (by omega)
  change Tendsto (fun i => (G i).a * (((block G N b i).sides j).val:ℝ)) φ (𝓝 L)
  simp only [e]
  exact t

lemma fixed_cube (l : ℕ) (h : Inside ⟨p,ξ⟩ (fun _ => L)) (b : ∀ i, 2 ≤ N i)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L) (x : TracksNat G φ X ξ) :
    Tendsto (fun i => valueAt (G i) l ⟨p,X i⟩ (N i) (N i) (N i)) φ
      (𝓝 (physical l ⟨p,ξ⟩ (fun _ => L))) := by
  let F := fun j : Fin m => (base,j)
  have i : Function.Injective F := fun _ _ e => congrArg Prod.snd e
  have q := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos p).2 _
    (stencil_ok h i)).2.comp (aligned_limit h (block_limit b v t) (X:=X) x F)
  exact q.congr fun _ => (base_eq ..).symm

lemma fixed_copy (l : ℕ) (h : Inside ⟨p,ξ⟩ (fun _ => L)) (b : ∀ i, 2 ≤ N i)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L) (x : TracksNat G φ X ξ) (T : Finset Vertex) :
    ∃ z : ℂ, Tendsto (fun i => readAt (G i) l ⟨p,X i⟩ (N i) (N i) (N i) T) φ (𝓝 z) := by
  let E := (Fintype.equivFin (T × Fin m)).symm
  have i : Function.Injective (index E) := fun _ _ e =>
    E.injective (Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (@Prod.snd Vertex (Fin m)) e))
  have u := ((Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos
    (fun j => p (E j).2)).2 _ (stencil_ok h i)).2.comp
    (aligned_limit h (block_limit b v t) (X:=X) x (index E))
  exact ⟨_,u.congr fun w => (enumerate (G w) l p (embed (dim (N w) (N w) (N w))
    ⟨p,X w⟩) E).symm⟩

theorem finite_seed (l : ℕ) (h : Inside ⟨p,ξ⟩ (fun _ => L)) (b : ∀ i, 2 ≤ N i)
    (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L) (x : TracksNat G φ X ξ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ i in φ, Bounded (G i) l ⟨p,X i⟩ (N i) (N i) (N i) All H := by
  choose z q using fixed_copy l h b v t x
  refine ⟨1+∑ T, ‖z T‖,le_add_of_nonneg_right (by positivity),?_⟩
  apply eventually_all.mpr
  intro T
  have a := lt_add_of_pos_of_le zero_lt_one (single_le_sum
    (f:=fun U => ‖z U‖) (fun _ _ => norm_nonneg _) (mem_univ T))
  exact ((q T).norm.eventually (gt_mem_nhds a)).mono fun _ u _ => le_of_lt u

#print axioms block_limit
#print axioms fixed_cube
#print axioms fixed_copy
#print axioms finite_seed

end YMCS.Marked.InfiniteBox.Discrete
