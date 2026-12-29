import CloverShellCompare
/-! Construct two macroscopic comparison grids with a common spacing and the very same nearest reference count. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {δ : ℝ} {i : ℕ}

def blocks (δ : ℝ) (r : Mesh 1) := ⌊δ / r.a⌋₊ + 1

lemma blocks_pos (δ : ℝ) (r : Mesh 1) : 0 < blocks δ r := Nat.succ_pos _

def wideBox (δ : ℝ) (r : Mesh 1) : Mesh 1 :=
  {r with sides := board 1 (blocks δ r)
          counts := fun j => by
            rw [board_dim (blocks_pos δ r)]
            have := blocks_pos δ r
            omega}

def thinBox (δ : ℝ) (r : Mesh 1) : Mesh 1 :=
  {r with sides := slab (blocks δ r)
          counts := fun j => by
            rw [slab_dim (blocks_pos δ r)]
            have := blocks_pos δ r
            split <;> omega}

lemma block_length (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (p : 0 < δ) :
    Tendsto (fun i => (r i).a * (blocks δ (r i):ℝ)) l (𝓝 δ) := by
  have h := a.const_add δ
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro i
    dsimp only
    rw [mul_comm,← div_le_iff₀ (r i).pos,blocks,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  intro i
  dsimp only
  rw [blocks,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_le_add_left (by
    rw [mul_comm,← le_div_iff₀ (r i).pos]
    exact Nat.floor_le (div_nonneg p.le (r i).pos.le)) _

def thinPeriod (δ : ℝ) : Period := fun d => if d = 0 then 2*δ else 4*δ
def widePeriod (δ : ℝ) : Period := fun _ => 4*δ

theorem wide_limit (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (p : 0 < δ) :
    Tendsto (fun i => wideBox δ (r i)) l (approach thermalNode (widePeriod δ)) := by
  refine tendsto_comap_iff.mpr (a.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
  refine ((block_length a p).const_mul 4).congr fun i => ?_
  simp only [lengths,wideBox,board_dim (blocks_pos δ (r i)),Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem thin_limit (a : Tendsto (fun i => (r i).a) l (𝓝 0)) (p : 0 < δ) :
    Tendsto (fun i => thinBox δ (r i)) l (approach thermalNode (thinPeriod δ)) := by
  refine tendsto_comap_iff.mpr (a.prodMk_nhds (tendsto_pi_nhds.mpr fun j => ?_))
  by_cases h : j = 0
  · unfold thinPeriod
    rw [if_pos h]
    refine ((block_length a p).const_mul 2).congr fun i => ?_
    simp only [lengths,thinBox,slab_dim (blocks_pos δ (r i)),if_pos h,Nat.cast_mul,Nat.cast_ofNat]
    ring
  unfold thinPeriod
  rw [if_neg h]
  refine ((block_length a p).const_mul 4).congr fun i => ?_
  simp only [lengths,thinBox,slab_dim (blocks_pos δ (r i)),if_neg h,Nat.cast_mul,Nat.cast_ofNat]
  ring

end YMCS.Marked.Shell
end
