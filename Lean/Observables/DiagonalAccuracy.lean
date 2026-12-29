import DiagonalDomain

/-!
# A single spacing tolerance for every label list up to the current volume index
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}
variable {ι : Type*} {φ : Filter ι} {D₀ : ι → Period} {Y₀ : ι → Locations m}
variable {o : Observation 1 m} {J : ι → ℕ} {O : ι → Observation 1 m}
variable {ε : ℝ} {X₀ : Samples m}

def MarkTolerance (l m n : ℕ) (ε a : ℝ) :=
  ∀ (p : Fin m → Label) (o : Observation 1 m),
    o.grid.a ≤ a → sample o ∈ compactData m n →
    dist (Torus.reading 1 l p o) (physical l ⟨p,sites o⟩ (lengths o.grid)) < ε

lemma physical_sample (l : ℕ) (p : Fin m → Label) (o : Observation 1 m) :
    physical l ⟨p,sites o⟩ (lengths o.grid) =
      Torus.Continuum.correlation one_pos (l:ℤ) one_pos p (sample o) := by
  have u (i) : 0 < lengths o.grid i :=
    mul_pos o.grid.pos (by exact_mod_cast (o.grid.sides i).pos)
  have e : (lengths o.grid,fun j i => sites o j i/lengths o.grid i) = sample o := by
    refine Prod.ext rfl ?_
    funext j i
    exact mul_div_cancel_right₀ _ (u i).ne'
  exact congrArg (Torus.Continuum.correlation one_pos (l:ℤ) one_pos p) e

theorem accuracy (l m n : ℕ) (v : 0 < ε) : ∀ᶠ a in 𝓝[>] 0, MarkTolerance l m n ε a := by
  unfold MarkTolerance
  apply eventually_all.mpr
  intro p
  obtain ⟨δ,d,h⟩ := Torus.Continuum.compact_uniform one_pos (l:ℤ) one_pos p
    (compact_data m n) (data_separated m n) v
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds d)] with a e
  intro o u w
  rw [physical_sample]
  apply h _ w
  rw [fieldNode,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,abs_of_pos o.grid.pos]
  exact max_lt (u.trans_lt e) d

theorem diagonal_tolerance (l n : ℕ) (v : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ exp (-(n:ℝ)) ∧ ∀ m ≤ n, MarkTolerance l m n ε a := by
  have t := (eventually_all_finset (range (n+1))).mpr fun m _ => accuracy l m n v
  obtain ⟨a,h,p,b⟩ := (t.and ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (exp_pos (-(n:ℝ))))))).exists
  exact ⟨a,p,le_of_lt b,fun m q => h m (mem_range.mpr (Nat.lt_succ_of_le q))⟩

#print axioms physical_sample
#print axioms accuracy
#print axioms diagonal_tolerance

end YMCS.Marked.InfiniteBox
