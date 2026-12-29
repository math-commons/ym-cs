import MovingPlane

/-!
# Compact sets of unwrapped separated insertions with bounded periods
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

def unwrap (X : Samples m) : Locations m := fun j i => X.2 j i * X.1 i

def sites (o : Observation 1 m) := unwrap (sample o)

def compactData (m n : ℕ) : Set (Samples m) :=
  (Set.Icc (fun _ => 1) (fun _ => (n:ℝ)) ×ˢ
    Set.Icc (fun _ _ => -(1/4)) (fun _ _ => 1/4)) ∩
    {X | ∀ i j, i ≠ j → exp (-(n:ℝ)) ≤ dist (unwrap X i) (unwrap X j)}

lemma unwrap_continuous (m : ℕ) : Continuous (@unwrap m) := by
  unfold unwrap
  fun_prop

lemma compact_data (m n : ℕ) : IsCompact (compactData m n) := by
  refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const (Continuous.dist ?_ ?_)
  · exact (continuous_apply i).comp (unwrap_continuous m)
  exact (continuous_apply j).comp (unwrap_continuous m)

lemma data_separated (m n : ℕ) : compactData m n ⊆ separated m := by
  intro X v
  obtain ⟨⟨⟨p,_⟩,q,u⟩,d⟩ := v
  refine ⟨fun i => one_pos.trans_le (p i),fun i j w => ?_⟩
  by_contra! t
  have e : unwrap X i = unwrap X j := by
    funext k
    obtain ⟨a,h⟩ := t k
    have z : -1 < (a:ℝ) ∧ (a:ℝ) < 1 := by
      have b : -(1/4) ≤ X.2 i k := q i k
      have c : -(1/4) ≤ X.2 j k := q j k
      have e : X.2 i k ≤ 1/4 := u i k
      have f : X.2 j k ≤ 1/4 := u j k
      constructor <;> linarith
    have l : -1 < a ∧ a < 1 := by exact_mod_cast z
    rw [show a=0 by omega,Int.cast_zero] at h
    unfold unwrap
    rw [sub_eq_zero.mp h]
  have z := d i j w
  rw [e,dist_self] at z
  exact (exp_pos _).not_ge z

#print axioms unwrap_continuous
#print axioms compact_data
#print axioms data_separated

end YMCS.Marked.InfiniteBox
