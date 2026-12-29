import ElementaryOrder

/-!
# Agreement at the same time order and passage to fixed separated spatial slots
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Elementary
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

variable {p₀ : Label} {u v b₀ d₀ : Period} {i j : Fin m}
variable {V W : Locations m} {z₁ z₂ : ℝ} {t₀ t₁ : ℝ≥0} {k : Axis}
variable {Q : Period → Period → Prop} {i₀ : Fin (n+1)} {P₀ : Plan (n+1)}
variable {V₀ W₀ : Locations (n+1)} {s₀ : ℝ}
variable {U : Locations m} {B : Finset (Fin m)} {t : ℝ}
open Function (update)

theorem align (a : Free l 2) (b : Free l 0) (p : Fin m → Label) (x : Distinct V)
    (y : Follows V W) (h : Aligned B V W) : plane l ⟨p,V⟩ = plane l ⟨p,W⟩ := by
  induction B using Finset.strongInductionOn generalizing V W with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with e|e
    · subst B
      have : V = W := funext fun j => (h j (by simp)).1
      rw [this]
    obtain ⟨i,d,v⟩ := h.earliest x e
    have w : First W i 2 := fun j u => y _ _ (v j u)
    obtain ⟨u,z,t⟩ := outside_pair V W
    exact (sweep a b p x.inj v z).trans ((ih _ (erase_ssubset d) (z.distinct x i)
      (y.update_both z t i) (h.step z i)).trans (sweep a b p (y.distinct x).inj w t).symm)

def row (m : ℕ) : Locations m := fun i k => if k=0 then (i.val:ℝ) else 0

lemma row_inj (m : ℕ) : Function.Injective (row m) := by
  intro i j e
  have h := congrFun e 0
  simp only [row,if_true] at h
  exact Fin.ext (by exact_mod_cast h)

def flatten (V : Locations m) (t : ℝ) : Locations m :=
  fun i k => row m i k + t * V i 2

lemma flatten_limit (V : Locations m) : Tendsto (flatten V) (𝓝[>] 0) (𝓝 (row m)) := by
  have a : Continuous (flatten V) := by unfold flatten;fun_prop
  have u := (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  rwa [show flatten V 0 = row m by funext i k;simp [flatten]] at u

lemma follows_flatten (V : Locations m) (q : 0 < t) : Follows V (flatten V t) := by
  intro i j h
  simp only [flatten,row,show (2:Axis) ≠ 0 by decide,if_false,zero_add]
  exact mul_lt_mul_of_pos_left h q

theorem same_row (s : Scalar l r) (a : Free l 2) (b : Free l 0) (p : Fin m → Label)
    (x : Distinct V) : plane l ⟨p,V⟩ = plane l ⟨p,row m⟩ := by
  have v := (plane_continuous s p (row_inj m)).tendsto.comp (flatten_limit V)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) v
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact align a b p x (follows_flatten V ht) (B:=univ) (fun _ h => (h (mem_univ _)).elim)

#print axioms align
#print axioms row_inj
#print axioms flatten_limit
#print axioms follows_flatten
#print axioms same_row

end YMCS.Marked.InfiniteBox.Elementary
