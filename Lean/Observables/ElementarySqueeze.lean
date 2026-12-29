import ElementaryAxes

/-!
# Removing a transverse separation in a two-point function without a collision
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

def squeeze (V : Locations m) (k : Axis) (x t : ℝ) :=
  place V k (fun i => x+t*(V i k-x))

lemma squeeze_limit (V : Locations m) (k : Axis) (x : ℝ) :
    Tendsto (squeeze V k x) (𝓝[>] 0) (𝓝 (place V k (fun _ => x))) := by
  have v : Continuous (squeeze V k x) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases h : j = k
    · simp only [squeeze,place,h,if_true]
      fun_prop
    simp only [squeeze,place,h,if_false]
    exact continuous_const
  have y := (v.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  simpa only [squeeze,place,zero_mul,add_zero] using y

lemma First.squeeze_first (a : First V i k) (x : ℝ) (p : 0 < z₁) :
    First (squeeze V k x z₁) i k := by
  intro j e
  simp only [squeeze,place,if_true]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (a j e) x) p) _

lemma remove_offset (l : ℕ) (p : Fin m → Label) (b : Distinct V) (o : k ≠ 2) (x : ℝ) :
    plane l ⟨p,place V k (fun _ => x)⟩ = plane l ⟨p,place V k (fun _ => 0)⟩ := by
  let Y := place V k (fun _ => x)
  let z : Period := fun j => if j=k then -x else 0
  have a : shift ⟨p,Y⟩ z = ⟨p,place V k (fun _ => 0)⟩ := by
    refine congrArg (Plan.mk p) ?_
    funext i j
    by_cases u : j=k <;> simp [Y,z,place,u]
  rw [← a]
  exact plane_translate (P:=⟨p,Y⟩) l (b.place o _).inj z

lemma squeeze_first (s : Scalar l r) (h : Slide l k (Along k)) (o : k ≠ 2)
    (p : Fin m → Label) (b : Distinct V) (a : First V i k)
    (y : ∀ j, j ≠ i → V j k = z₁) :
    plane l ⟨p,V⟩ = plane l ⟨p,place V k (fun _ => 0)⟩ := by
  rw [← remove_offset l p b o z₁]
  have w := (plane_continuous s p (b.place o (fun _ => z₁)).inj).tendsto.comp (squeeze_limit V k z₁)
  refine tendsto_nhds_unique ?_ w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t v
  have d : Distinct (squeeze V k z₁ t) := b.place o _
  refine h p b.inj d.inj (i:=i) ?_ a (a.squeeze_first _ v) ?_
  · intro j e
    funext u
    by_cases r : u=k <;> simp [squeeze,place,r,y j e]
  intro j e
  exact (if_neg e).symm

#print axioms squeeze_limit
#print axioms First.squeeze_first
#print axioms remove_offset
#print axioms squeeze_first

end YMCS.Marked.InfiniteBox.Elementary
