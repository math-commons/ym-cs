import InfiniteCloverVacuum

/-!
# Detect a nonzero excitation with a single reflected covariance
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

def varianceAt (l : ℕ) (x : StateWord) :=
  (kernel l x x).re - ‖kernel l x empty‖^2

def removeMean (φ : StateWord → E) (x : StateWord) :=
  φ x - ⟪φ empty,φ x⟫_ℂ • φ empty

lemma Theory.centered (t : Theory l A φ) (x : StateWord) :
    ⟪φ empty,removeMean φ x⟫_ℂ = 0 := by
  rw [removeMean,_root_.inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    t.vacuum.1]
  simp

lemma Theory.variance_eq (t : Theory l A φ) (x : StateWord) :
    varianceAt l x = ‖removeMean φ x‖^2 := by
  have h := norm_add_sq (𝕜:=ℂ) (⟪φ empty,φ x⟫_ℂ • φ empty) (removeMean φ x)
  rw [inner_smul_left,t.centered,mul_zero,norm_smul,t.vacuum.1,mul_one,
    show ⟪φ empty,φ x⟫_ℂ • φ empty + removeMean φ x = φ x by
      unfold removeMean;abel] at h
  rw [varianceAt,← t.products.inner,← t.products.inner]
  rw [show (⟪φ x,φ x⟫_ℂ).re = ‖φ x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  simp only [map_zero] at h
  linarith only [h]

theorem signal_variance (s : Scalar l r) (u : Survives l) :
    ∃ x, 0 < varianceAt l x := by
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  obtain ⟨x,h⟩ := u
  refine ⟨x,?_⟩
  rw [t.variance_eq]
  apply sq_pos_of_ne_zero
  intro p
  have e := sub_eq_zero.mp (show ψ x - ⟪ψ empty,ψ x⟫_ℂ • ψ empty = 0 from norm_eq_zero.mp p)
  rw [at_zero B t.products t.shifts,CommonTime.delta,e,map_smul,t.vacuum.2,sub_self,norm_zero] at h
  norm_num at h

theorem variance_signal (s : Scalar l 1) (x : StateWord) (h : 0 < varianceAt l x) :
    Survives l := by
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  rw [t.variance_eq] at h
  refine t.active.mp ⟨removeMean ψ x,?_,fun e => by simp [e] at h⟩
  intro y v
  obtain ⟨c,rfl⟩ := t.unique s y v
  rw [inner_smul_left,t.centered,mul_zero]

theorem variance_iff (s : Scalar l 1) : Survives l ↔ ∃ x, 0 < varianceAt l x :=
  ⟨signal_variance s,fun ⟨x,h⟩ => variance_signal s x h⟩

theorem gram_signal (s : Scalar l r) (q : r^2 < m) (W : Fin m → StateWord)
    (a : ∀ b : Fin m → ℂ, ‖b‖ = 1 → 0 < quad (atShift l W 0) b) :
    Survives l := by
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  obtain ⟨_,_,_,_,f,p,u,v,h⟩ := s
  obtain ⟨b,g,e⟩ := dependent_mod_invariants t f h p v
    ((Nat.pow_le_pow_left u 2).trans_lt q) W
  have y := a b g
  rw [read_quad t,Nat.cast_zero,B.start] at y
  exact t.active.mp ⟨_,e,fun w => by simp [w] at y⟩

#print axioms Theory.centered
#print axioms Theory.variance_eq
#print axioms signal_variance
#print axioms variance_signal
#print axioms variance_iff
#print axioms gram_signal

end YMCS.Marked.InfiniteBox
