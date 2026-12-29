import CylRankVacuum

/-!
# Variance and independent product tests for a nonzero excitation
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


def varianceAt (l : ℕ) (x : Word S) :=
  (kernel l x x).re - ‖kernel l x (vacuum S)‖^2

def removeMean (φ : Word S → E) (x : Word S) :=
  φ x - ⟪φ (vacuum S),φ x⟫_ℂ • φ (vacuum S)

lemma Theory.centered (t : Theory l F φ) (x : Word S) :
    ⟪φ (vacuum S),removeMean φ x⟫_ℂ = 0 := by
  rw [removeMean,_root_.inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
    t.vacuum_state.1]
  simp

lemma Theory.variance_eq (t : Theory l F φ) (x : Word S) :
    varianceAt l x = ‖removeMean φ x‖^2 := by
  have h := norm_add_sq (𝕜:=ℂ) (⟪φ (vacuum S),φ x⟫_ℂ • φ (vacuum S)) (removeMean φ x)
  rw [inner_smul_left,t.centered,mul_zero,norm_smul,t.vacuum_state.1,mul_one,
    show ⟪φ (vacuum S),φ x⟫_ℂ • φ (vacuum S) + removeMean φ x = φ x by
      unfold removeMean;abel] at h
  rw [varianceAt,← t.products.inner,← t.products.inner]
  rw [show (⟪φ x,φ x⟫_ℂ).re = ‖φ x‖^2 from inner_self_eq_norm_sq (𝕜:=ℂ) _]
  simp only [map_zero] at h
  linarith only [h]

theorem signal_variance (u : Survives S l) :
    ∃ x : Word S, 0 < varianceAt l x := by
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  obtain ⟨x,h⟩ := u
  refine ⟨x,?_⟩
  rw [t.variance_eq]
  apply sq_pos_of_ne_zero
  intro p
  have e := sub_eq_zero.mp (show ψ x - ⟪ψ (vacuum S),ψ x⟫_ℂ • ψ (vacuum S) = 0 from norm_eq_zero.mp p)
  rw [at_zero B t.products t.shifts,CommonTime.delta,e,map_smul,t.vacuum_state.2,sub_self,norm_zero] at h
  norm_num at h

theorem variance_iff (f : Replicas.Profile l F₀)
    (h₀ : HeatList (fun t => Stress.rect F₀ t S.x S.y) W₀) (m : Stress.Edge W₀ 1) :
    Survives S l ↔ ∃ x : Word S, 0 < varianceAt l x := by
  refine ⟨signal_variance,?_⟩
  rintro ⟨x,h⟩
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  rw [t.variance_eq] at h
  refine t.active.mp ⟨removeMean ψ x,?_,fun e => by simp [e] at h⟩
  intro y v
  obtain ⟨c,rfl⟩ := t.unique f h₀ m y v
  rw [inner_smul_left,t.centered,mul_zero]

theorem gram_signal (f : Replicas.Profile l F₀)
    (h₀ : HeatList (fun t => Stress.rect F₀ t S.x S.y) W₀) (e : Stress.Edge W₀ d)
    (q : d^2 < m) (W : Fin m → Word S)
    (a : ∀ b : Fin m → ℂ, ‖b‖ = 1 → 0 < quad (atShift l W 0) b) :
    Survives S l := by
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  obtain ⟨μ,v,g⟩ := Stress.positive_separation h₀
  obtain ⟨C,_,j⟩ := cool S.px S.py h₀ e g
  obtain ⟨b,y,w⟩ := dependent_mod_invariants t f j e.1 v q W
  have z := a b y
  rw [read_quad t,Nat.cast_zero,B.start] at z
  exact t.active.mp ⟨_,w,fun u => by simp [u] at z⟩

#print axioms Theory.centered
#print axioms Theory.variance_eq
#print axioms signal_variance
#print axioms variance_iff
#print axioms gram_signal

end YMCS.Marked.InfiniteBox.Cylinder
