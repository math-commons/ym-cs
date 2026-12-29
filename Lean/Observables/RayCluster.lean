import RayLabels
import LatePaths

/-!
# Mixed clovers cluster against every word without a vacuum uniqueness hypothesis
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
variable {p₁ : Label} {X₀ Y₀ τ R₀ : ℝ} {α : ℝ≥0}
variable {b₁ b₂ : Bool} {x₁ x₂ t₂ t₃ t₄ : ℝ}

theorem off_excited (s : Scalar l r) (g : Theory l A φ) (h : Off p₀) (a : 0 < u 2) :
    excited A (φ (point p₀ u a)) := excited_of_ray g (off_tail s h) a

theorem off_mean (s : Scalar l r) (h : Off p₀) (u : Period) : plane l (atom p₀ u) = 0 := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  have e := off_excited s g h (u:=clock 1) one_pos (ψ empty) g.vacuum.2
  rw [g.products.inner,Cylinder.plane_mean] at e
  rw [plane_translate l (fun _ _ _ => Subsingleton.elim _ _) (clock 1-u)]
  have a : shift (atom p₀ u) (clock 1-u) = atom p₀ (clock 1) := by
    refine congrArg (Plan.mk _) (funext fun j => ?_)
    change u+(clock 1-u) = clock 1
    abel
  rw [a]
  exact e

theorem off_signal (s : Scalar l r) (h : Off p₀) (a : 0 < t₂)
    (v : 0 < ray l p₀ t₂) : Survives l := by
  obtain ⟨_,_,B,n,i,c,G,ψ,g⟩ := construct s
  have b : 0 < seat false 0 t₂ 2 := by rwa [seat_time]
  refine g.active.mp ⟨_,off_excited s g h b,fun y => ?_⟩
  rw [ray_eq g p₀ false 0 a] at v
  unfold seated at v
  rw [y,norm_zero] at v
  norm_num at v

theorem off_cluster (s : Scalar l r) (g : Theory l A φ) (q : Gap A μ)
    (h : Off p₀) (a : 0 < u 2) (x : StateWord) (t : ℝ≥0) :
    ‖plane l (pair (advance x t).data (atom p₀ u))‖ ≤
      exp (-(t:ℝ)*μ) * √(ray l p₀ (u 2)) * √(varianceAt l x) := by
  let y := point p₀ u a
  have e := off_excited s g h a
  have o : ⟪φ y,φ empty⟫_ℂ = 0 := by rw [← inner_conj_symm,e _ g.vacuum.2,map_zero]
  have b : ⟪φ y,φ (advance x t)⟫_ℂ = ⟪A.T t (φ y),removeMean φ x⟫_ℂ := by
    rw [A.symm,removeMean,map_sub,map_smul,g.vacuum.2,_root_.inner_sub_right,inner_smul_right,o,
      mul_zero,sub_zero,g.shifts.2]
  change ‖plane l (pair (advance x t).data y.data)‖ ≤ _
  rw [← norm_pair g,b,g.variance_eq,vertical g p₀ a,Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (q _ e t) (norm_nonneg _))

#print axioms off_excited
#print axioms off_mean
#print axioms off_signal
#print axioms off_cluster

end YMCS.Marked.InfiniteBox.Elementary
