import CylinderFlow

/-!
# Strong continuity from an earlier representative of each word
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
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

variable (F : CommonTime.Flow E)

lemma advance_earlier (x : Word S) :
    ∃ (y : Word S) (t : ℝ≥0), 0 < t ∧ advance y t = x := by
  have q : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, t < x.data.pos j 2 :=
    eventually_all.mpr fun j => (gt_mem_nhds (x.upper.2 j)).filter_mono nhdsWithin_le_nhds
  have w : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,u,h⟩ := (w.and q).exists
  have v : Forward S.x S.y (move x.data (-t)) := by
    refine ⟨x.upper.1.translate _,fun j => ?_⟩
    change 0 < x.data.pos j 2 + clock (-t) 2
    simp only [clock,if_true];linarith [h j]
  refine ⟨⟨x.count,_,v⟩,⟨t,u.le⟩,u,?_⟩
  cases x
  simp [advance,move_add]
  change move _ (-t + t) = _
  rw [neg_add_cancel,move_zero]


theorem strong (h : Realizes l φ) (t : Acts φ F.T) (x : E) :
    Continuous (fun s => F.T s x) := by
  have f (y : E) (e : y ∈ Submodule.span ℂ (Set.range φ)) :
      Continuous (fun s => F.T s y) := by
    induction e using Submodule.span_induction with
    | mem y q =>
      obtain ⟨u,rfl⟩ := q
      obtain ⟨v,s,p,rfl⟩ := advance_earlier u
      rw [← t.2]
      exact orbit_cont F _ p
    | zero => simp [continuous_const]
    | add a b _ _ ha hb => simp only [map_add];exact ha.add hb
    | smul c a _ ha => simp only [map_smul];exact ha.const_smul c
  rw [Metric.continuous_iff]
  intro b ε u
  obtain ⟨y,e,g⟩ := h.dense.exists_dist_lt x (show 0 < ε/3 by positivity)
  obtain ⟨δ,p,j⟩ := Metric.continuous_iff.mp (f y e) b (ε/3) (by positivity)
  have q (s) : dist (F.T s x) (F.T s y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]; exact F.contract s _
  refine ⟨δ,p,fun a r => ?_⟩
  have k := dist_triangle (F.T a x) (F.T a y) (F.T b x)
  have z := dist_triangle (F.T a y) (F.T b y) (F.T b x)
  rw [dist_comm (F.T b y)] at z
  linarith [q a,q b,j a r]

#print axioms advance_earlier
#print axioms strong

end YMCS.Marked.InfiniteBox.Cylinder
