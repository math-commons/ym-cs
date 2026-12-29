import TimeCloverLinear

/-!
# All exterior time responses of a separated clover product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Response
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

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}

def part (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m) (n : ℕ)
    (w : Mesh 1) (j : ℕ) := π₀ (record l A B P n w j)

def response (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m) (n : ℕ)
    (u : ℝ) := π₀ (torus l A.size B.size P (length n+u))

lemma part_limit (q : 0 < n) (l : ℕ) (π₀ : ℂ →L[ℝ] ℝ)
    (e : ∀ T, length n < T → Clear P (cell T A.size B.size)) :
    Stress.movingLimit Mesh.a BoxControl.fine (part π₀ l A B P n) (response π₀ l A B P n) := by
  intro u p M b
  exact (π₀.continuous.tendsto _).comp
    (motion l A B q p (e _ (lt_add_of_pos_right _ p)) b)

theorem responses (f : Replicas.Profile l Z₀) (v : Stress.Regular Z₀) (h : Fits P n) (q : 0 < n)
    (g : Clear (pair P P) (cell (length n) A.size B.size))
    (e : ∀ T, length n < T → Clear P (cell T A.size B.size))
    (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    Stress.Time.All Mesh.a BoxControl.fine (part π₀ l A B P n) (response π₀ l A B P n) := by
  haveI := BoxControl.fine_live
  have y : Stress.movingLimit Mesh.a BoxControl.fine (logAt l A B)
      (fun t => Stress.rect Z₀ t A.size B.size) :=
    Stress.panel_limit (Q:=id) (M:=A.len) (J:=B.len) f BoxControl.shrinks
      A.pos B.pos A.reaches B.reaches
  obtain ⟨W,w⟩ := v.trace.lists A.pos B.pos
  let z := rp l A.size B.size P (length n)
  have a : z < (|z|+1)^2 := by nlinarith only [le_abs_self z,abs_nonneg z,sq_nonneg |z|]
  apply Stress.Time.quotient (N:=countAt n) ⟨fun i => i.pos,BoxControl.shrinks⟩
    y (part_limit q l π₀ e) (Stress.Time.heat_smooth w) (BoxControl.positive q)
    (BoxControl.count_limit q) (fun i => Stress.step_valid i l (A.len i) (B.len i))
    (|z|+1) (by positivity)
  filter_upwards [reflected h q A B l p,
    (norm_limit A B (arm q) l P g).eventually (gt_mem_nhds a)] with i b c
  exact ⟨_,b,c.le⟩

#print axioms part_limit
#print axioms responses

end YMCS.Marked.InfiniteBox.Cylinder.Response
