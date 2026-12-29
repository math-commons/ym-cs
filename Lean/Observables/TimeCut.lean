import TimeWindSites

/-!
# Moving a cut without changing the observable or its lattice response
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Motion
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
variable {E : Coordinates m} {R : Beam}

open Interior
open Response (curve)
variable {I : Type} {φ : Filter I} {U₁ V₁ T₁ : I → ℝ}
variable {p₀ : Fin m → Label} {ξ : I → Fin m → Period} {τ : Fin m → Period}
variable {S : Fin m → Bool} {d : I → ℝ}

variable {b₀ : Fin m → ℤ} {o : Fin m}

def Cuts (X Y T : ℝ) (P : Plan m) (S : Fin m → Bool) (b₀ : Fin m → ℤ) :=
  Admissible X Y T (wind P b₀ T) ∧ Admissible X Y T (group (wind P b₀ T) S (-T))

lemma Cuts.derivative (h : Cuts X Y T P S b₀) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    HasDerivAt (fun u => curve π₀ l X Y (group P S u) T)
      (velocity π₀ l X Y T (wind P b₀ T) S) 0 := by
  apply (relative h.1 h.2 l p).congr_of_eventuallyEq
  have i := h.1.near (ξ:=fun u => (group (wind P b₀ T) S u).pos) tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds (group_limit (d:=id) (wind P b₀ T) S
      (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id))
  filter_upwards [i] with u a
  rw [← wind_group]
  exact wind_value (by rw [wind_group]; exact a.1) l π₀

lemma Cuts.lattice_limit (h : Cuts A.size B.size T P S b₀)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    Tendsto (increment π₀ l A B P E S D₁) BoxControl.fine
      (𝓝 (velocity π₀ l A.size B.size T (wind P b₀ T) S)) := by
  refine (site_limit h.1 h.2 l p (reroute_tracks e b₀ t) t).congr' ?_
  exact (Stress.many BoxControl.shrinks t (show 0 < T from h.1.1.1 2) 1).mono
    fun w a => routed_step P E b₀ S l π₀ A B T w D₁ a

theorem Cuts.response (h : Cuts A.size B.size T P S b₀)
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    DifferentiableAt ℝ (fun u => curve π₀ l A.size B.size (group P S u) T) 0 ∧
      Tendsto (increment π₀ l A B P E S D₁) BoxControl.fine
        (𝓝 (deriv (fun u => curve π₀ l A.size B.size (group P S u) T) 0)) := by
  rw [(h.derivative l p).deriv]
  exact ⟨(h.derivative l p).differentiableAt,h.lattice_limit l p e t⟩

#print axioms Cuts.derivative
#print axioms Cuts.lattice_limit
#print axioms Cuts.response

end YMCS.Marked.InfiniteBox.Cylinder.Motion
