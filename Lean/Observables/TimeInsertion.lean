import TimePacket

/-!
# Physical time response for an isolated insertion or a full layer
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

lemma group_clear (c : Clear P (cell T X Y)) (S : Fin m → Bool) :
    Clear (group P S (-T)) (cell T X Y) := by
  have y := wind_clear c (fun j => if S j then -1 else 0)
  have e : group P S (-T) = wind P (fun j => if S j then -1 else 0) T := by
    simp only [group,wind]
    congr 1
    funext j i
    by_cases h : i = 2 <;> cases S j <;> simp [h]
  rw [e]
  exact y

lemma Packet.cuts (q : Packet P S T u) (c : Clear P (cell T X Y)) :
    ∃ b₀, Cuts X Y T P S b₀ := by
  obtain ⟨b,h⟩ := before_after q (show 0 < T from c.1 2)
  have r := wind_clear c b
  exact ⟨b,half_open r (fun j => (h j).1),half_closed (group_clear r S) (fun j => (h j).2)⟩

theorem Packet.response (q : Packet P S T u) (c : Clear P (cell T A.size B.size))
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    DifferentiableAt ℝ (fun v => curve π₀ l A.size B.size (group P S v) T) 0 ∧
      Tendsto (increment π₀ l A B P E S D₁) BoxControl.fine
        (𝓝 (deriv (fun v => curve π₀ l A.size B.size (group P S v) T) 0)) := by
  obtain ⟨b,h⟩ := q.cuts c
  exact h.response l p e t

def alone (o : Fin m) (j : Fin m) := decide (j = o)

def Isolated (P : Plan m) (T : ℝ) (o : Fin m) :=
  ∀ j, j ≠ o → ∀ n : ℤ, (P.pos j 2 - P.pos o 2)/T ≠ (n:ℝ)

lemma Isolated.packet (q : Isolated P T o) : Packet P (alone o) T (P.pos o 2) := by
  intro j
  simp only [alone,decide_eq_true_eq]
  refine ⟨fun r => ?_,fun ⟨n,h⟩ => Classical.byContradiction fun d => q j d n h⟩
  subst j
  exact ⟨0,by simp⟩

theorem insertion (q : Isolated P T o) (c : Clear P (cell T A.size B.size))
    (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖) (e : Tracks P E)
    (t : Stress.tracks Mesh.a BoxControl.fine D₁ T) :
    DifferentiableAt ℝ (fun v => curve π₀ l A.size B.size (group P (alone o) v) T) 0 ∧
      Tendsto (increment π₀ l A B P E (alone o) D₁) BoxControl.fine
        (𝓝 (deriv (fun v => curve π₀ l A.size B.size (group P (alone o) v) T) 0)) :=
  q.packet.response c l p e t

#print axioms group_clear
#print axioms Packet.cuts
#print axioms Packet.response
#print axioms Isolated.packet
#print axioms insertion

end YMCS.Marked.InfiniteBox.Cylinder.Motion
