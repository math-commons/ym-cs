import TimeRoomLimit

/-!
# Higher time-period responses on the original signed lattices
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Interior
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

open Response (curve)

def Orders (π₀ : ℂ →L[ℝ] ℝ) (l : ℕ) (A B : Beam) (P : Plan m)
    (E : Coordinates m) (T : ℝ) :=
  ∀ j : ℕ, HasDerivAt (iteratedDeriv j (curve π₀ l A.size B.size P))
      (iteratedDeriv (j+1) (curve π₀ l A.size B.size P) T) T ∧
    ∀ M, Stress.tracks Mesh.a BoxControl.fine M T →
      Tendsto (fun w => Stress.Time.step w.a (fun k => π₀ (readAt l A B P E w k)) j (M w))
        BoxControl.fine (𝓝 ((-1:ℝ)^j * iteratedDeriv j (curve π₀ l A.size B.size P) T))

theorem Room.orders (h : Room A B R P) (e : Tracks P E) (l : ℕ) (p : ∀ z, |π₀ z| ≤ ‖z‖)
    (y : R.size < T) : Orders π₀ l A B P E T := by
  have v := h.all e l p
  intro j
  refine ⟨Response.remove_shift _ j T R.size (v.has j (sub_pos.mpr y)),?_⟩
  intro M g
  have a := v.read j _ (sub_pos.mpr y) _ (subtract y g)
  simp only [iteratedDeriv_comp_const_add,add_sub_cancel] at a
  refine a.congr' ?_
  filter_upwards [Stress.ordered (fun i => i.pos) (reach R) g y] with w q
  exact (move_step (fun k => π₀ (readAt l A B P E w k)) w.a j (start R w)
    (M w - start R w)).trans (congrArg _ (Nat.add_sub_of_le q.le))

lemma fit (h : Clear P (cell T A.size B.size)) (d : ∀ j, 0 < P.pos j 2 ∧ P.pos j 2 < T) :
    ∃ R, Room A B R P ∧ R.size < T := by
  have p : 0 < T := h.1 2
  have e : Separated A.size B.size P := by
    intro i j y
    obtain ⟨k,b⟩ := h.2 i j y
    change ∀ a : ℤ, P.pos i k / cell T A.size B.size k -
      P.pos j k / cell T A.size B.size k ≠ (a:ℝ) at b
    by_cases z : k=2
    · exact Or.inl (fun q => b 0 (by simp [z,q]))
    rw [show cell T A.size B.size k = cell 1 A.size B.size k by
      fin_cases k <;> first | rfl | exact (z rfl).elim] at b
    exact Or.inr ⟨k,z,b⟩
  have v : ∀ᶠ u in 𝓝[<] T, 0 < u ∧ ∀ j, P.pos j 2 < u :=
    ((lt_mem_nhds p).and (eventually_all.mpr fun j => lt_mem_nhds (d j).2)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨u,⟨b,c⟩,y⟩ := (v.and self_mem_nhdsWithin).exists
  exact ⟨spatial b,⟨b,⟨e,fun j => (d j).1⟩,c⟩,y⟩

theorem physical (l : ℕ) (h : Clear P (cell T A.size B.size))
    (d : ∀ j, 0 < P.pos j 2 ∧ P.pos j 2 < T) (e : Tracks P E) :
    Orders Complex.reCLM l A B P E T ∧ Orders Complex.imCLM l A B P E T := by
  obtain ⟨R,y,s⟩ := fit h d
  exact ⟨y.orders e l Complex.abs_re_le_norm s,y.orders e l Complex.abs_im_le_norm s⟩

#print axioms Room.orders
#print axioms fit
#print axioms physical

end YMCS.Marked.InfiniteBox.Cylinder.Interior
