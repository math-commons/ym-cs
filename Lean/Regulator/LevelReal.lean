import LevelPass
import LevelWeight
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

/-- Recover integer multiplicity from simultaneous approximations at
integer times on each of the successively finer time grids. -/
theorem MeshSpectrum.realize (u : MeshSpectrum f)
    (c : ∀ t, 0 < t → ContinuousAt f t) :
    ∃ X, HeatList f X := by
  let r := f 1+1
  let g := fun t => f t - t*r
  have m : MeshSpectrum g := u.sub r
  have p : g 1 < 0 := by unfold g r; linarith
  have d (t) (h : 0 < t) : ContinuousAt g t :=
    (c t h).sub (continuousAt_id.mul continuousAt_const)
  choose W a using m.frame p
  obtain ⟨Y,l,k,φ,b,w⟩ := selection a
  have s : HeatList g Y := ⟨l,k,fun _ v => heat_pass a v d b w⟩
  exact ⟨_,HeatList.restore (f := f) (r := r) s⟩

lemma HeatList.top (h : HeatList f X) : 0 < X 0 := by
  by_contra! e
  have z : X = fun _ => 0 :=
    funext fun j => le_antisymm ((h.2.1 (Nat.zero_le j)).trans e) (h.1 j)
  have k := (h.2.2 1 zero_lt_one).tsum_eq
  rw [z] at k
  exact (exp_pos (f 1)).ne' (by simpa using k.symm)

end
end YMCS.Torus.ShortTrace
