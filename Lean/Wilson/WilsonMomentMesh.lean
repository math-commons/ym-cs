import WilsonMomentLaw
/-!
# Uniform midpoint mass and a common exact law for every integer offset
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}
open Time.Beam
open scoped ENNReal NNReal
variable {G : ℝ → ℝ} {θ s t δ x : ℝ} {m : ℕ}


lemma mesh_times (p : m < n) :
    time n (n+m) = 1/2 + delta n m ∧ time n (n-m) = 1/2 - delta n m := by
  have c := center_time n
  rw [← c]
  unfold time delta
  rw [Nat.cast_add,Nat.cast_sub p.le]
  constructor <;> ring

lemma mesh_small (u : m < n) : 0 ≤ delta n m ∧ delta n m < 1/2 := by
  have q : (m:ℝ)<n := by exact_mod_cast u
  exact ⟨div_nonneg (Nat.cast_nonneg _) (width_pos n).le,
    (div_lt_iff₀ (width_pos n)).mpr (by unfold width; linarith only [q])⟩

structure Grids (G : ℝ → ℝ) (D : ∀ n, Atoms n) : Prop where
  total (n : ℕ) : heat ((D n).law 0) 0 = G (1/2)-1
  both (n m : ℕ) (s : ℝ) : m < n →
    heat ((D n).law s) (s+delta n m) + heat ((D n).law s) (s+ -delta n m) =
      2 * (G (1/2 - delta n m)-1)

theorem grids (g : Interior θ G) : ∃ D, Grids G D := by
  choose D w using fun n => (good g.centered n).atomic
  refine ⟨D,?_,?_⟩
  · intro n
    rw [Atoms.total,w n n (by omega),row,center_time]
  intro n m s u
  have r := mesh_times u
  obtain ⟨p,q⟩ := mesh_small u
  have h : 1/2-delta n m ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have a := g.turn _ h
  rw [show 1-(1/2-delta n m)=1/2+delta n m by ring] at a
  rw [Atoms.even_moments _ _ u,w n (n+m) (by omega),w n (n-m) (by omega),row,row,r.1,r.2,a]
  ring

#print axioms mesh_times
#print axioms mesh_small
#print axioms Grids
#print axioms grids
end YMCS.Torus.WilsonLoop.Profile.Quadrature
