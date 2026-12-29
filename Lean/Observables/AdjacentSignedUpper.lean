import AdjacentSigned

/-!
# A strict thin inverse purity bound controls all later pairs
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}


variable {T₁ : Tower α prices g₂ k R 2 2}
open Slab.AlongTime.Window (maximum)

open Torus.Bridge.Chart
variable {β : ℝ} {a₀ b₀ : ℕ} {o : Mesh S}

lemma from_earlier (p : warm H) (i : 0 < n) (u : n+n ≤ m) (c : 0 ≤ C)
    (v : total H n ^ 2 ≤ C * total H (n+n)) (j : ℕ) : Pass H m j C := by
  apply from_mean p ((add_pos i i).trans_le u) c
  have a := from_double p i c v 1
  have b : total H (n+n) ≤ C * mean H (n+n) ^ (n+n) := by
    have d := a.2
    rw [pow_add _ (n+n),pow_one,pow_one,step p (add_pos i i),mul_pow,← mul_assoc,
      mul_comm (_ ^ (n+n)) (total H (n+n)),mul_le_mul_iff_left₀
        (pow_pos (total_pos p (add_pos i i)) (n+n))] at d
    exact d
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  refine (past p (add_pos i i) le_rfl).trans ?_
  have z := increasing p (add_pos i i) (Nat.le_add_right (n+n) s)
  rw [pow_add _ (n+n),← mul_assoc,mul_comm _ (_ ^ s)]
  exact mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mean_pos p (add_pos i i)).le z _) c))
    (pow_nonneg (mean_pos p ((add_pos i i).trans_le (Nat.le_add_right ..))).le s)

theorem small_of_double (p : 0 ≤ β) (i : 0 < n) (h : n+n ≤ m)
    (v : value β k a₀ b₀ n ^ 2 < C * value β k a₀ b₀ (n+n)) (u : 0 < j) :
    Small β k a₀ b₀ m j C := by
  have y := value_pos p k a₀ b₀ (n+n)
  obtain ⟨D,t,z⟩ := exists_between ((div_lt_iff₀ y).mpr v)
  have c := (div_nonneg (sq_nonneg _) y.le).trans t.le
  have s := (div_lt_iff₀ y).mp t
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ z c u.ne')
    (pow_pos (value_pos p k a₀ b₀ (m+j)) m))
  obtain ⟨G,w⟩ := panels p k a₀ b₀
  have o := (add_pos i i).trans_le h
  apply le_of_tendsto_of_tendsto ((w _ o).pow (m+j))
    (((w _ (add_pos o u)).pow m).const_mul (D^j))
  filter_upwards [(w _ i).eventually (lt_mem_nhds (value_pos p ..)),
    ((w _ i).pow 2).eventually_lt ((w _ (add_pos i i)).const_mul D) s] with l e b
  exact (from_earlier (live e i) i h c b.le j).2

#print axioms from_earlier
#print axioms small_of_double

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
