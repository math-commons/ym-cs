import BandDefect

/-!
# A pair of contractions on three near-maximizers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
open scoped InnerProductSpace ComplexConjugate
variable {H : Strip.Cutoff.Panel} {m r : ℕ} {c : ℝ}
  {v : Fin d → V H}
variable {u o : V H} {A B' : V H →ₗ[ℂ] V H}

def Shrinks (A : V H →ₗ[ℂ] V H) := ∀ u, ‖A u‖ ≤ ‖u‖

lemma Shrinks.diagonal (f : Shrinks A) (h : ‖o‖ = 1) (x : V H) :
    ‖⟪o,A x⟫_ℂ‖ ≤ ‖x‖ := by
  apply le_trans (norm_inner_le_norm o (A x))
  rw [h,one_mul]
  exact f x

lemma Shrinks.move (f : Shrinks A) (h : ‖o‖ = 1) (u : V H) :
    ‖A u - ⟪o,A o⟫_ℂ • u‖ ≤ ‖rest o (A u)‖ + 2 * ‖rest o u‖ := by
  have t : A u - ⟪o,A o⟫_ℂ • u =
      rest o (A u) + ⟪o,A (rest o u)⟫_ℂ • o - ⟪o,A o⟫_ℂ • rest o u := by
    simp only [rest,map_sub,map_smul,inner_sub_right,inner_smul_right]
    module
  rw [t]
  refine le_trans (norm_sub_le ..) ?_
  refine le_trans (add_le_add_left (norm_add_le ..) _) ?_
  rw [norm_smul,norm_smul,h,mul_one]
  have k := f.diagonal h o
  rw [h] at k
  linarith [f.diagonal h (rest o u),mul_le_mul_of_nonneg_right k (norm_nonneg (rest o u))]

lemma exchange (f : Shrinks A) (g : Shrinks B') (h : ‖o‖ = 1) (u : V H) :
    ‖A (B' u) - B' (A u)‖ ≤
      2 * (‖rest o (A u)‖ + ‖rest o (B' u)‖) + 8 * ‖rest o u‖ := by
  let a := ⟪o,A o⟫_ℂ
  let b := ⟪o,B' o⟫_ℂ
  have e : A (B' u) - B' (A u) =
      (A (B' u - b • u) + b • (A u - a • u)) -
      (B' (A u - a • u) + a • (B' u - b • u)) := by
    simp only [map_sub,map_smul]
    module
  rw [e]
  refine le_trans (norm_sub_le ..) ?_
  refine le_trans (add_le_add (norm_add_le ..) (norm_add_le ..)) ?_
  rw [norm_smul,norm_smul]
  have k : ‖a‖ ≤ 1 := (f.diagonal h o).trans_eq h
  have j : ‖b‖ ≤ 1 := (g.diagonal h o).trans_eq h
  have M := g.move h u
  have N := f.move h u
  change ‖B' u - b • u‖ ≤ _ at M
  change ‖A u - a • u‖ ≤ _ at N
  linarith [mul_le_mul_of_nonneg_right k (norm_nonneg (B' u - b • u)),
    mul_le_mul_of_nonneg_right j (norm_nonneg (A u - a • u)),
    f (B' u - b • u),g (A u - a • u)]

lemma crossing (f : Shrinks A) (g : Shrinks B') (h : ‖o‖ = 1)
    (z : t ≤ ‖A (B' u) - B' (A u)‖) :
    t/12 ≤ ‖rest o u‖ ∨ t/12 ≤ ‖rest o (A u)‖ ∨ t/12 ≤ ‖rest o (B' u)‖ := by
  by_contra! b
  linarith [exchange f g h u,b.1,b.2.1,b.2.2]

#print axioms Shrinks.diagonal
#print axioms Shrinks.move
#print axioms exchange
#print axioms crossing

end YMCS.Five.Exterior.Slab.Band
