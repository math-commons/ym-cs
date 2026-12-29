import AspectScalar

/-!
# Keeping the large reference cube fixed while tripling the local scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}

lemma fixed_ref (P : Period → ℝ) (L : ℝ) (p : 0 < K) :
    start (box P (3*L)) (K/3) = diff (box P L) K 3 3 3 := by
  unfold start diff LimitRank.excess LimitRank.dens box
  rw [show K/3*(3*L) = K*L by ring,one_mul]
  field_simp

lemma fixed_end (P : Period → ℝ) (L : ℝ) (p : 0 < K) :
    diff (box P (3*L)) (K/3) (K/3) 1 1 = diff (box P L) K K 3 3 := by
  unfold diff LimitRank.excess LimitRank.dens box
  rw [show K/3*(3*L) = K*L by ring,one_mul]
  field_simp

theorem enlarge (h : Trace (box P L)) (p : 0 < K) :
    cost (box P (3*L)) (K/3) ≤ 27 * cost (box P L) K := by
  rw [cost,fixed_end _ _ p,div_le_iff₀ (by positivity : 0 < K/3)]
  linarith only [long_end h p (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ) ≤ 3)]

theorem count_bound (h : Trace F) (q : 6 ≤ K) :
    logB F ≤ start F K + (start F K - diff F K 3 3 3)/2 + 54*cost F K := by
  have a := near h q le_rfl le_rfl (by norm_num : (1:ℝ) ≤ 3)
    (by norm_num : (1:ℝ) ≤ 3) (by norm_num : (1:ℝ) ≤ 3) le_rfl le_rfl le_rfl le_rfl
  unfold start logB diff LimitRank.excess at *
  linarith only [a]

#print axioms fixed_ref
#print axioms fixed_end
#print axioms enlarge
#print axioms count_bound

end YMCS.Five.Exterior.Slab.AlongTime.Window
