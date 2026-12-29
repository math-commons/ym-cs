import BandCrossing

/-!
# A crossing witness for two comparable leading weights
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

def Cheap (H : Strip.Cutoff.Panel) (m : ℕ) (K D t : ℝ) (u : V H) :=
  D * (K * ‖u‖^2 - ray H m u) ≤ (D - 1) * K * (t/12)^2

lemma Cheap.second (a : 0 < Fintype.card H.J) (p : 0 < D)
    (y : Strip.Cutoff.raw H 0 ^ m ≤ K) (l : 0 < t)
    (w : Cheap H m K D t u) (c : t/12 ≤ ‖rest (frame H (peak a)) u‖) :
    K ≤ D * Strip.Cutoff.raw H 1 ^ m := by
  have b := outside a m u
  have z := norm_rest ((frame H).orthonormal.norm_eq_one (peak a)) u
  have M : ‖rest (frame H (peak a)) u‖^2 ≤ ‖u‖^2 := by
    linarith [sq_nonneg ‖⟪frame H (peak a),u⟫_ℂ‖]
  have j : (K - Strip.Cutoff.raw H 1 ^ m) * ‖rest (frame H (peak a)) u‖^2 ≤
      K * ‖u‖^2 - ray H m u := by
    linarith [mul_le_mul_of_nonneg_left M (sub_nonneg.mpr y)]
  have s : Antitone (Strip.Cutoff.raw H) := pad_down (fun _ => (basis H).nn _) (sorted H)
  have f := (pow_le_pow_left₀ (raw_nn H 1) (s (Nat.zero_le 1)) m).trans y
  have N := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 2)
      (sub_nonneg.mpr f)).trans j
  have e := (mul_le_mul_of_nonneg_left N p.le).trans w
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (t/12)^2 by positivity)
  linarith

def Crosses (H : Strip.Cutoff.Panel) (δ e : ℝ) :=
  ∃ m : ℕ, ∃ K t : ℝ, ∃ u : V H, ∃ A B : V H →ₗ[ℂ] V H,
    0 < m ∧ 0 ≤ K ∧ Upper H m K ∧ 0 < t ∧ Shrinks A ∧ Shrinks B ∧
    t ≤ ‖A (B u) - B (A u)‖ ∧
    let P := Cheap H m K ((1+e)^(δ*(m:ℝ))) t
    P u ∧ P (A u) ∧ P (B u)

theorem Crosses.bound (v : Crosses H δ e) (p : 0 < δ) (h : 0 ≤ e) (c : ℝ) :
    weights H c δ 0 ≤ (1+e)*weights H c δ 1 := by
  obtain ⟨m,K,t,u,A,B,j,k,l,z,f,g,r,x,y,b⟩ := v
  refine of_raw p h j ?_ c
  by_cases a : 0 < Fintype.card H.J
  · have q : 0 < (1+e)^(δ*(m:ℝ)) := by positivity
    have w := l.bound j k
    apply w.trans
    obtain v|v|v := crossing f g ((frame H).orthonormal.norm_eq_one (peak a)) r
    · exact x.second a q w z v
    · exact y.second a q w z v
    · exact b.second a q w z v
  have u : Strip.Cutoff.raw H 0 = 0 := by simp only [Strip.Cutoff.raw,pad,dif_neg a]
  rw [u,zero_pow j.ne']
  exact mul_nonneg (by positivity) (pow_nonneg (raw_nn ..) _)

theorem thin_of_crossing (T : Tower β w g k R x y) (p : ∀ i, 0 < β i) (r : 0 < R)
    (h : 0 ≤ e) (v : ∃ᶠ i in atTop, Crosses (T.panel i) (β i/R) e) :
    Thin β w g k R x y 2 e :=
  ⟨T,v.mono fun i a => a.bound (div_pos (p i) r) h _⟩

#print axioms Cheap.second
#print axioms Crosses.bound
#print axioms thin_of_crossing

end YMCS.Five.Exterior.Slab.Band
