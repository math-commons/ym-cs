import LatticeSharpSeed

/-!
# Propagation from continuum log ratios to dyadic lattice heat tails
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {U V W z : ℝ}
variable {δ σ ρ z₀ : ℝ}

def Starts (β : ℝ) (k : ℤ) (t : ℕ) (z : ℝ) :=
  0 ≤ β ∧ 2 ≤ t ∧ 0 < z ∧ Wide β k t t (boundAt z)

theorem StrictStart.begin_at (h : StrictStart P L z) (f : Replicas.Profile k P)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0)) (t : Stress.tracks (fun i => (G i).a) φ N L) :
    ∀ᶠ i in φ, Starts (beta 1 (G i).a) k (N i) z := by
  have a : L ≤ 2*L := by linarith [h.1]
  have b : L ∈ Set.Icc L (2*L) := ⟨le_rfl,a⟩
  have c : 2*L ∈ Set.Icc L (2*L) := ⟨a,le_rfl⟩
  filter_upwards [Stress.many u t h.1 2,h.low f u b b t t t,h.low f u b c t t (doubled t),
    h.low f u c b t (doubled t) t,h.low f u c c t (doubled t) (doubled t)] with i r d j e g
  have p := (Stencil.beta_pos (G i)).le
  have w : Corners (beta 1 (G i).a) k (N i) (boundAt z/36) := by
    rintro x (rfl|rfl) y (rfl|rfl) <;> assumption
  refine ⟨p,r,h.2.1,fun x y v o q m => ?_⟩
  exact (w.cover p r (by norm_num : (0:ℝ) ≤ 2) v o (by exact_mod_cast q)
    (by exact_mod_cast m)).trans_eq (by ring)

theorem Starts.tail (h : Starts β k t z) (a : t ≤ x) (b : t ≤ y)
    (c : x ≤ 2*(2^i*t)) (d : y ≤ 2*(2^i*t)) :
    exp (error β k (2^i*t) x y) ≤ 1+exp (-(2^i*z)) := by
  have q := h.2.1.trans (Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i))
  have g := h.2.2.1
  have e := h.2.2.2.iterate h.1 h.2.1 g i x y a b c d
  have v := e.trans (bound_small (by positivity))
  have u := exp_estimate (error_nn h.1 q k x y) (show error β k (2^i*t) x y ≤ 1/2 by linarith)
  unfold boundAt at e
  linarith [exp_pos (-(2^i*z))]

theorem Starts.gap (h : Starts β k t z) (a : t ≤ x) (b : t ≤ y) (j : ℕ) :
    unitWeight (bareList k β x y) (j+1) ≤ exp (-z/(t:ℝ)) := by
  let i := max x y
  have p := h.2.1
  have u := Nat.lt_two_pow_self (n:=i)
  have v := Nat.le_mul_of_pos_right (2^i) (show 0 < t by omega)
  have e := h.tail (i:=i) a b (by unfold i at *; omega) (by unfold i at *; omega)
  have q := bare_valid k x y h.1
  have r := residual_sum q (p.trans (Nat.le_mul_of_pos_left t (by positivity : 0 < 2^i)))
  have s := (r.summable.le_tsum j (fun d _ => pow_nonneg (div_nonneg (q.1 _) q.top.le) _)).trans_eq r.tsum_eq
  have g : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have f : (exp (-z/(t:ℝ)))^(2^i*t) = exp (-(2^i*z)) := by
    rw [← exp_nat_mul]
    push_cast
    congr 1
    field_simp
  by_contra! no
  apply (pow_lt_pow_left₀ no (exp_pos _).le (show 2^i*t ≠ 0 by positivity)).not_ge
  rw [f]
  exact s.trans (sub_le_iff_le_add'.mpr e)

#print axioms StrictStart.begin_at
#print axioms Starts.tail
#print axioms Starts.gap

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
