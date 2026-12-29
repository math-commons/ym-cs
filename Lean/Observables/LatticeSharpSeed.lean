import LatticeSharpStep

/-!
# Starting at any strict subrate of the scalar exponent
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

lemma log_err (h : |exp U-1| ≤ ε) (e : ε ≤ 1/2) : |U| ≤ 3*ε := by
  have j := abs_le.mp h
  have a := log_square (show 1/3 ≤ exp U by linarith)
  rw [log_exp] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at b
  nlinarith only [a,b,sq_abs U,abs_nonneg U,(abs_nonneg _).trans h]

def StrictStart (P : Period → ℝ) (L z : ℝ) :=
  0 < L ∧ 0 < z ∧ ∀ x ∈ Set.Icc L (2*L), ∀ y ∈ Set.Icc L (2*L),
    2*Stress.rect P L x y - Stress.rect P (2*L) x y < boundAt z / 36

theorem strict_late (h : Fast (Stress.rect P) z₀ 1 C μ) (v : 0 < σ) (g : σ < μ) :
    ∀ᶠ L : ℝ in atTop, StrictStart P L (σ*L) := by
  have l := Stress.exp_obstruction g (by norm_num : (0:ℝ) < 1/(82944*36)) (9*C)
  filter_upwards [eventually_gt_atTop 0,h 2,
    (Cylinder.exp_fades (v.trans g) C).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),l]
    with L p f e q
  refine ⟨p,mul_pos v p,fun x a y b => ?_⟩
  have z (t) (u : t ∈ Set.Icc L (2*L)) :
      |Stress.rect P t x y - z₀*(t*x*y)| ≤ 3*(C * exp (-μ*L)) := by
    have d := f t u x a y b
    rw [CloseAt,Nat.cast_one] at d
    exact log_err d (le_of_lt e)
  have k := (abs_le.mp (z L ⟨le_rfl,by linarith⟩)).2
  have j := (abs_le.mp (z (2*L) ⟨by linarith,le_rfl⟩)).1
  rw [boundAt,← neg_mul]
  linarith only [k,j,q]

lemma StrictStart.low (h : StrictStart P L z) (f : Replicas.Profile k P)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0)) (b : U ∈ Set.Icc L (2*L))
    (c : V ∈ Set.Icc L (2*L)) (t : Stress.tracks (fun i => (G i).a) φ N L)
    (x : Stress.tracks (fun i => (G i).a) φ M U)
    (y : Stress.tracks (fun i => (G i).a) φ J V) :
    ∀ᶠ i in φ, error (beta 1 (G i).a) k (N i) (M i) (J i) ≤ boundAt z / 36 := by
  have m := cost_limit f u h.1 (h.1.trans_le b.1) (h.1.trans_le c.1) t x y
  filter_upwards [m.eventually (gt_mem_nhds (h.2.2 _ b _ c)),Stress.many u t h.1 2] with i w r
  exact (cost_bounds (Stencil.beta_pos (G i)).le r k _ _).1.trans (le_of_lt w)

#print axioms log_err
#print axioms strict_late
#print axioms StrictStart.low

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
