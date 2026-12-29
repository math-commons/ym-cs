import WilsonMomentMesh
/-!
# A positive limiting offset survives rounding in both thermal directions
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

variable {D : ∀ n, Atoms n} {μ ν : FiniteMeasure Band} {f : Filter ℕ}

def rounds (d : ℝ) (n : ℕ) := ⌊d * width n⌋₊

def point (d : ℝ) (n : ℕ) := delta n (rounds d n)

lemma widths : Tendsto width atTop atTop := by
  refine tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
  unfold width
  linarith only [show (0:ℝ) ≤ n from Nat.cast_nonneg _]

lemma round_limit (p : 0 ≤ t) : Tendsto (point t) atTop (𝓝 t) := by
  have q := (tendsto_const_nhds (x:=t)).sub (tendsto_inv_atTop_zero.comp widths)
  rw [sub_zero] at q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le q tendsto_const_nhds ?_ ?_
  · intro n
    simp only [Function.comp_apply,point,delta,rounds]
    rw [le_div_iff₀ (width_pos n),sub_mul,inv_mul_cancel₀ (width_pos n).ne']
    linarith only [Nat.lt_floor_add_one (t * width n)]
  intro n
  exact (div_le_iff₀ (width_pos n)).mpr (Nat.floor_le (mul_nonneg p (width_pos n).le))

theorem inside (p : 0 ≤ t) (q : t < 1/2) : ∀ᶠ n : ℕ in atTop, rounds t n < n := by
  filter_upwards [widths.eventually (eventually_gt_atTop (3/(1/2-t)))] with n x
  have h : t*width n < n := by
    have y := (div_lt_iff₀ (sub_pos.mpr q)).mp x
    unfold width at y ⊢
    linarith only [y]
  exact_mod_cast (Nat.floor_le (mul_nonneg p (width_pos n).le)).trans_lt h

theorem displayed (g : Interior θ G) (d : Grids G D) (p : 0 ≤ t) (q : t < 1/2)
    (s : ℕ → ℝ) : Tendsto
      (fun n => heat ((D n).law (s n)) (s n+point t n) +
        heat ((D n).law (s n)) (s n+ -point t n)) atTop (𝓝 (2*(G (1/2-t)-1))) := by
  have k := g.continuous.continuousAt
    (isOpen_Ioo.mem_nhds (show 1/2-t ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩))
  have z := (k.tendsto.comp ((round_limit p).const_sub (1/2))).sub_const 1
  refine (z.const_mul 2).congr' ?_
  filter_upwards [inside p q] with n u
  exact (d.both _ _ _ u).symm

#print axioms widths
#print axioms round_limit
#print axioms inside
#print axioms displayed
end YMCS.Torus.WilsonLoop.Profile.Quadrature
