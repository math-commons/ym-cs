import TrialWindowPower

/-!
# The optimum of the finite trial problem converges to the continuum comparison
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
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

lemma cancel_optimal (u : 0 < L) (K : ℝ) (i : ℕ)
    (x : 0 < batch T i) (y : 0 < principal T i) (z : 0 < principal U i) :
    0 < maximum (T.panel i) (i+1) ∧ 0 < maximum (U.panel i) (i+1) ∧
    rating K (batch T i) (principal T i) (principal U i) =
      optimal K (i+1) (T.panel i) (U.panel i) := by
  rw [batch_eq u] at x ⊢
  rw [small_eq u] at y ⊢
  rw [large_eq u] at z ⊢
  have p := pos_of_mul_pos_right x (exp_pos _).le
  have q := pos_of_mul_pos_right y (exp_pos _).le
  have b := pos_of_mul_pos_right z (exp_pos _).le
  exact ⟨q,b,rating_cancel K _ p q b⟩

theorem optimal_limit (a : Profile (spacing L) w₀ g k P) (u : 0 < L)
    (V : Spectrum (Stress.rect P)) (h : Trace (box P L)) (K : ℝ)
    (T : Tower (spacing L) w₀ g k L 1 1) (U : Tower (spacing L) w₀ g k L 3 3) :
    Tendsto (fun i => optimal K (i+1) (T.panel i) (U.panel i)) atTop (𝓝 (ticket V K L)) ∧
    ∀ᶠ i in atTop, 0 < maximum (T.panel i) (i+1) ∧ 0 < maximum (U.panel i) (i+1) := by
  have x := batch_limit a u T
  obtain ⟨y,z⟩ := top_limit a u V h T U
  have e := (x.eventually (lt_mem_nhds (exp_pos _))).and
    ((y.eventually (lt_mem_nhds (exp_pos _))).and (z.eventually (lt_mem_nhds (exp_pos _))))
  refine ⟨?_,e.mono fun i w => ?_⟩
  · have f := ((x.log (exp_pos _).ne').add ((y.log (exp_pos _).ne').const_mul
      (coefficient K-1))).sub ((z.log (exp_pos _).ne').const_mul (coefficient K/9))
    rw [log_exp,log_exp,log_exp] at f
    rw [show ticket V K L = Stress.rect P L L L + (coefficient K-1)*(L*log (V.L L L 0)) -
        coefficient K/9*(L*log (V.L (3*L) (3*L) 0)) by
      simp only [ticket,entropy_eq V u,variation,length,pow_zero,one_mul];ring]
    exact f.congr' (e.mono fun i w => (cancel_optimal u K i w.1 w.2.1 w.2.2).2.2)
  have r := cancel_optimal u K i w.1 w.2.1 w.2.2
  exact ⟨r.1,r.2.1⟩

#print axioms cancel_optimal
#print axioms optimal_limit

end YMCS.Five.Exterior.Slab.AlongTime.Window
