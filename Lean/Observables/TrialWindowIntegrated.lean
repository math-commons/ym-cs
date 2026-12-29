import TrialWindowGroup

/-!
# Integrated conditional estimates and one lower trial certify the entire test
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

open Integrated
open scoped ComplexOrder MatrixOrder
variable {ι D κ : Type} [Fintype ι] [Fintype κ] [AddCommGroup D] [Module ℂ D]
  {π₀ : Slab.V H →ₗ[ℂ] D} {p : ι → ℝ} {G C₀ : ι → Slab.V H → Slab.V H}
  {η h b₀ : ℝ} {cuts : FieldM κ H.J} {E : Matrix H.J H.J ℂ}

lemma rating_cap (q : 0 < r) (p : 0 < B) (u : 0 < x) (v : 0 < z)
    (e : ε < 1) (y : (1-ε)*x ≤ r*B)
    (w : log (r/(1-ε)) + coefficient K/9*log (B^9/z) ≤ cap r) :
    rating K x B z ≤ cap r := by
  have i : (0:ℝ) < r := by exact_mod_cast q
  have t := sub_pos.mpr e
  have h : x ≤ r/(1-ε)*B := by
    rw [div_mul_eq_mul_div,le_div_iff₀ t,mul_comm]
    exact y
  have f := log_le_log u h
  rw [log_mul (div_pos i t).ne' p.ne'] at f
  rw [log_div (pow_pos p _).ne' v.ne',log_pow,Nat.cast_ofNat] at w
  unfold rating
  linarith only [f,w]

theorem group_trial_bound (q : 0 < r) (y : 0 < m) (z : 0 < B)
    (w : FormBound H m B) (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^m)
    (c : GroupCost (probability cuts) (posterior cuts) r ε) (j : ε < 1)
    {f : Slab.V H'} (n : ‖f‖ = 1) (v : 0 < (⟪f,tick H' m f⟫_ℂ).re)
    (cost : log (r/(1-ε)) + coefficient K/9*log (B^9/(⟪f,tick H' m f⟫_ℂ).re) ≤ cap r) :
    trial K r m H H' := by
  obtain ⟨u,d⟩ := group_cap w y z.le s e c
  exact ⟨B,f,z,w,n,v,rating_cap q z u v j d cost⟩

theorem integrated_trial (q : 0 < r) (y : 0 < m) (z : 0 < B)
    (t : TrialBlock H m π₀ h b₀) (a₀ : LocalCost p G (tick H m) C₀ a b)
    (v₀ : Comparison p G π₀ δ η)
    (x₀ : h ≤ B) (y₀ : a+b*(1-δ*(1-2*η)) ≤ B)
    (r₀ : b₀^2 ≤ (B-h)*(B-(a+b*(1-δ*(1-2*η)))))
    (s : PositiveCuts cuts) (e : ∑ x, cuts x = H.T^m)
    (c : GroupCost (probability cuts) (posterior cuts) r ε) (j : ε < 1)
    {f : Slab.V H'} (n : ‖f‖ = 1) (v : 0 < (⟪f,tick H' m f⟫_ℂ).re)
    (cost : log (r/(1-ε)) + coefficient K/9*log (B^9/(⟪f,tick H' m f⟫_ℂ).re) ≤ cap r) :
    trial K r m H H' :=
  group_trial_bound q y z (integrated_form t a₀ v₀ x₀ y₀ r₀) s e c j n v cost

#print axioms rating_cap
#print axioms group_trial_bound
#print axioms integrated_trial

end YMCS.Five.Exterior.Slab.AlongTime.Window
