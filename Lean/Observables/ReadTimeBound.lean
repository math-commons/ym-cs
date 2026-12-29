import ReadApprox

/-!
# Control every long period by the selected measurements
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}

variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped InnerProductSpace ENNReal
open Stress (unitWeight heatMass unit_bounds heat_mass_sum)
variable {R Q : ℝ} {g : ℝ → ℂ}
open LimitRank (Fast pref Uniform)
variable {κ η δ ε γ M ρ σ τ : ℝ} {c₀ c₁ c₂ : ℂ} {sp : Spectrum (Stress.rect Z₀)}
variable {S : Base}

variable {S₀ : Finset ℝ}

theorem SampleTimes.bound (s : SampleTimes W d U S₀)
    (a : Approximated f W d g c₀ U ε) (h : HeatList f W) (p : 0 < U)
    (r : heatMass f W U ≤ (d:ℝ)+1) (e : 0 ≤ ε) (j : 0 ≤ δ)
    (u : ∀ t ∈ S₀, dist (g t) c₀ ≤ δ) (q : U ≤ T) :
    dist (g T) c₀ ≤ ε + (3^d-1)*(ε+((d:ℝ)+1)*δ) := by
  obtain ⟨b,v⟩ := a
  have w (t) (i : t ∈ S₀) :
      ‖evalAt (range d) (powerAt W) b t‖ ≤ ε + ((d:ℝ)+1)*δ := by
    have y := u t i
    rw [dist_eq_norm] at y
    have t₀ := s.2.2.1 t i
    have x := norm_sub_norm_le (evalAt (range d) (powerAt W) b t)
      ((heatMass f W t : ℂ)*(g t-c₀))
    rw [norm_sub_rev] at x
    refine (sub_le_iff_le_add.mp (x.trans (v t t₀))).trans (add_le_add le_rfl ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Stress.mass_pos h (p.trans_le t₀)).le]
    exact mul_le_mul ((Stress.mass_decrease h p t₀).trans r) y (norm_nonneg _) (by positivity)
  have t := s.2.2.2 b _ (by positivity) w T q
  rw [card_range] at t
  have z := norm_sub_norm_le ((heatMass f W T : ℂ)*(g T-c₀)) (evalAt (range d) (powerAt W) b T)
  have l := (sub_le_iff_le_add.mp (z.trans (v T q))).trans (add_le_add le_rfl t)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Stress.mass_pos h (p.trans_le q)).le] at l
  rw [dist_eq_norm]
  exact (le_mul_of_one_le_left (norm_nonneg _) (Stress.mass_ge h (p.trans_le q))).trans l

lemma uniform_cost (H : ℝ) (c : ℂ) (d : ℕ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      √(H*δ) + δ*‖c‖ + (3^d-1)*(√(H*δ) + δ*‖c‖ + ((d:ℝ)+1)*δ) < ε := by
  have w : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have b := (w.const_mul H).sqrt.add (w.mul_const ‖c‖)
  have h := b.add ((b.add (w.const_mul ((d:ℝ)+1))).const_mul (3^d-1))
  simp only [mul_zero,zero_mul,zero_add,Real.sqrt_zero] at h
  exact ((eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)).and
    (h.eventually (gt_mem_nhds e))).exists

#print axioms SampleTimes.bound
#print axioms uniform_cost

end YMCS.Marked.InfiniteBox.Cylinder
