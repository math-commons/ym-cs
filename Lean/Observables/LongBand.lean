import LongSpread

/-!
# Uniform alternatives for each sufficiently large spatial torus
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}

lemma regular (f : Replicas.Profile l Z₀) : Stress.Regular Z₀ := by
  obtain ⟨Q,h,u⟩ := Stress.actual (l:ℤ)
  have e {t x y : ℝ} (p : 0 < t) (q : 0 < x) (b : 0 < y) :
      Stress.rect Z₀ t x y = Stress.rect Q t x y := by
    haveI := thermal_samples one_pos _ (cell_live p q b)
    exact tendsto_nhds_unique (f.2 _ (cell_live p q b)) (u.2 _ (cell_live p q b))
  refine ⟨f.1,fun p q b => (e p q b).trans ((h.trace.turn p q b).trans (e b p q).symm),?_⟩
  intro x y a b
  obtain ⟨W,g⟩ := h.trace.lists a b
  refine ⟨W,g.1,g.2.1,fun t p => ?_⟩
  dsimp only
  rw [e p a b]
  exact g.2.2 t p

structure BandAt (W : ℕ → ℝ) (f : ℝ → ℝ) (d : ℕ) (T z C μ : ℝ) : Prop where
  list : HeatList f W
  pos : 0 < T
  rank : 0 < d
  coeff : 0 < C
  rate : 0 < μ
  mass : Stress.heatMass f W T ≤ d+7*(C*exp (-μ*T))
  split : LimitRank.Split W d T z (C*exp (-μ*T)) μ

lemma bands (a : Fast (Stress.rect Z₀) z d C μ) (p : 0 < d) (v : 0 < μ) (b : 0 < C)
    (sp : Spectrum (Stress.rect Z₀)) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ X ∈ Set.Icc T (M*T), ∀ Y ∈ Set.Icc T (M*T),
      BandAt (sp.L X Y) (fun s => Stress.rect Z₀ s X Y) d T (z*(X*Y)) C μ := by
  let K := max M 2
  have j : 2 ≤ K := le_max_right _ _
  have g : M ≤ K := le_max_left _ _
  have r : (0:ℝ)<d/2 := by positivity
  filter_upwards [a K,a.band p (uniform_log a p v) sp v (by linarith : 1 ≤ K),
    (exp_fades v C).eventually (gt_mem_nhds r),eventually_gt_atTop 0] with t h k y q
  intro X i Y m
  have f := Set.Icc_subset_Icc (le_refl t) (mul_le_mul_of_nonneg_right g q.le)
  have w := sp.heat X Y (q.trans_le i.1) (q.trans_le m.1)
  refine ⟨w,q,p,b,v,?_,k X (f i) Y (f m)⟩
  have n : 2*t ≤ K*t := mul_le_mul_of_nonneg_right j q.le
  exact mass_upper w p q y.le (h _ ⟨le_rfl,by linarith⟩ _ (f i) _ (f m))
    (h _ ⟨by linarith,n⟩ _ (f i) _ (f m))

#print axioms regular
#print axioms bands

end YMCS.Marked.InfiniteBox.Cylinder
