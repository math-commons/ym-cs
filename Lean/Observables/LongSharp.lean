import LongOrder

/-!
# Uniform cylinder gaps at every strict subrate of the thermal exponent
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
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}

lemma BandAt.edge (a : BandAt W f d T z C μ) (u : Flat W d) : Stress.Edge W d := by
  refine ⟨a.rank,lt_of_le_of_ne (a.list.2.1 (Nat.zero_le d)) ?_,u⟩
  intro h
  have q := a.split.2 d le_rfl (h.symm ▸ a.list.top)
  rw [ShortTrace.energy,h] at q
  unfold ShortTrace.energy at q
  linarith only [a.rate,q]

lemma BandAt.sharp (a : BandAt W f d T z C μ) (u : Flat W d)
    (b : 7*C ≤ exp ((μ-σ)*T)) : Stress.Beyond W σ := by
  intro i e
  have w := a.edge u
  have v := Stress.unit_exp a.list e.1 T
  have h := Real.rpow_le_rpow (Stress.unit_bounds a.list i).1
    (div_le_div_of_nonneg_right (a.list.2.1 (w.minimal e)) a.list.top.le) a.pos.le
  rw [v] at h
  change _ ≤ Stress.unitWeight W d ^ T at h
  have g : exp (-Stress.jump W i*T) ≤ 7*C*exp (-μ*T) := by
    linarith only [h,w.floor a.list a.pos,a.mass]
  have l := g.trans (mul_le_mul_of_nonneg_right b (exp_pos _).le)
  rw [← exp_add,exp_le_exp] at l
  exact le_of_mul_le_mul_right (by linarith only [l] : σ*T ≤ Stress.jump W i*T) a.pos

theorem Unsplit.sharp (g : Unsplit sp d) (a : Fast (Stress.rect Z₀) z d C μ)
    (p : 0 < d) (v : 0 < μ) (b : 0 < C) (q : σ < μ) : UniformSeparation sp σ := by
  have y := grow_two.const_mul_atTop (sub_pos.mpr q)
  intro M
  filter_upwards [g M,grow_two.eventually (bands a p v b sp M),
    y.eventually (eventually_ge_atTop (7*C))] with n h w e
  intro X Y r
  exact (w X r.1 Y r.2).sharp (h X Y r) (e.trans ((le_add_of_nonneg_right one_pos.le).trans
    (add_one_le_exp _)))

theorem uniform_rates (a : Fast (Stress.rect Z₀) z d (pref d) μ) (f : Replicas.Profile l Z₀)
    (p : 0 < d) (v : 0 < μ) (u : Unsplit sp d) :
    Iterates l ∧ ∀ σ : ℝ, 0 < σ → σ < μ → UniformCylinders l σ := by
  obtain ⟨_,_,b,h⟩ := time_first f a p v u
  exact ⟨h.order b,fun _ s q => (u.sharp a p v (LimitRank.pref_pos d) q).cylinders f s⟩

#print axioms BandAt.edge
#print axioms BandAt.sharp
#print axioms Unsplit.sharp
#print axioms uniform_rates

end YMCS.Marked.InfiniteBox.Cylinder
