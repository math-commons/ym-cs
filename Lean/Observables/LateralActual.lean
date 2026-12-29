import LateralBand

/-!
# Stabilization and exponential accuracy for the original finite-mesh heat traces
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α A B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

structure Thermodynamic (β : ℝ) (k : ℤ) (d : ℕ) (μ : ℝ) : Prop where
  nn : 0 ≤ β
  rank : 0 < d
  rate : 0 < μ
  restart : ∀ᶠ t in atTop, Ready β k d t (1/t)
  heat : StableBand β k d μ
  flat : Flat β k d
  cubes : Tendsto (diag β k) atTop (𝓝 (log d))

theorem Ready.stable (h : Ready β k r n M) :
    ∃ d μ, d ≤ r ∧ Thermodynamic β k d μ := by
  obtain ⟨d,A,p,b,z,w,u,y⟩ := h.survives
  obtain ⟨N,i⟩ := y.exists
  exact ⟨d,_,b,h.nn,p,lt_min (stretch_pos h.rank h.rate) i.rate,y,h.band w z i,u,
    by rw [← z,log_exp];exact w.2.1⟩

lemma Thermodynamic.unique {η : ℝ} (b : Thermodynamic β k d μ)
    (w : Thermodynamic β k r η) : d = r := by
  have g := congrArg exp (tendsto_nhds_unique b.cubes w.cubes)
  rw [exp_log (by exact_mod_cast b.rank : 0 < (d:ℝ)),
    exp_log (by exact_mod_cast w.rank : 0 < (r:ℝ))] at g
  exact_mod_cast g

theorem lattice_stable (p : ThermalBound.Scalar l r) :
    ∃ δ > 0, ∀ w : Mesh 1, w.a < δ → ∃ d μ, d ≤ r ∧ Thermodynamic (beta 1 w.a) l d μ := by
  obtain ⟨_,_,_,b,_,a⟩ := physical p
  obtain ⟨_,u⟩ := a.exists
  obtain ⟨δ,v,f⟩ := u.fine
  refine ⟨δ,v,fun w y => ?_⟩
  obtain ⟨d,μ,z,t⟩ := (f w y).1.stable
  exact ⟨d,μ,z.trans b,t⟩

lemma deficit_single (p : 0 ≤ β) (a : 2 ≤ t) (k : ℤ) (v : i < d) (x y : ℕ) :
    1 - weights (bareList k β x y) t i ≤ loss β k d t x y := by
  have u := valid (bare_valid k x y p) a
  have b : 0 ≤ discarded β k d t x y := tsum_nonneg fun _ => u.nn _
  have z := single_le_sum (f:=fun j => 1 - weights (bareList k β x y) t j)
    (fun j _ => sub_nonneg.mpr ((u.order (Nat.zero_le j)).trans_eq u.first)) (mem_range.mpr v)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at z
  exact z.trans (le_add_of_nonneg_right b)

#print axioms Ready.stable
#print axioms Thermodynamic.unique
#print axioms lattice_stable
#print axioms deficit_single

end YMCS.Five.Exterior.Counts
