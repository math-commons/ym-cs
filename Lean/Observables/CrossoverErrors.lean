import CrossoverFit

/-!
# Both the pressure adjustment and the discarded modes vanish in the window
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

def adjust (l : ℕ) (w : Mesh 1) (s x y : ℕ) :=
  excessAt (beta 1 w.a) l s x y - Lattice.error (beta 1 w.a) l s x y

def sheet (l : ℕ) (w : Mesh 1) (s x y : ℕ) :=
  exp (excessAt (beta 1 w.a) l s x y)

lemma control (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (h : Holds φ L U T) (b : Holds φ L U X) (c : Holds φ L U Y) :
    ∀ᶠ i in φ,
      |adjust l (G i) (T i) (X i) (Y i)| ≤ U i/(L i:ℝ) * toll d (σ*(G i).a) (L i) ∧
      discarded (beta 1 (G i).a) l d (T i) (X i) (Y i) ∈
        Set.Icc (0:ℝ) (exp (-(σ*((G i).a*L i))) * (d+1:ℝ)) := by
  obtain ⟨_,v,z⟩ := p.adequate.exists
  filter_upwards [w.frame v z,w.fits v.pos,v.begins w.mesh,h,b,c] with i f u r g j k
  obtain ⟨J,q,e,a⟩ := f.reach
  have x : X i ∈ Set.Icc (L i) J := ⟨by have := j.1; omega,j.2.trans a⟩
  have y : Y i ∈ Set.Icc (L i) J := ⟨by have := k.1; omega,k.2.trans a⟩
  refine ⟨normalize q e g.2 x y,?_⟩
  rw [← mul_assoc]
  exact tail q r u g.1 x y

lemma vanish (w : Clover.Window φ G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (h : Fits φ L U T) (b : Fits φ L U X) (c : Fits φ L U Y) :
    Tendsto (fun i => adjust l (G i) (T i) (X i) (Y i)) φ (𝓝 0) ∧
    Tendsto (fun i => discarded (beta 1 (G i).a) l d (T i) (X i) (Y i)) φ (𝓝 0) := by
  obtain ⟨U',e,r,s,t⟩ := common w h b c
  have u := control e p r s t
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (price_zero e)
      (.of_forall fun _ => abs_nonneg _) (u.mono fun _ a => a.1)
  have v := (tendsto_exp_neg_atTop_nhds_zero.comp (w.lower.const_mul_atTop p.rate)).mul_const
    (d+1:ℝ)
  rw [zero_mul] at v
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v
    (u.mono fun _ a => a.2.1) (u.mono fun _ a => a.2.2)

#print axioms control
#print axioms vanish

end YMCS.Five.Exterior.Counts.Crossover
