import CountsUniform

/-!
# Uniform start at every sufficiently large fixed physical size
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
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1}
variable {N H J : ι → ℕ} {U : Ultrafilter ι} {σ V W : ℝ}
open Torus.Bridge.Chart (dim)
open Torus.Vacuum.Forest (count)

def Start (k : ℤ) (d : ℕ) (σ L : ℝ) :=
  0 < d ∧ 0 < σ ∧ ∃ P z ε, Replicas.Profile k P ∧ Accurate P d L ε z ∧
    0 ≤ ε ∧ ε ≤ 1/2 ∧ factor d*ε < exp (-(d:ℝ)*σ*L) / fee d^4

lemma Start.ready (h : Start k d σ L) (u : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L) :
    ∀ᶠ i in φ, Ready (beta 1 (G i).a) k d (N i) (σ*(G i).a) := by
  obtain ⟨v,g,P,z,ε,f,w,a,b,c⟩ := h
  have j : factor d*ε < 1 := c.trans_le
    ((div_le_self (exp_pos _).le (one_le_pow₀ (fee_one d))).trans
      (exp_le_one_iff.mpr (by have := w.1; rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))))
  filter_upwards [Stress.many u t w.1 2,w.uniform f u t v a b j,
    (budget_limit t d σ).eventually_const_le c] with i p r s
  exact ⟨(Stencil.beta_pos _).le,v,mul_pos g (G i).pos,p,
    fun x hx y hy => (r x hx y hy).trans s⟩

lemma slack (p : 0 < d) (g : 0 < σ) (q : d*σ < μ) (A : ℝ) :
    ∀ᶠ L : ℝ in atTop, A*exp (-μ*L) ≤ 1/2 ∧
      factor d*(A*exp (-μ*L)) < exp (-(d:ℝ)*σ*L) / fee d^4 := by
  have v : 0 < μ := lt_trans (by positivity) q
  filter_upwards [(Broad.decays v A).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (Broad.decays (sub_pos.mpr q) (factor d*A*fee d^4)).eventually
      (gt_mem_nhds zero_lt_one)] with L o w
  refine ⟨o,?_⟩
  rw [lt_div_iff₀ (pow_pos (fee_pos d) _)]
  rw [show -(μ-d*σ)*L = -μ*L - (-(d:ℝ)*σ*L) by ring,exp_sub,← mul_div_assoc,
    div_lt_iff₀ (exp_pos _),one_mul] at w
  linarith only [w]

#print axioms Start.ready
#print axioms slack

end YMCS.Five.Exterior.Counts
