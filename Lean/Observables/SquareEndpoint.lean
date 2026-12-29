import SquarePrice
import SquareActual

/-!
# Keeping the endpoint rate for the common clover semigroup
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}

lemma close_decay (p : 0 < α) (h : ∀ μ, 0 < μ → μ < α → Decay l μ) :
    Decay l α := by
  intro x j
  have t : Tendsto id (𝓝[<] α) (𝓝 α) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply ge_of_tendsto (((t.const_mul (-(j:ℝ))).rexp.pow 2).mul_const (InfiniteBox.curvature l x 0))
  filter_upwards [t.eventually (lt_mem_nhds p),self_mem_nhdsWithin] with μ u v
  exact h μ u v x j

def Certified (l : ℕ) (α : ℝ) :=
  0 < α ∧ ThermalBound.Scalar l 1 ∧ Constructed l ∧ ClusterBound l α ∧
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : CommonTime.Flow E} {φ : StateWord → E},
      Theory l A φ → CommonTime.Gap A α ∧ UniqueVacuum A φ) ∧
  (Survives l ↔ ∃ x, Detected (boxVariance l x))

theorem SquareAt.certify (w : SquareAt (Stress.rect P) R α) (a : Stress.Regular P)
    (f : Replicas.Profile l P) : Certified l α := by
  have p := w.rate
  have d : Decay l α :=
    close_decay p (fun _ q j => trace_decay f (w.fast a.trace q j) one_pos q)
  have s : ThermalBound.Scalar l 1 :=
    ⟨_,_,1,_,f,one_pos,le_rfl,half_pos p,w.fast a.trace (half_pos p) (half_lt_self p)⟩
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  exact ⟨p,s,construct s,t.cluster_of_gap ((t.gap α p).mpr d) (t.unique s),
    fun {_} _ _ _ {_} {_} u => ⟨(u.gap α p).mpr d,u.unique s⟩,detected_covariance s⟩

lemma price_defect (P : Period → ℝ) (R : ℝ) :
    defect (Stress.rect (relative P 1)) R = 1 - purity (box P R) 2 2 := by
  have e : purity (box (relative P 1) R) 2 2 = purity (box P R) 2 2 := by
    rw [relative,shift_box,purity,purity,shifted,shifted]
    congr 1
    ring
  rw [← e]
  simp only [defect,loss,miss,purity,box,one_mul,Stress.rect]

def squareRate (R ε : ℝ) := log (32 / (441*ε)) / R

lemma square_rate_pos (c : 0 < R) (p : 0 < ε) (u : ε ≤ 1/14) : 0 < squareRate R ε :=
  div_pos (log_pos ((one_lt_div (by positivity)).mpr (by linarith only [u]))) c

theorem certify_purity (a : Candidate 1 l P) (c : 0 < R) (p : 0 < ε) (u : ε ≤ 1/14)
    (d : 1-ε ≤ purity (box P R) 2 2) : Certified l (squareRate R ε) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  refine SquareAt.certify (R:=R) ⟨c,square_rate_pos c p u,?_,?_⟩ b f
  · rw [price_defect]
    linarith only [u,d]
  rw [price_defect,squareRate,neg_mul,div_mul_cancel₀ _ c.ne',exp_neg,exp_log (by positivity)]
  rw [inv_div]
  linarith only [d]

#print axioms close_decay
#print axioms SquareAt.certify
#print axioms price_defect
#print axioms square_rate_pos
#print axioms certify_purity

end YMCS.Five.Exterior.Slab
