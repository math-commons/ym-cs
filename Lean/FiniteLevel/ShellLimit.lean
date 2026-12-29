import ShellTrial
/-!
# The two limiting operations for the pair and its eight translates
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}

open XJ.Match.Compatible XJ.Match.Compatible.Separated
variable {T θ δ η : ℝ} {u v w Y Z : ℂ}

def expense (R δ C F ε : ℝ) :=
  ε + (price 8 R δ F + ε * variation R δ F) +
    (price 1 R δ F + ε * variation R δ F)^2 + C/F + ε

lemma expense_zero (h : 0 < δ) (R C : ℝ) :
    Tendsto (fun F => expense R δ C F 0) atTop (𝓝 0) := by
  simpa only [expense,id_eq,zero_mul,add_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] using
    ((price_zero h 8 R).add ((price_zero h 1 R).pow 2)).add (tendsto_id.const_div_atTop C)

lemma expense_small (e : expense R δ T F 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ expense R δ T F ε < η := by
  have c : Continuous (expense R δ T F) := by
    unfold expense
    fun_prop
  exact ((eventually_mem_nhdsWithin.and
    ((c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually (gt_mem_nhds e)))).exists

variable {ι : Type} {U : Filter ι} {D : ι → ℝ} {P Q : ι → ℂ}

def Controlled (U : Filter ι) (D : ι → ℝ) (P Q : ι → ℂ) (w : ℂ) :=
  ∃ l A B θ R δ K : ℝ, 2 ≤ l ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < δ ∧ 1 ≤ K ∧
    ∃ᶠ F : ℝ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in U, Trial (D x) l F A B θ R δ K ε (P x) (Q x) w

theorem Controlled.realized (c : Controlled U D P Q w) : Realized 8 U P Q := by
  obtain ⟨l,A,B,θ,R,δ,K,_,_,_,_,_,h,k,run⟩ := c
  refine ⟨R,δ,K,h,k,run.mono fun F z ε q => ?_⟩
  filter_upwards [z ε q] with i hi
  obtain ⟨t,v,a,b,e,_⟩ := hi
  exact ⟨t,v,a,b,e⟩

theorem Controlled.pair (c : Controlled U D P Q w) (d₀ : ∀ᶠ x in U, 0 < D x) :
    Tendsto P U (𝓝 w) := by
  obtain ⟨l,A,B,θ,R,δ,K,e,u,v,t,r,h,k,run⟩ := c
  rw [Metric.tendsto_nhds]
  intro η o
  obtain ⟨F,a,p,b,s⟩ := (run.and_eventually ((eventually_gt_atTop (0:ℝ)).and
    (((decay_zero h).eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
      ((expense_zero h R (comparisonCost A B θ)).eventually (gt_mem_nhds o))))).exists
  obtain ⟨ε,q,y⟩ := expense_small s
  filter_upwards [a ε q,d₀] with i j f
  rw [dist_eq_norm]
  exact (j.first f e p u v t r h b k q.le).trans_lt y

#print axioms expense_zero
#print axioms expense_small
#print axioms Controlled.realized
#print axioms Controlled.pair

end YMCS.Marked.FiniteLevel.MixedUV.Shell
