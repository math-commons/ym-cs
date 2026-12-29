import TorusStressCommon

-- JoinPolynomial
section
/-! A homogeneous signed moment polynomial. Its derivative has no logarithms and no sector denominators. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {s t : ℝ} {z : ℂ}

abbrev Table (n : ℕ) := Finset (Fin n) → ℂ

def shiftProd (m : Table n) (J : Finset (Fin n)) :=
  ∏ i ∈ J, -m {i}

def shiftDrive (m b : Table n) (J : Finset (Fin n)) :=
  ∑ i ∈ J, shiftProd m (J.erase i) * (-b {i})

def packet (z : ℂ) (m : Table n) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, (m S * z^S.card) * shiftProd m (univ \ S)

def change (z : ℂ) (m b : Table n) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset,
    ((b S * z^S.card) * shiftProd m (univ \ S) +
      (m S * z^S.card) * shiftDrive m b (univ \ S))

lemma shift_deriv {M : ℝ → Table n} {b : Table n}
    (d : ∀ S, HasDerivAt (fun u => M u S) (b S) t) (J : Finset (Fin n)) :
    HasDerivAt (fun u => shiftProd (M u) J) (shiftDrive (M t) b J) t := by
  simpa only [smul_eq_mul,shiftProd,shiftDrive] using
    (HasDerivAt.fun_finsetProd (u:=J) (f:=fun i u => -M u {i}) (f':=fun i => -b {i})
      (fun i _ => (d {i}).neg))

theorem packet_deriv {M : ℝ → Table n} {b : Table n}
    (d : ∀ S, HasDerivAt (fun u => M u S) (b S) t) (z : ℂ) :
    HasDerivAt (fun u => packet z (M u)) (change z (M t) b) t := by
  unfold packet change
  exact HasDerivAt.fun_sum fun S _ =>
    ((d S).mul_const _).mul (shift_deriv d (univ \ S))

lemma packet_scale (z w : ℂ) (m : Table n) :
    packet (w*z) (fun S => w*m S) = w^(n+1)*packet z m := by
  rw [packet,packet,mul_sum]
  apply sum_congr rfl
  intro S _
  have e : n+1 = 1+S.card+(univ \ S).card := by
    have a := card_le_univ S
    rw [Fintype.card_fin] at a
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  simp only [shiftProd,← mul_neg,prod_mul_distrib,prod_const,mul_pow,e,pow_add,pow_one]
  ring

end YMCS.Marked.Assembly
end

end

-- JoinPath
section
/-! Join any two tables after multiplying each by the other total mass. The entire comparison stays at constant total mass. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {s t : ℝ} {z : ℂ}

def variation (A B : Table n) : Table n := fun S => A ∅ * B S - B ∅ * A S

def segment (A B : Table n) (t : ℝ) : Table n :=
  fun S => B ∅ * A S + (t:ℂ)*variation A B S

def drive (A B : Table n) (t : ℝ) :=
  change (A ∅ * B ∅) (segment A B t) (variation A B)

def increment (A B : Table n) := ∫ t in (0:ℝ)..1, drive A B t

lemma same_mass (A B : Table n) (t : ℝ) : segment A B t ∅ = A ∅ * B ∅ := by
  unfold segment variation
  ring

lemma segment_value (A B : Table n) (t : ℝ) (S : Finset (Fin n)) :
    HasDerivAt (fun u => segment A B u S) (variation A B S) t := by
  simpa only [segment,Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const (variation A B S)).const_add (B ∅ * A S))

lemma segment_drive (A B : Table n) (t : ℝ) :
    HasDerivAt (fun u => packet (A ∅ * B ∅) (segment A B u)) (drive A B t) t :=
  packet_deriv (M:=segment A B) (b:=variation A B) (segment_value A B t) _

lemma drive_cont (A B : Table n) : Continuous (drive A B) := by
  unfold drive change shiftDrive shiftProd segment
  fun_prop

theorem increment_eq (A B : Table n) :
    increment A B =
      A ∅ ^ (n+1) * packet (B ∅) B - B ∅ ^ (n+1) * packet (A ∅) A := by
  have x : segment A B 1 = fun S => A ∅ * B S := by
    funext S
    simp only [segment,variation,Complex.ofReal_one]
    ring
  have y : segment A B 0 = fun S => B ∅ * A S := by funext S; simp [segment]
  rw [increment,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => segment_drive A B t) ((drive_cont A B).intervalIntegrable _ _),
    x,y,packet_scale,mul_comm (A ∅) (B ∅),packet_scale]

end YMCS.Marked.Assembly
end

end

-- JoinMoments
section
/-! All subset moments are integrated with the same acceptance rule. Reassemble the signed integral before centering. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {X : Comparison.Test N}
variable {Y₀ : Fin n → Field N → ℂ} {S : Finset (Fin n)}

lemma density_int (k : ℤ) (q : Mesh 1) (h : Continuous F) :
    Integrable (initDensity q k F) (prior N) :=
  (((density_continuous _ _).mul h).div_const _).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma masked_int (k : ℤ) (β : ℝ) (X : Comparison.Test N) (h : Continuous F) :
    Integrable (fun U => density β k U * (F U * (X.w U:ℂ))) (prior N) := by
  have e : Integrable (fun U => density β k U * F U) (prior N) := ((density_continuous β k).mul h).integrable_of_hasCompactSupport
    (.of_compactSpace _)
  refine (test_integrable _ e X).congr (.of_forall fun U => ?_)
  simp only [Complex.real_smul]
  ring

lemma linear_read {ι : Type} (k : ℤ) (β : ℝ) (X : Comparison.Test N) (E : Finset ι)
    (A : ι → Field N → ℂ) (c : ι → ℂ) (h : ∀ i, Continuous (A i)) :
    weigh β k X (fun U => ∑ i ∈ E, A i U * c i) =
      ∑ i ∈ E, weigh β k X (A i) * c i := by
  have f (U : Field N) :
      density β k U * ((∑ i ∈ E, A i U * c i) * (X.w U:ℂ)) =
        ∑ i ∈ E, density β k U * (A i U * (X.w U:ℂ)) * c i := by
    rw [sum_mul,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [weigh,Torus.expectation,f]
  rw [integral_finsetSum _ (fun i _ => (masked_int k β X (h i)).mul_const (c i)),sum_div]
  exact sum_congr rfl fun i _ => by rw [integral_mul_const,div_mul_eq_mul_div]

def monomial (Y₀ : Fin n → Field N → ℂ) (S : Finset (Fin n)) (U : Field N) :=
  ∏ i ∈ S, Y₀ i U

def moments (β : ℝ) (k : ℤ) (X : Comparison.Test N) (Y₀ : Fin n → Field N → ℂ) :
    Table n := fun S => weigh β k X (monomial Y₀ S)

lemma empty_moment (β : ℝ) (k : ℤ) (X : Comparison.Test N) (Y₀ : Fin n → Field N → ℂ) :
    moments β k X Y₀ ∅ = weighedZ β k X := by
  unfold moments weighedZ
  congr 1

lemma one_moment (β : ℝ) (k : ℤ) (X : Comparison.Test N) (Y₀ : Fin n → Field N → ℂ)
    (i : Fin n) : moments β k X Y₀ {i} = weigh β k X (Y₀ i) := by
  unfold moments
  congr 1
  funext U
  simp [monomial]

lemma center_expand (β : ℝ) (k : ℤ) (X : Comparison.Test N)
    (h : ∀ i, Continuous (Y₀ i)) (c : Fin n → ℂ) :
    weigh β k X (fun U => ∏ i, (Y₀ i U - c i)) =
      ∑ S ∈ (univ : Finset (Fin n)).powerset,
        moments β k X Y₀ S * ∏ i ∈ univ \ S, -c i := by
  have u (S : Finset (Fin n)) : Continuous (monomial Y₀ S) :=
    continuous_finsetProd _ fun i _ => h i
  unfold moments
  rw [← show weigh β k X (fun U => ∑ S ∈ (univ : Finset (Fin n)).powerset,
        monomial Y₀ S U * ∏ i ∈ univ \ S, -c i) = _ from
    linear_read k β X _ (monomial Y₀) (fun S => ∏ i ∈ univ \ S, -c i) u]
  congr 1
  funext U
  simp only [sub_eq_add_neg,monomial,prod_add]

end YMCS.Marked.Assembly
end

end

-- JoinCenter
section
/-! Identify the division-free polynomial with the centered signed reading times one global mass power. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {X : Comparison.Test N}
variable {Y₀ : Fin n → Field N → ℂ} {S : Finset (Fin n)}

def centered (β : ℝ) (k : ℤ) (X : Comparison.Test N) (Y₀ : Fin n → Field N → ℂ) :=
  filteredLaw β k X (fun U => ∏ i, (Y₀ i U - filteredLaw β k X (Y₀ i)))

lemma packet_unit (β : ℝ) (k : ℤ) (X : Comparison.Test N)
    (h : ∀ i, Continuous (Y₀ i)) :
    packet 1 (fun S => moments β k X Y₀ S / weighedZ β k X) =
      centered β k X Y₀ := by
  rw [centered,filteredLaw,center_expand _ _ _ h,sum_div,packet]
  apply sum_congr rfl
  intro S _
  simp only [one_pow,mul_one,shiftProd,one_moment,filteredLaw,div_mul_eq_mul_div]

lemma packet_moments (h : ∀ i, Continuous (Y₀ i)) (a : weighedZ β k X ≠ 0) :
    packet (weighedZ β k X) (moments β k X Y₀) =
      weighedZ β k X ^ (n+1) * centered β k X Y₀ := by
  have g := packet_scale 1 (weighedZ β k X)
    (fun S => moments β k X Y₀ S / weighedZ β k X)
  simpa only [mul_one,mul_div_cancel₀ _ a,packet_unit β k X h] using g

end YMCS.Marked.Assembly
end

end

-- JoinOrigin
section
/-! Offsets may depend on the mesh and on the individual label. Neither matching offsets nor a bound on the offsets is needed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {X : Comparison.Test N}
variable {Y₀ : Fin n → Field N → ℂ} {S : Finset (Fin n)}

lemma weigh_translate (h : Continuous F) (β : ℝ) (k : ℤ) (X : Comparison.Test N) (b : ℂ) :
    weigh β k X (fun U => F U - b) = weigh β k X F - weighedZ β k X * b := by
  have g (U : Field N) : density β k U * ((F U - b)*(X.w U : ℂ)) =
      density β k U * (F U * (X.w U:ℂ)) -
        density β k U * ((1:ℂ) * (X.w U:ℂ)) * b := by ring
  simp only [weighedZ,weigh,Torus.expectation,g]
  rw [integral_sub (masked_int k β X h)
    ((masked_int k β X (F:=fun _ => 1) continuous_const).mul_const b),
    integral_mul_const,sub_div,div_mul_eq_mul_div]

lemma filtered_translate (h : Continuous F) (a : weighedZ β k X ≠ 0) (b : ℂ) :
    filteredLaw β k X (fun U => F U - b) = filteredLaw β k X F - b := by
  rw [filteredLaw,filteredLaw,weigh_translate h,sub_div,mul_div_cancel_left₀ _ a]

theorem translated (h : ∀ i, Continuous (Y₀ i)) (a : weighedZ β k X ≠ 0)
    (b : Fin n → ℂ) (w : ℂ) :
    centered β k X (fun i U => (Y₀ i U - b i)/w) = centered β k X Y₀ / w^n := by
  unfold centered
  rw [← filtered_div β k X _ (w^n)]
  congr 1
  funext U
  have e : w^n = ∏ _i : Fin n, w := by simp
  rw [e,← prod_div_distrib]
  exact prod_congr rfl fun i _ => by
    rw [filtered_div β k X _ w,filtered_translate (h i) a,← sub_div,sub_sub_sub_cancel_right]

end YMCS.Marked.Assembly
end

end

-- JoinClover
section
/-! Uncentered subset measurements of the original clovers produce the physical centered product on each mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {p : Fin n → Label} {w : Observation 1 n}

def mass (k : ℤ) (R : Selection) (q : Mesh 1) :=
  weighedZ (beta 1 q.a) k (R q)

def insertion (p : Fin n → Label) (w : Observation 1 n) (b : Fin n → ℂ)
    (i : Fin n) (U : Field w.grid.sides) :=
  (fieldAt w.node (beta 1 w.grid.a) p i U - b i)/(w.grid.a:ℂ)^3

def data (k : ℤ) (R : Selection) (p : Fin n → Label) (w : Observation 1 n) (b : Fin n → ℂ) :=
  moments (beta 1 w.grid.a) k (R w.grid) (insertion p w b)

lemma insert_cont (p : Fin n → Label) (w : Observation 1 n) (b : Fin n → ℂ) (i : Fin n) :
    Continuous (insertion p w b i) :=
  ((Y_continuous _ _ _).sub continuous_const).div_const _

lemma data_empty (k : ℤ) (R : Selection) (p : Fin n → Label) (w : Observation 1 n)
    (b : Fin n → ℂ) : data k R p w b ∅ = mass k R w.grid :=
  empty_moment _ _ _ _

theorem data_read (a : mass k R w.grid ≠ 0) (p : Fin n → Label) (b : Fin n → ℂ) :
    packet (mass k R w.grid) (data k R p w b) =
      mass k R w.grid ^ (n+1) * chosenWord k R p w := by
  unfold mass data
  rw [packet_moments (insert_cont p w b) a]
  have h (i : Fin n) : Continuous (fieldAt w.node (beta 1 w.grid.a) p i) :=
    Y_continuous _ _ _
  exact congrArg (_ * ·) ((translated h a b ((w.grid.a:ℂ)^3)).trans (by
    rw [← pow_mul]; rfl))

end YMCS.Marked.Assembly
end

end

-- JoinPair
section
/-! The signed integral of the full derivative is exactly a cross-multiplied two-mesh difference. The two meshes can have different numbers of sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {p : Fin n → Label} {w : Observation 1 n}

theorem signed_pair {v : Observation 1 n} (a : mass k R w.grid ≠ 0)
    (d : mass k P v.grid ≠ 0) (p : Fin n → Label) (b c : Fin n → ℂ) :
    increment (data k R p w b) (data k P p v c) =
      (mass k R w.grid * mass k P v.grid)^(n+1) *
      (chosenWord k P p v - chosenWord k R p w) := by
  rw [increment_eq,data_empty,data_empty,data_read d,data_read a,mul_pow]
  ring

theorem origin_independent {v : Observation 1 n} (a : mass k R w.grid ≠ 0)
    (d : mass k P v.grid ≠ 0) (p : Fin n → Label) (b c b' c' : Fin n → ℂ) :
    increment (data k R p w b) (data k P p v c) =
      increment (data k R p w b') (data k P p v c') := by
  rw [signed_pair a d,signed_pair a d]

abbrev Offsets (n : ℕ) := Observation 1 n → Fin n → ℂ

def productError (k : ℤ) (R : Selection) (p : Fin n → Label) (b : Offsets n)
    (w v : Observation 1 n) :=
  ‖increment (data k R p w (b w)) (data k R p v (b v))‖

def wordWeight (k : ℤ) (R : Selection) (w : Observation 1 n) :=
  ‖mass k R w.grid‖^(n+1)

lemma product_error {v : Observation 1 n} (a : mass k R w.grid ≠ 0)
    (d : mass k R v.grid ≠ 0) (p : Fin n → Label) (b : Offsets n) :
    productError k R p b w v =
      wordWeight k R w * wordWeight k R v * dist (chosenWord k R p w) (chosenWord k R p v) := by
  rw [productError,signed_pair a d,norm_mul,norm_pow,norm_mul,mul_pow,
    dist_comm,dist_eq_norm]
  rfl

end YMCS.Marked.Assembly
end

end

-- JoinDiagonal
section
/-! Pair the physical and reference readings before removing the complex phase. The same offset is allowed on both geometries at a given spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


def diagonal (k : ℤ) (R : Selection) (q : Mesh 1) (b : ℂ) :=
  weigh (beta 1 q.a) k (R q) (fun U => Y (beta 1 q.a) U 0 (diag 0) - b)

def jointMass (k : ℤ) (R P : Selection) (q : Mesh 1) :=
  mass k R q * mass k P (refGrid q)

def difference (k : ℤ) (R P : Selection) (q : Mesh 1) (b : ℂ) :=
  diagonal k R q b * mass k P (refGrid q) -
    diagonal k P (refGrid q) b * mass k R q

def firstPacket (k : ℤ) (R P : Selection) (q : Mesh 1) (b : ℂ) :=
  (difference k R P q b * conj (jointMass k R P q)).re / q.a^3

def firstWeight (k : ℤ) (R P : Selection) (q : Mesh 1) := ‖jointMass k R P q‖^2

lemma diagonal_read (a : mass k R q ≠ 0) (b : ℂ) :
    diagonal k R q b = (chosenTarget k R q (diag 0) 0 - b) * mass k R q := by
  rw [diagonal,weigh_translate (Y_continuous _ _ _),chosenTarget,filteredLaw,sub_mul]
  unfold mass at *
  rw [div_mul_cancel₀ _ a,mul_comm b]

lemma difference_read (a : mass k R q ≠ 0) (d : mass k P (refGrid q) ≠ 0) (b : ℂ) :
    difference k R P q b =
      (chosenTarget k R q (diag 0) 0 - chosenTarget k P (refGrid q) (diag 0) 0) *
        jointMass k R P q := by
  rw [difference,diagonal_read a,diagonal_read d,jointMass]
  ring

theorem first_read (a : mass k R q ≠ 0) (d : mass k P (refGrid q) ≠ 0) (b : ℂ) :
    firstPacket k R P q b = firstWeight k R P q * chosenFirst k R P q := by
  rw [firstPacket,difference_read a d,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Complex.sub_re,firstWeight,chosenFirst]
  ring

end YMCS.Marked.Assembly
end

end

-- JoinMeasure
section
/-! Endpoint comparison only needs the total accepted mass, which tends to one. No inverse is applied to any subset integral. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I J : Type} {l : Filter I} {f : Filter J}
variable {E : Type} [MetricSpace E]
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ} {A B : J → I}

def firstError (k : ℤ) (R P : Selection) (b : Mesh 1 → ℂ) (q v : Mesh 1) :=
  |firstWeight k R P q * firstPacket k R P v (b v) -
    firstWeight k R P v * firstPacket k R P q (b q)|

lemma first_error {v : Mesh 1} (a : mass k R q ≠ 0) (d : mass k P (refGrid q) ≠ 0)
    (c : mass k R v ≠ 0) (e : mass k P (refGrid v) ≠ 0) (b : Mesh 1 → ℂ) :
    firstError k R P b q v =
      firstWeight k R P q * firstWeight k R P v * dist (chosenFirst k R P q) (chosenFirst k R P v) := by
  have u (s : Mesh 1) : 0 ≤ firstWeight k R P s := sq_nonneg _
  rw [firstError,first_read a d,first_read c e,dist_comm,Real.dist_eq,
    ← abs_of_nonneg (mul_nonneg (u q) (u v)),← abs_mul]
  congr 1
  ring

structure Reads (l : Filter I) (F : I → E) (W : I → ℝ) (D : I → I → ℝ) : Prop where
  unit : Tendsto W l (𝓝 1)
  live : ∃ G : Set I, G ∈ l ∧ ∀ i ∈ G, ∀ j ∈ G, D i j = W i * W j * dist (F i) (F j)

lemma mass_limit (a : Reliable k R) (u : L ∈ sizes) :
    Tendsto (mass k R) (approach thermalNode L) (𝓝 1) := a.mass_limit u

lemma first_reads (a : Reliable k R) (d : Reliable k P) (e : L ∈ sizes) (b : Mesh 1 → ℂ) :
    Reads (approach thermalNode L) (chosenFirst k R P) (firstWeight k R P) (firstError k R P b) := by
  have r := mass_limit a e
  have v := (mass_limit d (L:=fun _ => 1) (fun _ => one_pos)).comp (ref_grid_limit L)
  have u := (r.mul v).norm.pow 2
  rw [mul_one,norm_one,one_pow] at u
  exact ⟨u,{q | mass k R q ≠ 0 ∧ mass k P (refGrid q) ≠ 0},
    (r.eventually_ne one_ne_zero).and (v.eventually_ne one_ne_zero),
    fun _ h _ j => first_error h.1 h.2 j.1 j.2 b⟩

lemma word_reads (a : Reliable k R) {X : Samples n} (e : X.1 ∈ sizes)
    (p : Fin n → Label) (b : Offsets n) :
    Reads (approach fieldNode X) (chosenWord k R p) (wordWeight k R) (productError k R p b) := by
  have r := (mass_limit a e).comp (grid_tends X)
  have u := r.norm.pow (n+1)
  rw [norm_one,one_pow] at u
  exact ⟨u,{w | mass k R w.grid ≠ 0},r.eventually_ne one_ne_zero,fun _ h _ j =>
    product_error h j p b⟩

end YMCS.Marked.Assembly
end

end

-- JoinRates
section
/-! The vanishing signed comparison is equivalent to agreement of the actual readings along any pair of mesh maps. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I J : Type} {l : Filter I} {f : Filter J}
variable {E : Type} [MetricSpace E]
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ} {A B : J → I}

lemma Reads.mono (r : Reads l F W D) {u : Filter I} (a : u ≤ l) :
    Reads u F W D := by
  obtain ⟨G,g,h⟩ := r.live
  exact ⟨r.unit.mono_left a,G,a g,h⟩

lemma Reads.compare (r : Reads l F W D) (a : Tendsto A f l) (b : Tendsto B f l) :
    Tendsto (fun i => D (A i) (B i)) f (𝓝 0) ↔
    Tendsto (fun i => dist (F (A i)) (F (B i))) f (𝓝 0) := by
  obtain ⟨G,g,h⟩ := r.live
  have s := (r.unit.comp a).mul (r.unit.comp b)
  rw [mul_one] at s
  constructor
  · intro w
    have v := w.div s one_ne_zero
    rw [zero_div] at v
    refine v.congr' ?_
    filter_upwards [a.eventually g,b.eventually g,s.eventually_ne one_ne_zero] with j m n p
    rw [Pi.div_apply,h _ m _ n]
    exact mul_div_cancel_left₀ _ p
  intro w
  have v := s.mul w
  rw [mul_zero] at v
  refine v.congr' ?_
  filter_upwards [a.eventually g,b.eventually g] with j m n
  exact (h _ m _ n).symm

lemma Reads.control (r : Reads l F W D) :
    ∃ G : Set I, G ∈ l ∧ ∀ i ∈ G, ∀ j ∈ G, dist (F i) (F j) ≤ 4*D i j := by
  obtain ⟨G,g,h⟩ := r.live
  refine ⟨G ∩ {i | 1/2 < W i},inter_mem g (r.unit.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))),?_⟩
  intro i u j v
  rw [h i u.1 j v.1,← mul_assoc]
  have m : (1:ℝ)/2 ≤ W i := u.2.le
  have n : (1:ℝ)/2 ≤ W j := v.2.le
  exact le_mul_of_one_le_left dist_nonneg (by nlinarith [mul_le_mul m n (by norm_num) (by linarith)])

end YMCS.Marked.Assembly
end

end

-- JoinDyadic
section
/-! All-pairs on one dyadic sequence and a comparison within a factor of two. These conditions are sharp, with no required power rate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I J : Type} {l : Filter I} {f : Filter J}
variable {E : Type} [MetricSpace E]
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ} {A B : J → I}
variable {Q : I → Mesh 1} {U : ℕ → I}

def test (l : Filter I) (Q : I → Mesh 1) (U : ℕ → I) (D : I → I → ℝ) :=
  Tendsto (fun ij : ℕ × ℕ => D (U ij.1) (U ij.2)) atTop (𝓝 0) ∧
    Tendsto (fun i => D i (U (ladderIndex (Q i)))) l (𝓝 0)

def rate (l : Filter I) (Q : I → Mesh 1) (U : ℕ → I) (D : I → I → ℝ) :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ i in l,
    D i (U (ladderIndex (Q i))) ≤ c (ladderIndex (Q i))

lemma Reads.test (r : Reads l F W D) (a : Tendsto U atTop l)
    (v : Tendsto Q l (approach thermalNode L)) :
    DyadicCheck l Q U F ↔ Assembly.test l Q U D := by
  have s : Tendsto (fun ij : ℕ × ℕ => U ij.1) atTop l := a.comp (show Tendsto Prod.fst (atTop : Filter (ℕ × ℕ)) atTop from
    tendsto_atTop.mpr fun m => (eventually_ge_atTop (m,m)).mono fun _ h => h.1)
  have t : Tendsto (fun ij : ℕ × ℕ => U ij.2) atTop l := a.comp (show Tendsto Prod.snd (atTop : Filter (ℕ × ℕ)) atTop from
    tendsto_atTop.mpr fun m => (eventually_ge_atTop (m,m)).mono fun _ h => h.2)
  have u : Tendsto (fun i => U (ladderIndex (Q i))) l l :=
    a.comp ((ladder_index_tends L).comp v)
  rw [DyadicCheck,cauchySeq_iff_tendsto_dist_atTop_0]
  exact and_congr (r.compare s t).symm (r.compare tendsto_id u).symm

lemma Reads.rate (r : Reads l F W D) (a : Tendsto U atTop l)
    (v : Tendsto Q l (approach thermalNode L))
    (j : Assembly.rate l Q U D) : DyadicRate l Q U F := by
  obtain ⟨G,g,h⟩ := r.control
  obtain ⟨c,b,m⟩ := j
  have u : Tendsto (fun i => U (ladderIndex (Q i))) l l :=
    a.comp ((ladder_index_tends L).comp v)
  refine ⟨_,b.mul_left 4,?_⟩
  filter_upwards [g,u.eventually g,m] with i p q e
  exact (h _ p _ q).trans (mul_le_mul_of_nonneg_left e (by norm_num))

end YMCS.Marked.Assembly
end

end

-- JoinTests
section
/-! The physical and reference histories are reassembled separately. Each spatial sample retains its original grid and node rounding. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

abbrev FirstOffsets := Mesh 1 → ℂ
abbrev WordOffsets := ∀ n : ℕ, (Fin n → Label) → Offsets n
variable {c : FirstOffsets} {b : WordOffsets}

def tests (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ) (R P : Selection)
    (c : FirstOffsets) (b : WordOffsets) :=
  (∀ L ∈ sizes, test (anchorFilter (CenteredNet δ) o θ L) id
    (rungGrid o θ L) (firstError k R P c)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    test (markFilter (CenteredNet δ) o θ X) Observation.grid
      (rungObs o θ X) (productError k R p (b n p)))

def rates (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ) (R P : Selection)
    (c : FirstOffsets) (b : WordOffsets) :=
  (∀ L ∈ sizes, rate (anchorFilter (CenteredNet δ) o θ L) id
    (rungGrid o θ L) (firstError k R P c)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    rate (markFilter (CenteredNet δ) o θ X) Observation.grid
      (rungObs o θ X) (productError k R p (b n p)))

lemma compare_tests (r : Reliable k R) (s : Reliable k P)
    (u : 1 < o.val) (a : 0 < θ) (v : θ < 1) :
    DyadicTests (CenteredNet δ) o θ k R P ↔ tests δ o θ k R P c b := by
  have y : ∀ q, ExactCount q → CenteredNet δ q := fun _ h => Or.inr h
  unfold DyadicTests tests
  apply and_congr
  · refine forall_congr' fun L => forall_congr' fun h => ?_
    have i := first_to_mesh (CenteredNet δ) o θ L
    exact ((first_reads r s h c).mono ((net_le _ _ _).trans inf_le_left)).test (rung_anchor y u a.le v h) i
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun p =>
    forall_congr' fun X => forall_congr' fun h => ?_
  exact ((word_reads (X:=X) r h.1 p (b n p)).mono
    ((net_le _ _ _).trans (stride_le _ _ _))).test
      (rung_sample (X:=X) y u a.le v h.1) (word_to_mesh _ _ _ _)

lemma compare_rates (r : Reliable k R) (s : Reliable k P)
    (u : 1 < o.val) (a : 0 < θ) (v : θ < 1) (w : rates δ o θ k R P c b) :
    SummableTests (CenteredNet δ) o θ k R P := by
  have y : ∀ q, ExactCount q → CenteredNet δ q := fun _ h => Or.inr h
  constructor
  · intro L h
    exact ((first_reads r s h c).mono ((net_le _ _ _).trans inf_le_left)).rate
      (rung_anchor y u a.le v h) (first_to_mesh _ _ _ _) (w.1 _ h)
  intro n m p X h
  exact ((word_reads (X:=X) r h.1 p (b n p)).mono
    ((net_le _ _ _).trans (stride_le _ _ _))).rate
      (rung_sample (X:=X) y u a.le v h.1) (word_to_mesh _ _ _ _) (w.2 n m p X h)

end YMCS.Marked.Assembly
end

end

-- JoinFixed
section
/-! The signed reassembly test is necessary and sufficient for the original fixed-torus target at every positive coupling and reference scale. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {c : FirstOffsets} {b : WordOffsets} {g r : ℝ}

theorem fixed_iff (k : ℤ) (d : 0 < δ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r) (c : FirstOffsets) (b : WordOffsets) :
    FixedTorusLimit g k r ↔ tests δ o θ k.natAbs
      (activeRoute o p o.val θ) (activeRoute 1 p o.val θ) c b := by
  rw [halving_criterion k d p u a v hg hr]
  exact compare_tests (Stress.active_reliable _ p u a o)
    (Stress.active_reliable _ p u a 1) u a v

theorem fixed_of_rates (k : ℤ) (d : 0 < δ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r)
    (w : rates δ o θ k.natAbs (activeRoute o p o.val θ) (activeRoute 1 p o.val θ) c b) :
    FixedTorusLimit g k r :=
  summable_suffices k d p u a v hg hr (compare_rates (Stress.active_reliable _ p u a o)
    (Stress.active_reliable _ p u a 1) u a v w)

end YMCS.Marked.Assembly
end

end

-- JoinFlags
section
/-! Resolve any finite family of tests into hits and misses on the same field. Tests may overlap and may have discontinuous weights. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {M : Shape} {C : Channel N M} {T : Field N → ℂ}
variable {ι : Type} [Fintype ι]

def pattern (X : ι → Comparison.Test N) (s : Finset ι) :=
  gate X s (univ \ s)

lemma pattern_sum (X : ι → Comparison.Test N) (U : Field N) :
    ∑ s : Finset ι, (pattern X s).w U = 1 := by
  have e : (univ : Finset ι).powerset = univ := by
    ext t
    simp
  have a := prod_add (fun i => (X i).w U) (fun i => 1 - (X i).w U) univ
  rw [e] at a
  have b : ∀ i, (X i).w U + (1 - (X i).w U) = 1 := by intro i; ring
  simp only [b,prod_const_one] at a
  exact a.symm

lemma masked_sum (t : Integrable T (prior N)) (X : ι → Comparison.Test N)
    (G : Comparison.Test N) :
    ∑ s : Finset ι, inspect T (pairTest (pattern X s) G) = inspect T G := by
  unfold inspect
  rw [← integral_finsetSum _ fun s _ => test_integrable _ t (pairTest (pattern X s) G)]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [pairTest,← sum_smul,← sum_mul,pattern_sum,one_mul]

structure Resolution (C : Channel N M) where
  outcome : Type
  [finite : Fintype outcome]
  pull : outcome → Comparison.Test M → Comparison.Test N
  total : ∀ {T : Field N → ℂ}, Integrable T (prior N) → ∀ G : Comparison.Test M,
    ∑ i, inspect T (pull i G) = inspect (C.send T) G

attribute [instance] Resolution.finite

def base (C : Channel N M) : Resolution C where
  outcome := Unit
  pull _ := returnTest C
  total := by
    intro F f G
    simpa only [Fintype.sum_unique] using (inspect_return C f G).symm

def Resolution.branch (B : Resolution C) (X : ι → Comparison.Test M) :
    Resolution C where
  outcome := Finset ι × B.outcome
  pull i G := B.pull i.2 (pairTest (pattern X i.1) G)
  total := by
    intro F f G
    rw [Fintype.sum_prod_type]
    simp_rw [B.total f]
    exact masked_sum (C.send_int f) X G

end YMCS.Marked.Assembly
end

end

-- JoinChains
section
/-! Insert a new flag family after every accepted block transformation, beginning with the input grid. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {M : Shape} {C : Channel N M} {T : Field N → ℂ}
variable {ι : Type} [Fintype ι]

def Resolution.next {A : Channel N (Cells.fine o M)} (B : Resolution A)
    (D : Cut o M) {s : ℝ} (p : 0 ≤ s) : Resolution (.step A D p) where
  outcome := B.outcome
  pull i G := B.pull i (Comparison.Test.back D p G)
  total := by
    intro F f G
    rw [B.total f]
    exact (Comparison.Test.adjoint D G p (A.send_int f)).symm

abbrev Flags := ∀ N : Shape, Site N → Comparison.Test N

def stages (X : Flags) {N : Shape} : {M : Shape} → (C : Channel N M) → Resolution C
  | _, .stay => (base Channel.stay).branch (X N)
  | M, .step A D p => ((stages X A).next D p).branch (X M)

def resolved (B : Resolution C) (F : Field N → ℂ) (i : B.outcome) :=
  inspect F (B.pull i (Comparison.Test.sure M))

theorem recover (B : Resolution C) (h : Integrable T (prior N)) :
    ∑ i, resolved B T i = ∫ V, C.send T V ∂prior M := by
  unfold resolved
  rw [B.total h]
  simp only [inspect,Comparison.Test.sure,one_smul]

theorem recover_weigh (q : Mesh 1) (k : ℤ) (B : Resolution C)
    {F : Field N → ℂ} (h : Continuous F) :
    ∑ i, resolved B (initDensity q k F) i = weigh (beta 1 q.a) k (finalTest C) F := by
  rw [recover B (density_int k q h),integrate_return C (density_int k q h),inspect_start]

end YMCS.Marked.Assembly
end

end

-- JoinRouting
section
/-! Matched and unmatched histories at arbitrary depths. Both the physical grid and the reference cube use their own original active channels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {p : Fin n → Label} {w : Observation 1 n}

structure Layout (R : Selection) where
  output : Mesh 1 → Shape
  channel : ∀ q : Mesh 1, Channel q.sides (output q)
  valid : ∀ q, finalTest (channel q) = R q
  book : ∀ q, Resolution (channel q)

def route (o : ℕ+) (p : 0 < τ) (j : ℕ) (θ : ℝ) (X : Mesh 1 → Flags) :
    Layout (activeRoute o p j θ) where
  output q := (routeFor o p (measuredCap o τ (gridDepth j θ)) q).output
  channel q := (routeFor o p (measuredCap o τ (gridDepth j θ)) q).chain
  valid _ := rfl
  book q := stages (X q) _

def total (B : Layout R) (k : ℤ) (q : Mesh 1) (F : Field q.sides → ℂ) :=
  ∑ i, resolved (B.book q) (initDensity q k F) i

theorem total_eq (B : Layout R) (k : ℤ) (q : Mesh 1)
    {F : Field q.sides → ℂ} (h : Continuous F) :
    total B k q F = weigh (beta 1 q.a) k (R q) F := by
  rw [total,recover_weigh q k _ h,B.valid]

def entries (B : Layout R) (k : ℤ) (p : Fin n → Label) (w : Observation 1 n)
    (b : Fin n → ℂ) : Table n :=
  fun S => total B k w.grid (monomial (insertion p w b) S)

theorem entries_eq (B : Layout R) (k : ℤ) (p : Fin n → Label)
    (w : Observation 1 n) (b : Fin n → ℂ) :
    entries B k p w b = data k R p w b := by
  funext S
  exact total_eq B k w.grid (continuous_finsetProd _ fun i _ => insert_cont p w b i)

def assembled (B : ℝ → Finset (Fin n) → Layout R) (k : ℤ) (p : Fin n → Label)
    (w : Observation 1 n) (b : Fin n → ℂ) (t : ℝ) : Table n :=
  fun S => entries (B t S) k p w b S

lemma assembled_eq (B : ℝ → Finset (Fin n) → Layout R) (k : ℤ) (p : Fin n → Label)
    (w : Observation 1 n) (b : Fin n → ℂ) (t : ℝ) :
    assembled B k p w b t = data k R p w b := by
  funext S
  exact congrFun (entries_eq _ _ _ _ _) S

end YMCS.Marked.Assembly
end

end

-- JoinMasked
section
/-! Differentiate only after summing the entire flag family. Changes of resolution require no continuity or differentiation of flags. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {p : Fin n → Label} {w : Observation 1 n}
abbrev Schedule (R : Selection) (n : ℕ) := ℝ → Finset (Fin n) → Layout R
variable {v : Observation 1 n}

def maskedPacket (A B : ℝ → Table n) (t : ℝ) :=
  packet (A t ∅ * B t ∅) (segment (A t) (B t) t)

def maskedDrive (A B : ℝ → Table n) (t : ℝ) := drive (A t) (B t) t

theorem masked_deriv (X : Schedule R n) (Y : Schedule P n) (k : ℤ)
    (p : Fin n → Label) (w v : Observation 1 n) (b c : Fin n → ℂ) (t : ℝ) :
    let A := assembled X k p w b
    let B := assembled Y k p v c
    HasDerivAt (maskedPacket A B) (maskedDrive A B t) t := by
  dsimp only
  have x : assembled X k p w b = fun _ => data k R p w b := funext (assembled_eq X k p w b)
  have y : assembled Y k p v c = fun _ => data k P p v c := funext (assembled_eq Y k p v c)
  rw [x,y]
  exact segment_drive (data k R p w b) (data k P p v c) t

def maskedError (X : Schedule R n) (Y : Schedule P n) (k : ℤ)
    (p : Fin n → Label) (b : Offsets n) (w v : Observation 1 n) :=
  ‖∫ t in (0:ℝ)..1, maskedDrive (assembled X k p w (b w))
    (assembled Y k p v (b v)) t‖

lemma masked_eq (X Y : Schedule R n) (k : ℤ) (p : Fin n → Label) (b : Offsets n) :
    maskedError X Y k p b = productError k R p b := by
  funext w v
  simp only [maskedError,maskedDrive,assembled_eq,productError,increment]

theorem masked_integral (X : Schedule R n) (Y : Schedule P n) (k : ℤ)
    (p : Fin n → Label) (w v : Observation 1 n) (b c : Fin n → ℂ)
    (a : mass k R w.grid ≠ 0) (d : mass k P v.grid ≠ 0) :
    (∫ t in (0:ℝ)..1, maskedDrive (assembled X k p w b) (assembled Y k p v c) t) =
      (mass k R w.grid * mass k P v.grid)^(n+1) *
        (chosenWord k P p v - chosenWord k R p w) := by
  simp only [maskedDrive,assembled_eq]
  exact signed_pair a d p b c

end YMCS.Marked.Assembly
end

end

-- JoinOrders
section
/-! Powers of the physical spacing and errors smaller than every power. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}

structure Shrinks (l : Filter I) (a : I → ℝ) : Prop where
  pos : ∀ i, 0 < a i
  small : Tendsto a l (𝓝 0)

def Tame (l : Filter I) (a : I → ℝ) (f : I → ℂ) :=
  ∃ m : ℕ, Tendsto (fun i => f i * (a i : ℂ)^m) l (𝓝 0)

def Fast (l : Filter I) (a : I → ℝ) (f : I → ℂ) :=
  ∀ m : ℕ, Tendsto (fun i => f i / (a i : ℂ)^m) l (𝓝 0)

structure Matched (l : Filter I) (a : I → ℝ) (f g : I → ℂ) : Prop where
  tame : Tame l a f
  other : Tame l a g
  close : Fast l a (fun i => f i - g i)

lemma Shrinks.cast (h : Shrinks l a) : Tendsto (fun i => (a i : ℂ)) l (𝓝 0) := by
  simpa using h.small.ofReal

lemma Shrinks.nz (h : Shrinks l a) (i : I) : (a i : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (h.pos i).ne'

lemma Tame.add (x : Tame l a f) (y : Tame l a g) (h : Shrinks l a) :
    Tame l a (fun i => f i + g i) := by
  obtain ⟨m,b⟩ := x
  obtain ⟨n,c⟩ := y
  refine ⟨m+n,?_⟩
  simpa only [pow_add,add_mul,← mul_assoc,zero_mul,zero_add,mul_right_comm (g _)] using
    (b.mul (h.cast.pow n)).add (c.mul (h.cast.pow m))

lemma Tame.neg (x : Tame l a f) : Tame l a (fun i => -f i) := by
  obtain ⟨m,b⟩ := x
  exact ⟨m,by simpa only [neg_mul,neg_zero] using b.neg⟩

lemma Tame.mul (x : Tame l a f) (y : Tame l a g) :
    Tame l a (fun i => f i * g i) := by
  obtain ⟨m,b⟩ := x
  obtain ⟨n,c⟩ := y
  refine ⟨m+n,?_⟩
  simp only [pow_add,mul_mul_mul_comm (f _) (g _)]
  simpa only [zero_mul] using b.mul c

lemma Fast.add (x : Fast l a f) (y : Fast l a g) :
    Fast l a (fun i => f i + g i) := by
  intro m
  simpa only [add_div,zero_add] using (x m).add (y m)

lemma Fast.neg (x : Fast l a f) : Fast l a (fun i => -f i) := by
  intro m
  simpa only [neg_div,neg_zero] using (x m).neg

lemma Fast.mul (x : Fast l a f) (y : Tame l a g) (h : Shrinks l a) :
    Fast l a (fun i => f i * g i) := by
  obtain ⟨n,c⟩ := y
  intro m
  have b := (x (m+n)).mul c
  rw [zero_mul] at b
  refine b.congr' (Eventually.of_forall fun i => ?_)
  have r := h.nz i
  dsimp
  rw [pow_add]
  field_simp

end YMCS.Marked.Assembly
end

end

-- JoinAlgebra
section
/-! Matched signed quantities are closed under polynomial evaluation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}

lemma Matched.refl (x : Tame l a f) : Matched l a f f := by
  refine ⟨x,x,fun m => ?_⟩
  simp
  exact tendsto_const_nhds

lemma Matched.const (h : Shrinks l a) (z : ℂ) : Matched l a (fun _ => z) (fun _ => z) := by
  apply Matched.refl
  exact ⟨1,by simpa using h.cast.const_mul z⟩

lemma Matched.add (x : Matched l a f g) (y : Matched l a u v) (h : Shrinks l a) :
    Matched l a (fun i => f i + u i) (fun i => g i + v i) := by
  refine ⟨x.tame.add y.tame h,x.other.add y.other h,?_⟩
  simpa only [add_sub_add_comm (f _) (u _)] using x.close.add y.close

lemma Matched.neg (x : Matched l a f g) : Matched l a (fun i => -f i) (fun i => -g i) := by
  refine ⟨x.tame.neg,x.other.neg,?_⟩
  have e : (fun i => -f i - -g i) = fun i => -(f i - g i) := by funext i; ring
  rw [e]
  exact x.close.neg

lemma Matched.sub (x : Matched l a f g) (y : Matched l a u v) (h : Shrinks l a) :
    Matched l a (fun i => f i - u i) (fun i => g i - v i) := by
  simpa only [sub_eq_add_neg] using x.add y.neg h

lemma Matched.mul (x : Matched l a f g) (y : Matched l a u v) (h : Shrinks l a) :
    Matched l a (fun i => f i * u i) (fun i => g i * v i) := by
  refine ⟨x.tame.mul y.tame,x.other.mul y.other,?_⟩
  have e : (fun i => f i * u i - g i * v i) =
      fun i => (f i - g i)*u i + (u i - v i)*g i := by funext i; ring
  rw [e]
  exact (x.close.mul y.tame h).add (y.close.mul x.other h)

lemma Matched.pow (x : Matched l a f g) (h : Shrinks l a) (m : ℕ) :
    Matched l a (fun i => f i ^ m) (fun i => g i ^ m) := by
  induction m with
  | zero => simpa only [pow_zero] using Matched.const h 1
  | succ m ih => simpa only [pow_succ] using ih.mul x h

variable {J : Type} {F G : I → J → ℂ}
lemma matched_sum (h : Shrinks l a) (s : Finset J)
    (e : ∀ j, Matched l a (fun i => F i j) (fun i => G i j)) :
    Matched l a (fun i => ∑ j ∈ s, F i j) (fun i => ∑ j ∈ s, G i j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using Matched.const h 0
  | @insert j s b ih => simpa only [sum_insert b] using (e j).add ih h

lemma matched_prod (h : Shrinks l a) (s : Finset J)
    (e : ∀ j, Matched l a (fun i => F i j) (fun i => G i j)) :
    Matched l a (fun i => ∏ j ∈ s, F i j) (fun i => ∏ j ∈ s, G i j) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using Matched.const h 1
  | @insert j s b ih => simpa only [prod_insert b] using (e j).mul ih h

end YMCS.Marked.Assembly
end

end

-- JoinTables
section
/-! Control the signed variation, including the terms from moving means. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {A B C D : I → Table n} {t : I → ℝ}

def Aligned (l : Filter I) (a : I → ℝ) (A B : I → Table n) :=
  ∀ S, Matched l a (fun i => A i S) (fun i => B i S)

lemma Aligned.prod (x : Aligned l a A B) (h : Shrinks l a) (J : Finset (Fin n)) :
    Matched l a (fun i => shiftProd (A i) J) (fun i => shiftProd (B i) J) := by
  unfold shiftProd
  apply matched_prod h
  intro j
  exact (x {j}).neg

lemma Aligned.shift (x : Aligned l a A B) (y : Aligned l a C D)
    (h : Shrinks l a) (J : Finset (Fin n)) :
    Matched l a (fun i => shiftDrive (A i) (C i) J)
      (fun i => shiftDrive (B i) (D i) J) := by
  unfold shiftDrive
  apply matched_sum h
  intro j
  exact (x.prod h _).mul (y {j}).neg h

lemma Aligned.change (x : Aligned l a A B) (y : Aligned l a C D)
    (z : Matched l a f g) (h : Shrinks l a) :
    Matched l a (fun i => change (f i) (A i) (C i))
      (fun i => change (g i) (B i) (D i)) := by
  unfold Assembly.change
  apply matched_sum h
  intro S
  exact (((y S).mul (z.pow h S.card) h).mul (x.prod h _) h).add
    (((x S).mul (z.pow h S.card) h).mul (x.shift y h _) h) h

lemma Aligned.varies (x : Aligned l a A B) (y : Aligned l a C D) (h : Shrinks l a) :
    Aligned l a (fun i => variation (A i) (C i)) (fun i => variation (B i) (D i)) :=
  fun S => ((x ∅).mul (y S) h).sub ((y ∅).mul (x S) h) h

theorem Aligned.drive (x : Aligned l a A B) (y : Aligned l a C D)
    (z : Tame l a (fun i => (t i : ℂ))) (h : Shrinks l a) :
    Matched l a (fun i => drive (A i) (C i) (t i))
      (fun i => drive (B i) (D i) (t i)) := by
  have d := x.varies y h
  have e : Aligned l a (fun i => segment (A i) (C i) (t i))
      (fun i => segment (B i) (D i) (t i)) := fun S =>
    ((y ∅).mul (x S) h).add ((Matched.refl z).mul (d S) h) h
  exact e.change d ((x ∅).mul (y ∅) h) h

lemma Aligned.packet (x : Aligned l a A B) (h : Shrinks l a) :
    Matched l a (fun i => packet (A i ∅) (A i)) (fun i => packet (B i ∅) (B i)) := by
  unfold Assembly.packet
  apply matched_sum h
  intro S
  exact ((x S).mul ((x ∅).pow h S.card) h).mul (x.prod h _) h

theorem Aligned.increment (x : Aligned l a A B) (y : Aligned l a C D) (h : Shrinks l a) :
    Matched l a (fun i => increment (A i) (C i)) (fun i => increment (B i) (D i)) := by
  simp only [increment_eq]
  exact (((x ∅).pow h (n+1)).mul (y.packet h) h).sub
    (((y ∅).pow h (n+1)).mul (x.packet h) h) h

end YMCS.Marked.Assembly
end

end

-- JoinRatios
section
/-! Comparisons use a common scale, with no convergence condition on the spacing ratio. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}

def Comparable (l : Filter I) (a d : I → ℝ) :=
  ∃ C : ℝ, ∀ᶠ i in l, a i / d i ≤ C ∧ d i / a i ≤ C

lemma bounded_factor (x : Tendsto f l (𝓝 0)) {C : ℝ} (u : ∀ᶠ i in l, ‖g i‖ ≤ C) :
    Tendsto (fun i => f i * g i) l (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun i => ‖f i‖ * C) l (𝓝 0) by
    simpa using x.norm.mul_const C)
  filter_upwards [u] with i b
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left b (norm_nonneg _)

lemma tame_bound (x : Shrinks l a) {C : ℝ} (u : ∀ᶠ i in l, ‖g i‖ ≤ C) : Tame l a g := by
  refine ⟨1,?_⟩
  simpa only [pow_one,mul_comm (g _)] using bounded_factor x.cast u

lemma ratio_bound (x : Shrinks l a) (y : Shrinks l d) {C : ℝ}
    (u : ∀ᶠ i in l, a i / d i ≤ C) (m : ℕ) :
    ∀ᶠ i in l, ‖((a i:ℂ) / (d i:ℂ))^m‖ ≤ C^m := by
  filter_upwards [u] with i b
  rw [norm_pow,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (x.pos i).le,
    Real.norm_of_nonneg (y.pos i).le]
  exact pow_le_pow_left₀ (div_nonneg (x.pos i).le (y.pos i).le) b _

lemma Tame.rebase (b : Tame l d f) (x : Shrinks l a) (y : Shrinks l d)
    (r : Comparable l a d) : Tame l a f := by
  obtain ⟨m,v⟩ := b
  obtain ⟨C,c⟩ := r
  refine ⟨m, (bounded_factor v (ratio_bound x y (c.mono fun _ h => h.1) m)).congr'
    (Eventually.of_forall fun i => ?_)⟩
  have := y.nz i
  dsimp
  rw [div_pow]
  field_simp

lemma Fast.rebase (b : Fast l d f) (x : Shrinks l a) (y : Shrinks l d)
    (r : Comparable l a d) : Fast l a f := by
  obtain ⟨C,c⟩ := r
  intro m
  refine (bounded_factor (b m) (ratio_bound y x (c.mono fun _ h => h.2) m)).congr'
    (Eventually.of_forall fun i => ?_)
  have hx := x.nz i
  have hy := y.nz i
  dsimp
  rw [div_pow]
  field_simp

lemma Aligned.rebase {A B : I → Table n} (b : Aligned l d A B) (x : Shrinks l a)
    (y : Shrinks l d) (r : Comparable l a d) : Aligned l a A B :=
  fun S => ⟨(b S).tame.rebase x y r,(b S).other.rebase x y r,(b S).close.rebase x y r⟩

end YMCS.Marked.Assembly
end

end

-- JoinSubsets
section
/-! Use a bounded translated box at each selected mark and one at all other sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {p : Fin n → Label} {w : Observation 1 n} {S : Finset (Fin n)}

def boxes (q : Mesh 1) (p : Fin n → Label) (S : Finset (Fin n)) (i : Fin n) :=
  if i ∈ S then basis q.sides (beta 1 q.a) p i else fun _ => (1:ℂ)

lemma boxes_bound (h : Wide q.sides) (p : Fin n → Label) (S : Finset (Fin n)) (i : Fin n) :
    Box 7 (boxes q p S i) := by
  unfold boxes
  split
  · exact palm_box h (beta_pos q) (p i)
  · exact unit_box _

def unscaled (p : Fin n → Label) (S : Finset (Fin n)) (w : Observation 1 n) :=
  scatter w.node (boxes w.grid p S)

def scale (a : ℝ) := 4/(a:ℂ)^4

lemma subset_value (p : Fin n → Label) (S : Finset (Fin n)) (w : Observation 1 n)
    (U : Field w.grid.sides) :
    monomial (insertion p w 0) S U = unscaled p S w U * scale w.grid.a ^ S.card := by
  have h : unscaled p S w U =
      ∏ i ∈ S, fieldAt w.node (beta 1 w.grid.a) p i U / ((beta 1 w.grid.a):ℂ) := by
    unfold unscaled scatter
    rw [← Finset.prod_ite_mem_eq S]
    apply prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [boxes,if_pos hi,at_mark]
    · simp only [boxes,if_neg hi]
  rw [h,← prod_const,← prod_mul_distrib,monomial]
  refine prod_congr rfl fun i _ => ?_
  have b : (w.grid.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr w.grid.pos.ne'
  simp only [insertion,Pi.zero_apply,sub_zero,scale,beta,mul_one,Complex.ofReal_div,
    Complex.ofReal_ofNat]
  field_simp

def raw (k : ℤ) (R : Selection) (p : Fin n → Label) (S : Finset (Fin n))
    (w : Observation 1 n) :=
  weigh (beta 1 w.grid.a) k (R w.grid) (unscaled p S w)

def totalRaw (k : ℤ) (p : Fin n → Label) (S : Finset (Fin n)) (w : Observation 1 n) :=
  Torus.expectation (beta 1 w.grid.a) k (unscaled p S w)

theorem data_scale (k : ℤ) (R : Selection) (p : Fin n → Label) (w : Observation 1 n)
    (S : Finset (Fin n)) :
    data k R p w 0 S = raw k R p S w * scale w.grid.a ^ S.card := by
  have e (U : Field w.grid.sides) : density (beta 1 w.grid.a) k U *
      (monomial (insertion p w 0) S U * ((R w.grid).w U:ℂ)) =
      density (beta 1 w.grid.a) k U * (unscaled p S w U * ((R w.grid).w U:ℂ)) *
        scale w.grid.a ^ S.card := by rw [subset_value]; ring
  simp only [data,moments,raw,weigh,Torus.expectation,e,integral_mul_const,div_mul_eq_mul_div]

end YMCS.Marked.Assembly
end

end

-- JoinLoss
section
/-! Discarded histories are negligible at every order, with arbitrary moving nodes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {w v : I → Observation 1 n} {p : Fin n → Label}

def widthOf (w : I → Observation 1 n) := fun i => (w i).grid.a

def Refines (l : Filter I) (w : I → Observation 1 n) (L : Period) :=
  Tendsto (fun i => (w i).grid) l (approach thermalNode L)

lemma Refines.shrinks (b : Refines l w L) : Shrinks l (widthOf w) :=
  ⟨fun i => (w i).grid.pos,(spacing L).comp b⟩

theorem raw_loss (r : Reliable k R) (h : L ∈ sizes) (b : Refines l w L)
    (p : Fin n → Label) (S : Finset (Fin n)) :
    Fast l (widthOf w) (fun i => totalRaw k p S (w i) - raw k R p S (w i)) := by
  intro m
  apply squeeze_zero_norm' _ b.shrinks.small
  filter_upwards [Tendsto.eventually b (r L h n m),
    Tendsto.eventually b (wide_eventually h)] with i e y
  have u := boxes_bound y p S
  have z := weigh_split (beta 1 (w i).grid.a) k (R (w i).grid)
    (F:=unscaled p S (w i)) (scatter_meas (fun j => (u j).meas))
      (scatter_small (fun j => (u j).small))
  have a := (w i).grid.pos
  rw [totalRaw,raw,z,norm_div,norm_pow,Complex.norm_real,widthOf,Real.norm_of_nonneg a.le,
    div_le_iff₀ (pow_pos a _),← pow_succ']
  exact e (w i).node _ u

lemma tame_raw (r : Reliable k R) (h : L ∈ sizes) (hn : 0 < n) (b : Refines l w L)
    (p : Fin n → Label) (S : Finset (Fin n)) :
    Tame l (widthOf w) (fun i => totalRaw k p S (w i)) := by
  obtain ⟨C,_,c⟩ := r.ready h hn
  apply tame_bound b.shrinks (C:=C)
  filter_upwards [Tendsto.eventually b (c 0),
    Tendsto.eventually b (wide_eventually h)] with i e y
  exact (e (w i).node).raw _ (boxes_bound y p S)

lemma tame_scale (x : Shrinks l a) : Tame l a (fun i => scale (a i)) := by
  refine ⟨5,?_⟩
  have e : Tendsto (fun i => 4 * (a i : ℂ)) l (𝓝 0) := by simpa using x.cast.const_mul 4
  refine e.congr' (Eventually.of_forall fun i => ?_)
  have := x.nz i
  dsimp only [scale]
  field_simp

end YMCS.Marked.Assembly
end

end

-- JoinReliable
section
/-! Any two reliable acceptance rules agree to every order in the complete table. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {w v : I → Observation 1 n} {p : Fin n → Label}

def keepAll : Selection := fun q => Comparison.Test.sure q.sides

lemma reliable_all (k : ℤ) : Reliable k keepAll := by
  intro L _ n j
  refine Eventually.of_forall fun q x A _ => ?_
  simp only [keepAll,weigh,Torus.expectation,Comparison.Test.sure,Comparison.Test.rest,
    sub_self,Complex.ofReal_zero,mul_zero,integral_zero,zero_div,norm_zero]
  exact pow_nonneg q.pos.le _

lemma Fast.tame (u : Fast l a f) : Tame l a f :=
  ⟨0,by simpa only [pow_zero,mul_one,div_one] using u 0⟩

lemma tame_kept (r : Reliable k R) (h : L ∈ sizes) (hn : 0 < n) (b : Refines l w L)
    (p : Fin n → Label) (S : Finset (Fin n)) :
    Tame l (widthOf w) (fun i => raw k R p S (w i)) := by
  simpa only [← sub_eq_add_neg,sub_sub_cancel] using (tame_raw r h hn b p S).add
    (raw_loss r h b p S).tame.neg b.shrinks

theorem data_aligned (r : Reliable k R) (s : Reliable k P) (h : L ∈ sizes)
    (hn : 0 < n) (b : Refines l w L) (p : Fin n → Label) :
    Aligned l (widthOf w) (fun i => data k R p (w i) 0)
      (fun i => data k P p (w i) 0) := by
  intro S
  have z : Matched l (widthOf w) (fun i => raw k R p S (w i))
      (fun i => raw k P p S (w i)) := by
    refine ⟨tame_kept r h hn b p S,tame_kept s h hn b p S,?_⟩
    simpa only [← sub_eq_add_neg,sub_sub_sub_cancel_left] using
      (raw_loss s h b p S).add (raw_loss r h b p S).neg
  simp only [data_scale]
  exact z.mul ((Matched.refl (tame_scale b.shrinks)).pow b.shrinks S.card) b.shrinks

end YMCS.Marked.Assembly
end

end

-- JoinUniform
section
/-! Changing the retained law has a uniformly negligible effect along the entire segment. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {w v : I → Observation 1 n} {p : Fin n → Label}
variable {R' P' : Selection} {K : Period}

def flow (k : ℤ) (R P : Selection) (p : Fin n → Label) (w v : Observation 1 n) (t : ℝ) :=
  drive (data k R p w 0) (data k P p v 0) t

def gap (k : ℤ) (R P : Selection) (p : Fin n → Label) (w v : Observation 1 n) :=
  increment (data k R p w 0) (data k P p v 0)

theorem gap_small (r : Reliable k R) (s : Reliable k P) (r' : Reliable k R')
    (s' : Reliable k P') (h : L ∈ sizes) (j : K ∈ sizes) (hn : 0 < n)
    (x : Refines l w L) (y : Refines l v K) (c : Comparable l (widthOf w) (widthOf v))
    (p : Fin n → Label) :
    Fast l (widthOf w) (fun i => gap k R P p (w i) (v i) - gap k R' P' p (w i) (v i)) :=
  ((data_aligned r r' h hn x p).increment
    ((data_aligned s s' j hn y p).rebase x.shrinks y.shrinks c) x.shrinks).close

theorem flow_small (r : Reliable k R) (s : Reliable k P) (r' : Reliable k R')
    (s' : Reliable k P') (h : L ∈ sizes) (j : K ∈ sizes) (hn : 0 < n)
    (x : Refines l w L) (y : Refines l v K) (c : Comparable l (widthOf w) (widthOf v))
    (p : Fin n → Label) (t : I → ℝ) (u : ∀ᶠ i in l, t i ∈ Set.Icc (0:ℝ) 1) :
    Fast l (widthOf w) (fun i => flow k R P p (w i) (v i) (t i) -
      flow k R' P' p (w i) (v i) (t i)) := by
  have b : Tame l (widthOf w) (fun i => (t i : ℂ)) := by
    apply tame_bound x.shrinks (C:=1)
    filter_upwards [u] with i a
    rw [Complex.norm_real,Real.norm_of_nonneg a.1]
    exact a.2
  exact ((data_aligned r r' h hn x p).drive
    ((data_aligned s s' j hn y p).rebase x.shrinks y.shrinks c) b x.shrinks).close

theorem uniform_flow (r : Reliable k R) (s : Reliable k P) (r' : Reliable k R')
    (s' : Reliable k P') (h : L ∈ sizes) (j : K ∈ sizes) (hn : 0 < n)
    (x : Refines l w L) (y : Refines l v K) (c : Comparable l (widthOf w) (widthOf v))
    (p : Fin n → Label) (m : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in l, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖flow k R P p (w i) (v i) t -
      flow k R' P' p (w i) (v i) t‖ < ε * (widthOf w i)^m := by
  let f := l ×ˢ principal (Set.Icc (0:ℝ) 1)
  have b : Tendsto Prod.fst f l := tendsto_fst
  have d : Comparable f (widthOf (w ∘ Prod.fst)) (widthOf (v ∘ Prod.fst)) := by
    obtain ⟨C,a⟩ := c
    exact ⟨C,b.eventually a⟩
  unfold Refines at x y
  have xx := x.comp b
  have yy := y.comp b
  have z := flow_small r s r' s' h j hn (w:=w ∘ Prod.fst) (v:=v ∘ Prod.fst)
    xx yy d p Prod.snd
    (tendsto_snd.eventually (eventually_principal.mpr fun _ ht => ht)) m
  obtain ⟨E,u,F,a,t⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp z ε e)
  filter_upwards [u] with i o t₀ g
  have q := t o (show F t₀ from (eventually_principal.mp a) t₀ g)
  simp only [Function.comp_apply,widthOf,dist_zero_right,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg (w i).grid.pos.le] at q
  exact (div_lt_iff₀ (pow_pos (w i).grid.pos _)).mp q

end YMCS.Marked.Assembly
end

end

-- JoinNext
section
/-! The next dyadic mesh really has comparable spacing, even along non-exact refinements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {w v : I → Observation 1 n} {p : Fin n → Label}

lemma next_spacing (q : Mesh 1) (h : 1/2 < q.a * q.ref.val) (u : q.a * q.ref.val < 2) :
    q.a / (ladderUnit (ladderIndex q)).a ≤ 4 ∧
    (ladderUnit (ladderIndex q)).a / q.a ≤ 4 := by
  have e : (q.ref.val : ℝ) < ladderCount (ladderIndex q) := by
    exact_mod_cast (ladder_index q).1
  have r : (ladderCount (ladderIndex q) : ℝ) ≤ 2*q.ref.val := by
    exact_mod_cast (ladder_index q).2
  have b := q.pos
  have c : 0 < (ladderCount (ladderIndex q):ℝ) := lt_trans (by positivity) e
  simp only [ladderUnit,div_inv_eq_mul,div_le_iff₀ b,inv_le_iff_one_le_mul₀ c]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left r b.le]
  · nlinarith [mul_lt_mul_of_pos_left e b]

def nextObs (o : ℕ+) (θ : ℝ) (X : Samples n) (w : Observation 1 n) :=
  rungObs o θ X (ladderIndex w.grid)

lemma comparable_next (b : Refines l w L) (o : ℕ+) (θ : ℝ) (X : Samples n) :
    Comparable l (widthOf w) (widthOf (fun i => nextObs o θ X (w i))) := by
  have z := old_length (r:=fun i => (w i).grid) b
  refine ⟨4,?_⟩
  filter_upwards [z.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    z.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i a d
  exact next_spacing (w i).grid a d

lemma refines_next (b : Refines l w L) (m₀ : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    {X : Samples n} (h : X.1 ∈ sizes) :
    Refines l (fun i => nextObs o θ X (w i)) X.1 :=
  (rung_grid_limit m₀ a v h).comp ((ladder_index_tends L).comp b)

end YMCS.Marked.Assembly
end

end

-- JoinActive
section
/-! Uniform estimate for the masked derivative along the actual next-rung comparison. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


def resolvedFlow (A B : Schedule R n) (k : ℤ) (p : Fin n → Label)
    (w v : Observation 1 n) (t : ℝ) :=
  maskedDrive (assembled A k p w 0) (assembled B k p v 0) t

lemma flow_eq (A B : Schedule R n) (k : ℤ) (p : Fin n → Label)
    (w v : Observation 1 n) (t : ℝ) :
    resolvedFlow A B k p w v t = flow k R R p w v t := by
  simp only [resolvedFlow,maskedDrive,assembled_eq,flow]

theorem route_stability (k : ℤ) (d : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hn : 0 < n) {X : Samples n} (h : X.1 ∈ sizes)
    (p : Fin n → Label) (m : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ w in approach fieldNode X, ∀ A B : Schedule (activeRoute o d o.val θ) n,
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        ‖resolvedFlow A B k p w (nextObs o θ X w) t -
          flow k keepAll keepAll p w (nextObs o θ X w) t‖ < ε * w.grid.a^m := by
  have b : Refines (approach fieldNode X) id X.1 := grid_tends X
  have r := Stress.active_reliable k d u a o
  have s := reliable_all k
  have w := uniform_flow r r s s h h hn b (refines_next b u a.le v h)
    (comparable_next b o θ X) p m e
  filter_upwards [w] with i f A B t g
  rw [flow_eq]
  exact f t g

theorem gap_stability (k : ℤ) (d : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hn : 0 < n) {X : Samples n} (h : X.1 ∈ sizes)
    (p : Fin n → Label) :
    Fast (approach fieldNode X) (fun w => w.grid.a)
      (fun w => gap k (activeRoute o d o.val θ) (activeRoute o d o.val θ) p w (nextObs o θ X w)
        - gap k keepAll keepAll p w (nextObs o θ X w)) := by
  have b : Refines (approach fieldNode X) id X.1 := grid_tends X
  have r := Stress.active_reliable k d u a o
  exact gap_small r r (reliable_all k) (reliable_all k) h h hn b (refines_next b u a.le v h)
    (comparable_next b o θ X) p

end YMCS.Marked.Assembly
end

end

-- JoinReal
section
/-! Conjugation and real projection preserve agreement to all orders. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}

lemma Tame.star (x : Tame l a f) : Tame l a (fun i => conj (f i)) := by
  obtain ⟨m,b⟩ := x
  refine ⟨m,?_⟩
  simpa only [Function.comp_def,map_mul,map_pow,Complex.conj_ofReal,map_zero] using
    (Complex.continuous_conj.tendsto (0:ℂ)).comp b

lemma Matched.star (x : Matched l a f g) :
    Matched l a (fun i => conj (f i)) (fun i => conj (g i)) := by
  refine ⟨x.tame.star,x.other.star,fun m => ?_⟩
  simpa only [Function.comp_def,map_div₀,map_sub,map_pow,Complex.conj_ofReal,map_zero] using
    (Complex.continuous_conj.tendsto (0:ℂ)).comp (x.close m)

lemma Matched.real (x : Matched l a f g) (h : Shrinks l a) :
    Matched l a (fun i => ((f i).re:ℂ)) (fun i => ((g i).re:ℂ)) := by
  have e (z : ℂ) : (z.re:ℂ) = (z + conj z)*(1/2) := by
    rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
    ring
  simp only [e]
  exact (x.add x.star h).mul (Matched.const h _) h

lemma Matched.normSq (x : Matched l a f g) (h : Shrinks l a) :
    Matched l a (fun i => ((‖f i‖^2:ℝ):ℂ)) (fun i => ((‖g i‖^2:ℝ):ℂ)) := by
  simpa only [Complex.mul_conj,Complex.normSq_eq_norm_sq] using x.mul x.star h

end YMCS.Marked.Assembly
end

end

-- JoinPoint
section
/-! Read the actual reference-subtracted observable from two order-one tables. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


def point (q : Mesh 1) : Observation 1 1 := ⟨q,fun _ => 0,fun _ _ => 0⟩

def pointData (k : ℤ) (R : Selection) (q : Mesh 1) :=
  data k R (fun _ => diag 0) (point q) 0

lemma point_zero (k : ℤ) (R : Selection) (q : Mesh 1) :
    pointData k R q ∅ = mass k R q := data_empty k R (fun _ => diag 0) (point q) 0

lemma point_one (k : ℤ) (R : Selection) (q : Mesh 1) :
    pointData k R q {0} = diagonal k R q 0 / (q.a:ℂ)^3 := by
  rw [pointData,data,one_moment]
  simp only [diagonal,insertion,Pi.zero_apply,point,fieldAt,weigh,div_mul_eq_mul_div,expect_div]

def jointValue (k : ℤ) (R P : Selection) (q : Mesh 1) :=
  (pointData k R q {0} * mass k P (refGrid q) -
    pointData k P (refGrid q) {0} * mass k R q) * conj (jointMass k R P q)

lemma joint_re (k : ℤ) (R P : Selection) (q : Mesh 1) :
    (jointValue k R P q).re = firstPacket k R P q 0 := by
  have h : (refGrid q).a = q.a := rfl
  rw [jointValue,point_one,point_one,h,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← sub_div,div_mul_eq_mul_div,← Complex.ofReal_pow,Complex.div_ofReal_re]
  rfl

end YMCS.Marked.Assembly
end

end

-- JoinReference
section
/-! Switching acceptance rules also preserves the real reference subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {R' P' : Selection} {Q V : I → Mesh 1}

lemma point_alignment (r : Reliable k R) (s : Reliable k R') (h : L ∈ sizes)
    (b : Tendsto Q l (approach thermalNode L)) :
    Aligned l (fun i => (Q i).a) (fun i => pointData k R (Q i))
      (fun i => pointData k R' (Q i)) :=
  data_aligned (w:=point ∘ Q) r s h one_pos b (fun _ => diag 0)

lemma pair_matched (r : Reliable k R) (s : Reliable k P) (r' : Reliable k R')
    (s' : Reliable k P') (h : L ∈ sizes) (b : Tendsto Q l (approach thermalNode L)) :
    Matched l (fun i => (Q i).a) (fun i => (firstWeight k R P (Q i):ℂ))
      (fun i => (firstWeight k R' P' (Q i):ℂ)) ∧
    Matched l (fun i => (Q i).a) (fun i => (firstPacket k R P (Q i) 0:ℂ))
      (fun i => (firstPacket k R' P' (Q i) 0:ℂ)) := by
  have x := point_alignment r r' h b
  have y := point_alignment s s' (L:=fun _ => 1) (fun _ => one_pos)
    ((ref_grid_limit L).comp b)
  have u := x ∅
  have v := y ∅
  simp only [point_zero] at u v
  have j : Shrinks l (fun i => (Q i).a) := ⟨fun i => (Q i).pos,(spacing L).comp b⟩
  have z := u.mul v j
  refine ⟨z.normSq j,?_⟩
  simp only [← joint_re]
  exact ((((x {0}).mul v j).sub ((y {0}).mul u j) j).mul z.star j).real j

def firstGap (k : ℤ) (R P : Selection) (q v : Mesh 1) :=
  firstWeight k R P q * firstPacket k R P v 0 - firstWeight k R P v * firstPacket k R P q 0

lemma Matched.rebase (b : Matched l d f g) (x : Shrinks l a) (y : Shrinks l d)
    (r : Comparable l a d) : Matched l a f g :=
  ⟨b.tame.rebase x y r,b.other.rebase x y r,b.close.rebase x y r⟩

theorem first_small (r : Reliable k R) (s : Reliable k P) (r' : Reliable k R')
    (s' : Reliable k P') (h : L ∈ sizes) (x : Tendsto Q l (approach thermalNode L))
    (y : Tendsto V l (approach thermalNode L))
    (c : Comparable l (fun i => (Q i).a) (fun i => (V i).a)) :
    Fast l (fun i => (Q i).a) (fun i => (firstGap k R P (Q i) (V i):ℂ) -
      (firstGap k R' P' (Q i) (V i):ℂ)) := by
  have j : Shrinks l (fun i => (Q i).a) := ⟨fun i => (Q i).pos,(spacing L).comp x⟩
  have m : Shrinks l (fun i => (V i).a) := ⟨fun i => (V i).pos,(spacing L).comp y⟩
  obtain ⟨A,B⟩ := pair_matched r s r' s' h x
  obtain ⟨C,D⟩ := pair_matched r s r' s' h y
  simp only [firstGap,Complex.ofReal_sub,Complex.ofReal_mul]
  exact ((A.mul (D.rebase j m c) j).sub ((C.rebase j m c).mul B j) j).close

end YMCS.Marked.Assembly
end

end

-- JoinTransfer
section
/-! An explicit summable allowance absorbs changes of accepted history. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {a d : I → ℝ} {f g u v : I → ℂ}
variable {R' P' : Selection} {Q V : I → Mesh 1}

def allowance (m : ℕ) := 4 * (ladderUnit m).a

lemma allowance_sum : Summable allowance := by
  unfold allowance
  simpa only [Real.rpow_one] using rung_series 4 (γ:=1) one_pos

lemma allowance_bound (x : Tendsto Q l (approach thermalNode L)) :
    ∀ᶠ i in l, (Q i).a ≤ allowance (ladderIndex (Q i)) := by
  have z := old_length x
  filter_upwards [z.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    z.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i b c
  exact (div_le_iff₀ (ladderUnit _).pos).mp (next_spacing (Q i) b c).1

lemma Fast.cost (x : Tendsto Q l (approach thermalNode L))
    (s : Fast l (fun i => (Q i).a) (fun i => f i - g i)) :
    ∀ᶠ i in l, ‖f i‖ ≤ ‖g i‖ + allowance (ladderIndex (Q i)) := by
  filter_upwards [allowance_bound x,Metric.tendsto_nhds.mp (s 1) 1 one_pos] with i a b
  rw [dist_zero_right,norm_div,pow_one,Complex.norm_real,Real.norm_of_nonneg (Q i).pos.le,
    div_lt_one (Q i).pos] at b
  exact sub_le_iff_le_add'.mp ((norm_sub_norm_le _ _).trans (b.le.trans a))

lemma transfer {U : ℕ → I} {D E : I → I → ℝ}
    (s : ∀ᶠ i in l, D i (U (ladderIndex (Q i))) ≤ E i (U (ladderIndex (Q i))) +
      allowance (ladderIndex (Q i))) (a : rate l Q U E) : rate l Q U D := by
  obtain ⟨c,b,y⟩ := a
  refine ⟨_,b.add allowance_sum,?_⟩
  filter_upwards [s,y] with i d e
  exact d.trans (add_le_add_left e _)

end YMCS.Marked.Assembly
end

end

-- JoinRatesIff
section
/-! Equivalence of summable comparisons for all reliable routes, including no cuts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {R' P' : Selection}

theorem switch_rates (r : Reliable k R) (s : Reliable k P)
    (r' : Reliable k R') (s' : Reliable k P') (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1)
    (w : rates δ o θ k R' P' 0 0) : rates δ o θ k R P 0 0 := by
  constructor
  · intro L h
    have x := first_to_mesh (CenteredNet δ) o θ L
    have y := (rung_grid_limit u a.le v h).comp ((ladder_index_tends L).comp x)
    have c : Comparable (anchorFilter (CenteredNet δ) o θ L)
        (fun q => q.a) (fun q => (rungGrid o θ L (ladderIndex q)).a) := by
      have z := old_length x
      refine ⟨4,?_⟩
      filter_upwards [z.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
        z.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i b d
      exact next_spacing i b d
    refine transfer ?_ (w.1 L h)
    have z := Fast.cost x (first_small r s r' s' h x y c)
    simpa only [Complex.norm_real,Real.norm_eq_abs,firstGap,firstError,
      Pi.zero_apply,Function.comp_apply,id_eq] using z
  intro n hn p X h
  have b : Refines (markFilter (CenteredNet δ) o θ X) id X.1 := word_to_mesh _ _ _ _
  have z := gap_small r r r' r' h.1 h.1 (by omega : 0 < n) b
    (refines_next b u a.le v h.1) (comparable_next b o θ X) p
  refine transfer ?_ (w.2 n hn p X h)
  exact Fast.cost (word_to_mesh _ _ _ _) z

theorem rates_iff (r : Reliable k R) (s : Reliable k P)
    (r' : Reliable k R') (s' : Reliable k P') (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) :
    rates δ o θ k R P 0 0 ↔ rates δ o θ k R' P' 0 0 :=
  ⟨switch_rates r' s' r s u a v,switch_rates r s r' s' u a v⟩

end YMCS.Marked.Assembly
end

end

-- JoinCovariance
section
/-! Two marks give a covariance determinant and its signed derivative. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


lemma two_sets : (univ : Finset (Fin 2)).powerset =
    {∅,{0},{1},univ} := by decide

lemma two_complement : (univ : Finset (Fin 2)) \ {0} = {1} ∧
    (univ : Finset (Fin 2)) \ {1} = {0} := by decide

lemma two_sum (F : Finset (Fin 2) → ℂ) :
    ∑ S ∈ (univ : Finset (Fin 2)).powerset, F S = F ∅ + (F {0} + (F {1} + F univ)) := by
  rw [two_sets,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]

lemma two_packet (A : Table 2) :
    packet (A ∅) A = A ∅ * (A ∅ * A univ - A {0} * A {1}) := by
  rw [packet,two_sum]
  simp [two_complement.1,two_complement.2,shiftProd,Fin.prod_univ_two]
  ring

lemma two_change (A B : Table 2) (z : ℂ) (h : A ∅ = z) (b : B ∅ = 0) :
    change z A B = z * (z * B univ - B {0} * A {1} - A {0} * B {1}) := by
  rw [change,two_sum]
  have r : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have s : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [two_complement.1,two_complement.2,shiftDrive,shiftProd,Fin.sum_univ_two,
    Fin.prod_univ_two,h,b,r,s]
  ring

end YMCS.Marked.Assembly
end

end

-- JoinMidpoint
section
/-! At two marks the signed integral equals one midpoint value, including all changes of mean. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


theorem two_drive (A B : Table 2) (t : ℝ) :
    drive A B t = (A ∅ * B ∅) *
      (A ∅ * B ∅ * variation A B univ -
        variation A B {0} * segment A B t {1} -
        segment A B t {0} * variation A B {1}) := by
  exact two_change _ _ _ (same_mass A B t) (by simp [variation,mul_comm])

theorem midpoint (A B : Table 2) : increment A B = drive A B (1/2) := by
  rw [increment_eq,two_packet,two_packet,two_drive]
  simp only [segment,variation,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem odd_cancellation (A B : Table 2) (t : ℝ) :
    drive A B t - increment A B =
      (1 - 2*(t:ℂ)) * (A ∅ * B ∅) * variation A B {0} * variation A B {1} := by
  rw [midpoint,two_drive,two_drive]
  simp only [segment,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

theorem masked_midpoint (X Y : Schedule R 2) (k : ℤ) (p : Fin 2 → Label) (b : Offsets 2)
    (w v : Observation 1 2) :
    maskedError X Y k p b w v =
      ‖maskedDrive (assembled X k p w (b w)) (assembled Y k p v (b v)) (1/2)‖ := by
  rw [masked_eq,productError,midpoint]
  simp only [maskedDrive,assembled_eq]

end YMCS.Marked.Assembly
end

end

-- JoinReflection
section
/-! Average opposite interpolation points before taking absolute values. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


def paired (F : ℝ → ℂ) (t : ℝ) := (F t + F (1-t)) / 2

theorem paired_integral {F : ℝ → ℂ} (h : Continuous F) :
    (∫ t in (0:ℝ)..1, paired F t) = ∫ t in (0:ℝ)..1, F t := by
  have r : Continuous (fun t => F (1-t)) := h.comp (continuous_const.sub continuous_id')
  unfold paired
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add (h.intervalIntegrable _ _) (r.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  ring

theorem paired_bound {F : ℝ → ℂ} (h : Continuous F) {C : ℝ}
    (u : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖paired F t‖ ≤ C) :
    ‖∫ t in (0:ℝ)..1, F t‖ ≤ C := by
  rw [← paired_integral h]
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (f:=paired F)
    (a:=0) (b:=1) (C:=C) (fun t m => u t (by
      rw [Set.uIoc_of_le zero_le_one] at m
      exact ⟨m.1.le,m.2⟩))
  simpa only [sub_zero,abs_one,mul_one] using b

theorem paired_two (A B : Table 2) (t : ℝ) :
    paired (drive A B) t = increment A B := by
  unfold paired
  rw [eq_add_of_sub_eq (odd_cancellation A B t),
    eq_add_of_sub_eq (odd_cancellation A B (1-t)),Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem moving_means (A B : Table 2) (a : A ∅ = 1) (b : B ∅ = 1)
    (u : A univ = A {0} * A {1}) (v : B univ = B {0} * B {1}) (t : ℝ) :
    increment A B = 0 ∧ drive A B t =
      (1-2*(t:ℂ)) * (B {0}-A {0}) * (B {1}-A {1}) := by
  have y : increment A B = 0 := by rw [increment_eq,two_packet,two_packet,a,b,u,v]; ring
  exact ⟨y,by simpa only [variation,y,sub_zero,a,b,one_mul,mul_one] using odd_cancellation A B t⟩

end YMCS.Marked.Assembly
end

end

-- JoinFirstFlags
section
/-! Resolve the vacuum and the diagonal insertion on both geometries. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


structure Windows (R P : Selection) where
  physical : Layout R
  vacuum : Layout R
  reference : Layout P
  cubeVacuum : Layout P

def resolvedMass (A : Layout R) (k : ℤ) (q : Mesh 1) := total A k q (fun _ => 1)
def resolvedDiag (A : Layout R) (k : ℤ) (q : Mesh 1) (b : ℂ) :=
  total A k q (fun U => Y (beta 1 q.a) U 0 (diag 0) - b)

lemma mass_eq (A : Layout R) (k : ℤ) (q : Mesh 1) :
    resolvedMass A k q = mass k R q := total_eq A k q continuous_const

lemma diag_eq (A : Layout R) (k : ℤ) (q : Mesh 1) (b : ℂ) :
    resolvedDiag A k q b = diagonal k R q b :=
  total_eq A k q ((Y_continuous _ _ _).sub continuous_const)

def cross (W : Windows R P) (k : ℤ) (q : Mesh 1) :=
  resolvedMass W.vacuum k q * resolvedMass W.cubeVacuum k (refGrid q)

def readFirst (W : Windows R P) (k : ℤ) (q : Mesh 1) (b : ℂ) :=
  ((resolvedDiag W.physical k q b * resolvedMass W.cubeVacuum k (refGrid q) -
    resolvedDiag W.reference k (refGrid q) b * resolvedMass W.vacuum k q) *
    conj (cross W k q)).re / q.a^3

def maskedFirst (W : Windows R P) (k : ℤ) (c : FirstOffsets) (q v : Mesh 1) :=
  |‖cross W k q‖^2 * readFirst W k v (c v) - ‖cross W k v‖^2 * readFirst W k q (c q)|

theorem masked_first (W : Windows R P) (k : ℤ) (c : FirstOffsets) :
    maskedFirst W k c = firstError k R P c := by
  funext q v
  simp only [maskedFirst,readFirst,cross,mass_eq,diag_eq]
  rfl

end YMCS.Marked.Assembly
end

end

-- JoinCriteria
section
/-! Separate the exact test from a sufficient summable bound on paired derivatives. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {c : FirstOffsets} {b : WordOffsets} {g r : ℝ}

structure Books (R P : Selection) where
  anchor : Windows R P
  left : ∀ n : ℕ, (Fin n → Label) → Schedule R n
  right : ∀ n : ℕ, (Fin n → Label) → Schedule R n

def maskedTests (W : Books R P) (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ)
    (c : FirstOffsets) (b : WordOffsets) :=
  (∀ L ∈ sizes, test (anchorFilter (CenteredNet δ) o θ L) id
    (rungGrid o θ L) (maskedFirst W.anchor k c)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    test (markFilter (CenteredNet δ) o θ X) Observation.grid
      (rungObs o θ X) (maskedError (W.left n p) (W.right n p) k p (b n p)))

theorem reads_tests (W : Books R P) (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ)
    (c : FirstOffsets) (b : WordOffsets) :
    maskedTests W δ o θ k c b ↔ tests δ o θ k R P c b := by
  simp only [maskedTests,masked_eq,masked_first,tests]

def pulse (W : Books R P) (k : ℤ) (p : Fin n → Label) (b : Offsets n)
    (w v : Observation 1 n) :=
  maskedDrive (assembled (W.left n p) k p w (b w))
    (assembled (W.right n p) k p v (b v))

lemma pulse_eq (W : Books R P) (k : ℤ) (p : Fin n → Label) (b : Offsets n)
    (w v : Observation 1 n) :
    pulse W k p b w v = drive (data k R p w (b w)) (data k R p v (b v)) := by
  funext t
  simp only [pulse,maskedDrive,assembled_eq]

def pairedRates (W : Books R P) (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ)
    (c : FirstOffsets) (b : WordOffsets) :=
  (∀ L ∈ sizes, rate (anchorFilter (CenteredNet δ) o θ L) id
    (rungGrid o θ L) (maskedFirst W.anchor k c)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ᶠ w in markFilter (CenteredNet δ) o θ X,
      ∀ t ∈ Set.Icc (0:ℝ) 1,
        ‖paired (pulse W k p (b n p) w (nextObs o θ X w)) t‖ ≤ d (ladderIndex w.grid))

theorem paired_rates {W : Books R P} (y : pairedRates W δ o θ k c b) :
    rates δ o θ k R P c b := by
  constructor
  · simpa only [masked_first] using y.1
  intro n hn p X h
  obtain ⟨d,z,e⟩ := y.2 n hn p X h
  refine ⟨d,z,?_⟩
  filter_upwards [e] with w f
  simp only [pulse_eq] at f
  exact paired_bound (drive_cont _ _) f

theorem paired_covariance (W : Books R P) (k : ℤ) (p : Fin 2 → Label) (b : Offsets 2)
    (w v : Observation 1 2) (t : ℝ) :
    ‖paired (pulse W k p b w v) t‖ = productError k R p b w v := by
  rw [pulse_eq,paired_two,productError]

end YMCS.Marked.Assembly
end

end

-- JoinConclusion
section
/-! Fixed-torus entry points. The summable mesh estimates remain hypotheses. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Assembly
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {c : FirstOffsets} {b : WordOffsets} {g r : ℝ}

abbrev FlagsForWords := ∀ n : ℕ, (Fin n → Label) → ℝ →
  Finset (Fin n) → Mesh 1 → Flags

def activeBooks (o : ℕ+) (d : 0 < τ) (θ : ℝ) (F G H J : Mesh 1 → Flags)
    (A B : FlagsForWords) :
    Books (activeRoute o d o.val θ) (activeRoute 1 d o.val θ) where
  anchor := ⟨route o d o.val θ F,route o d o.val θ G,
    route 1 d o.val θ H,route 1 d o.val θ J⟩
  left n p t S := route o d o.val θ (A n p t S)
  right n p t S := route o d o.val θ (B n p t S)

theorem fixed_masked_iff (k : ℤ) (d : 0 < δ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r)
    (W : Books (activeRoute o p o.val θ) (activeRoute 1 p o.val θ))
    (c : FirstOffsets) (b : WordOffsets) :
    FixedTorusLimit g k r ↔ maskedTests W δ o θ k.natAbs c b :=
  (fixed_iff k d p u a v hg hr c b).trans (reads_tests W _ _ _ _ _ _).symm

theorem fixed_paired (k : ℤ) (d : 0 < δ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r)
    {W : Books (activeRoute o p o.val θ) (activeRoute 1 p o.val θ)}
    (y : pairedRates W δ o θ k.natAbs c b) :
    FixedTorusLimit g k r :=
  fixed_of_rates k d p u a v hg hr (paired_rates y)

theorem fixed_from_reliable (k : ℤ) (d : 0 < δ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r)
    (x : Reliable k.natAbs R) (z : Reliable k.natAbs P)
    (y : rates δ o θ k.natAbs R P 0 0) :
    FixedTorusLimit g k r :=
  fixed_of_rates k d p u a v hg hr (switch_rates
    (Stress.active_reliable _ p u a o) (Stress.active_reliable _ p u a 1) x z u a v y)

end YMCS.Marked.Assembly
end

end

-- RefineNeighborhood
section
/-! An eventual inequality on the refinement filter persists on nearby limiting data. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I Y E : Type} [MetricSpace Y] [MetricSpace E]
variable {G : Y → Filter I} {x : Y} {Q : I → Mesh 1} {U : Y → ℕ → I}
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ}

def Persistent (G : Y → Filter I) :=
  ∀ (x : Y) (H : I → Prop), (∀ᶠ i in G x, H i) → ∀ᶠ y in 𝓝 x, ∀ᶠ i in G y, H i

lemma underlying (f : I → ℝ × Y) :
    Persistent (fun x => comap f (𝓝 (0,x))) := by
  intro x H h
  simp only [eventually_comap] at h ⊢
  have a : Tendsto (fun y : Y => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact a.eventually h.eventually_nhds

lemma Persistent.restrict (a : Persistent G) (s : Set I) :
    Persistent (fun x => G x ⊓ principal s) := by
  intro x H h
  simp only [eventually_inf_principal] at h ⊢
  exact a x _ h

lemma anchor_persistent (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) :
    Persistent (anchorFilter P o θ) :=
  ((underlying thermalNode).restrict {q : Mesh 1 | Divisible o θ q}).restrict {q | P q}

lemma mark_persistent (P : Mesh 1 → Prop) (o : ℕ+) (θ : ℝ) (n : ℕ) :
    Persistent (markFilter (n:=n) P o θ) :=
  ((underlying fieldNode).restrict {w : Observation 1 n |
    ∀ d ∈ (univ : Finset Axis), bySpacing (blockPower o.val θ) w.grid ∣
      (w.grid.sides d).val}).restrict {w | P w.grid}

end YMCS.Marked.Refinement
end

end

-- RefineRigidity
section
/-! A vanishing rate against a fixed limiting geometry forces a locally constant answer. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I Y E : Type} [MetricSpace Y] [MetricSpace E]
variable {G : Y → Filter I} {x : Y} {Q : I → Mesh 1} {U : Y → ℕ → I}
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ}
variable {S : Set Y} {H : Y → Period} [CompleteSpace E]

theorem freezes [Nonempty E] (h : Persistent G)
    (a : ∀ x ∈ S, Tendsto (U x) atTop (G x))
    (b : ∀ x ∈ S, Tendsto Q (G x) (approach thermalNode (H x)))
    (c : ∀ x ∈ S, ∀ d, ladderIndex (Q (U x d)) = d+1)
    (r : ∀ x ∈ S, DyadicRate (G x) Q (U x) F) :
    ∃ Z : Y → E, (∀ x ∈ S, Tendsto F (G x) (𝓝 (Z x))) ∧
      ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, Z x = Z y := by
  classical
  have e (x : Y) (hx : x ∈ S) : ∃ z, Tendsto F (G x) (𝓝 z) :=
    (dyadic_check F (a x hx) (b x hx)).mpr ((r x hx).check (a x hx) (b x hx) (c x hx))
  choose! Z l using e
  refine ⟨Z,l,fun z hz => ?_⟩
  obtain ⟨d,s,t⟩ := r z hz
  filter_upwards [(h z _ t).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y u hy
  have v : Tendsto (dyadicError Q (U z) F) (G y) (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => dist_nonneg) u
      (s.tendsto_atTop_zero.comp ((ladder_index_tends _).comp (b y hy)))
  have p := ((l z hz).comp (a z hz)).comp ((ladder_index_tends _).comp (b y hy))
  have w := (l y hy).dist p
  haveI : (G y).NeBot := (a y hy).neBot
  exact (dist_eq_zero.mp (tendsto_nhds_unique w v)).symm

omit [MetricSpace E] [CompleteSpace E] in
lemma frozen_on {Z : Y → E} (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, Z x = Z y)
    {T : Set Y} (a : IsPreconnected T) (e : T ⊆ S) {x y : Y} (u : x ∈ T) (v : y ∈ T) :
    Z x = Z y :=
  a.induction₂ (fun i j => Z i = Z j)
    (fun i f => (h i (e f)).filter_mono (nhdsWithin_mono _ e))
    (fun _ _ _ _ _ _ m n => Eq.trans m n) (fun _ _ _ _ m => Eq.symm m) u v

end YMCS.Marked.Refinement
end

end

-- RefineLocked
section
/-! The fixed-shape rate forces the one-point continuum limit to vanish at every shape. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


theorem sizes_joined : IsPreconnected sizes := by
  have h : Convex ℝ sizes := by
    intro x hx y hy a b ha hb e i
    change 0 < a*x i + b*y i
    have x₀ := hx i
    have y₀ := hy i
    rcases ha.eq_or_lt with rfl|u
    · simp only [zero_mul,zero_add] at e ⊢
      rw [e,one_mul]
      exact y₀
    exact add_pos_of_pos_of_nonneg (mul_pos u x₀) (mul_nonneg hb y₀.le)
  exact h.isPreconnected

theorem locks_first {j : ℕ} (r : Reliable j R) (s : Reliable j P)
    (p : 0 < δ) (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    (b : ∀ L ∈ sizes, DyadicRate (anchorFilter (CenteredNet δ) o θ L) id (rungGrid o θ L)
      (chosenFirst j R P)) :
    ∀ L ∈ sizes, Tendsto (firstReal j) (approach thermalNode L) (𝓝 0) := by
  have y : ∀ q, ExactCount q → CenteredNet δ q := fun _ h => Or.inr h
  have z := fun (L : Period) (l : L ∈ sizes) => rung_anchor y u a v l
  obtain ⟨Z,f,c⟩ := freezes (anchor_persistent (CenteredNet δ) o θ) z
    (H:=id) (fun L _ => first_to_mesh _ _ _ L) (fun L _ => rung_level o θ L) b
  have e (L : Period) (l : L ∈ sizes) :
      Tendsto (fun q => (firstReal j q:ℂ)) (anchorFilter (CenteredNet δ) o θ L) (𝓝 (Z L:ℂ)) :=
    (agree_limit ((r.first_zero s l).mono_left
      ((net_le (CenteredNet δ) (aligned o θ L) id).trans inf_le_left))).mp (f L l).ofReal
  have est := (net_first (center_net δ) p u a v j).mpr fun L l => ⟨_,e L l⟩
  obtain ⟨A,t⟩ := Stress.point_data est
  have eq (L : Period) (l : L ∈ sizes) : A L = Z L := by
    have d := ((t L l).ofReal.comp (first_to_mesh (CenteredNet δ) o θ L)).comp (z L l)
    exact Complex.ofReal_injective (tendsto_nhds_unique d ((e L l).comp (z L l)))
  intro L l
  have q : (fun _ => 1) ∈ sizes := fun _ => one_pos
  have h₀ := (eq L l).trans ((frozen_on c sizes_joined (Set.Subset.refl _) l q).trans
    ((eq _ q).symm.trans t.anchor))
  exact h₀ ▸ t L l

end YMCS.Marked.Refinement
end

end

-- RefineObstruction
section
/-! Consequences for the actual separated readings of the fixed-geometry summable comparison. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


def FrozenWords (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∃ Z : Samples n → ℂ,
    (∀ X ∈ separated n, Tendsto (localRead k p) (approach fieldNode X) (𝓝 (Z X))) ∧
    ∀ X ∈ separated n, ∀ᶠ Y in 𝓝[separated n] X, Z X = Z Y

theorem locks_words {j : ℕ} (r : Reliable j R) (p : 0 < δ)
    (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    (b : SummableTests (CenteredNet δ) o θ j R P) : FrozenWords j := by
  have y : ∀ q, ExactCount q → CenteredNet δ q := fun _ h => Or.inr h
  have chosen := ((dyadic_tests (j:ℤ) R P y u a v).mpr (b.check y u a v)).2
  have full : SeparatedProducts j := by
    apply (net_words (center_net δ) p u a v j).mpr
    intro n m f X e
    obtain ⟨z,t⟩ := chosen n m f X e
    exact ⟨z,(agree_limit ((r.word_zero (X:=X) e.1 (by omega) f).mono_left
      ((net_le (CenteredNet δ) _ Observation.grid).trans
        (stride_le (blockPower o.val θ) univ X)))).mp t⟩
  intro n m f
  have z (X : Samples n) (l : X ∈ separated n) := rung_sample (X:=X) y u a v l.1
  obtain ⟨Z,c,d⟩ := freezes (mark_persistent (CenteredNet δ) o θ n) z
    (H:=Prod.fst) (fun X _ => word_to_mesh _ _ _ X)
    (fun X _ => rung_level o θ X.1) (b.2 n m f)
  refine ⟨Z,fun X l => ?_,d⟩
  obtain ⟨t,h⟩ := full n m f X l
  have w : markFilter (CenteredNet δ) o θ X ≤ approach fieldNode X :=
    (net_le _ _ _).trans (stride_le _ _ _)
  have e := (agree_limit ((r.word_zero (X:=X) l.1 (by omega) f).mono_left w)).mp (c X l)
  have eq := tendsto_nhds_unique ((h.mono_left w).comp (z X l)) (e.comp (z X l))
  exact eq ▸ h

theorem fixed_rate_obstruction {j : ℕ} (r : Reliable j R) (s : Reliable j P)
    (p : 0 < δ) (u : 1 < o.val) (a : 0 < θ) (v : θ < 1)
    {c : FirstOffsets} {b : WordOffsets} (h : rates δ o θ j R P c b) :
    (∀ L ∈ sizes, Tendsto (firstReal j) (approach thermalNode L) (𝓝 0)) ∧
      FrozenWords j := by
  have f := compare_rates r s u a v h
  exact ⟨locks_first r s p u a.le v f.1,locks_words r p u a.le v f⟩

end YMCS.Marked.Refinement
end

end

-- RefineGeometry
section
/-! Explicit windows in measured periods and lifted coordinates. The reference datum is allowed to move. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {d : I → ℕ} {T : I → Period}
variable {Y : I → Samples n} {X : Samples n} {w : I → Observation 1 n}
variable {Q : I → Mesh 1}

def stepSize (o : ℕ+) (θ : ℝ) (q : Mesh 1) := q.a * radixStep o.val θ q

def boxNear (o : ℕ+) (θ : ℝ) (q : Mesh 1) (L : Period) :=
  ∀ i, |L i - lengths q i| < 2*stepSize o θ q

def sitesNear (o : ℕ+) (θ : ℝ) (w : Observation 1 n) (X : Samples n) :=
  boxNear o θ w.grid X.1 ∧ ∀ j i,
    |X.2 j i - (sample w).2 j i| < 2*stepSize o θ w.grid / lengths w.grid i

lemma step_pos (o : ℕ+) (θ : ℝ) (q : Mesh 1) : 0 < stepSize o θ q :=
  mul_pos q.pos (Nat.cast_pos.mpr (pow_pos o.pos _))

lemma length_pos (q : Mesh 1) (i : Axis) : 0 < lengths q i :=
  mul_pos q.pos (Nat.cast_pos.mpr (q.sides i).pos)

lemma box_self (o : ℕ+) (θ : ℝ) (q : Mesh 1) : boxNear o θ q (lengths q) := by
  intro i
  rw [sub_self,abs_zero]
  exact mul_pos zero_lt_two (step_pos o θ q)

lemma sites_self (o : ℕ+) (θ : ℝ) (w : Observation 1 n) : sitesNear o θ w (sample w) := by
  refine ⟨box_self _ _ _,fun j i => ?_⟩
  rw [sub_self,abs_zero]
  exact div_pos (mul_pos zero_lt_two (step_pos _ _ _)) (length_pos _ _)

lemma coarse_distance {t : ℝ} (h : 0 < t) (o : ℕ+) (θ : ℝ) (d : ℕ) :
    |t - rungSize o θ d * coarseCount o θ d t| < 2*rungSize o θ d := by
  have a := rung_size_pos o θ d
  have b := (div_lt_iff₀ a).mp (Nat.lt_floor_add_one (t / rungSize o θ d))
  have e := (le_div_iff₀ a).mp (Nat.floor_le (div_pos h a).le)
  rw [coarseCount,abs_lt]
  rcases le_total 2 ⌊t / rungSize o θ d⌋₊ with y|y
  · rw [max_eq_right y]
    constructor <;> linarith
  rw [max_eq_left y,Nat.cast_ofNat]
  have c : (⌊t / rungSize o θ d⌋₊:ℝ) ≤ 2 := by exact_mod_cast y
  constructor <;> nlinarith

lemma rung_length (o : ℕ+) (θ : ℝ) (L : Period) (d : ℕ) (i : Axis) :
    lengths (rungGrid o θ L d) i = rungSize o θ d * coarseCount o θ d (L i) := by
  change (ladderUnit d).a * ((rungBlock o θ d * coarseCount o θ d (L i) : ℕ):ℝ) = _
  rw [Nat.cast_mul,← mul_assoc]
  rfl

lemma rung_box_near (h : L ∈ sizes) (o : ℕ+) (θ : ℝ) (d : ℕ) :
    boxNear o θ (rungGrid o θ L d) L := by
  intro i
  rw [rung_length]
  exact coarse_distance (h i) o θ d

end YMCS.Marked.Refinement
end

end

-- RefineWindows
section
/-! The windows include all rounding ties and neighborhoods on both sides of every boundary. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {d : I → ℕ} {T : I → Period}
variable {Y : I → Samples n} {X : Samples n} {w : I → Observation 1 n}
variable {Q : I → Mesh 1}

lemma rung_sites_near (h : X.1 ∈ sizes) (o : ℕ+) (θ : ℝ) (d : ℕ) :
    sitesNear o θ (rungObs o θ X d) X := by
  refine ⟨rung_box_near h _ _ _,fun j i => ?_⟩
  change |X.2 j i - (((rungNode o θ d (X.1 i) (X.2 j i)).val:ℝ) /
      (rungSide o θ d (X.1 i)).val + (⌊X.2 j i⌋:ℝ))| <
    2*rungSize o θ d / lengths (rungGrid o θ X.1 d) i
  rw [rung_length,rung_fraction,abs_sub_comm]
  have m : 0 < coarseCount o θ d (X.1 i) := lt_of_lt_of_le (by decide) (coarse_ge _ _ _ _)
  refine (place_close _ m).trans_lt ?_
  have e := rung_size_pos o θ d
  have g : (0:ℝ) < coarseCount o θ d (X.1 i) := by exact_mod_cast m
  field_simp
  norm_num

lemma box_open {q : Mesh 1} (e : boxNear o θ q L) :
    ∀ᶠ T in 𝓝 L, boxNear o θ q T := by
  refine eventually_all.mpr fun i => ?_
  have a : Continuous (fun T : Period => |T i - lengths q i|) :=
    ((continuous_apply i).sub continuous_const).abs
  exact (a.tendsto L).eventually (gt_mem_nhds (e i))

lemma sites_open {v : Observation 1 n} (e : sitesNear o θ v X) :
    ∀ᶠ Y in 𝓝 X, sitesNear o θ v Y := by
  refine ((continuous_fst.tendsto X).eventually (box_open e.1)).and ?_
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
  have a : Continuous (fun Y : Samples n => |Y.2 j i - (sample v).2 j i|) := by fun_prop
  exact (a.tendsto X).eventually (gt_mem_nhds (e.2 j i))

lemma sizes_near (h : L ∈ sizes) : ∀ᶠ T in 𝓝 L, T ∈ sizes :=
  eventually_all.mpr fun i => ((continuous_apply i).tendsto L).eventually (lt_mem_nhds (h i))

lemma close_real {f g s : I → ℝ} {r : ℝ}
    (a : Tendsto f l (𝓝 r)) (b : Tendsto s l (𝓝 0))
    (h : ∀ᶠ i in l, |g i - f i| < s i) : Tendsto g l (𝓝 r) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun i => f i - s i) l (𝓝 r) by simpa only [sub_zero] using a.sub b)
    (show Tendsto (fun i => f i + s i) l (𝓝 r) by simpa only [add_zero] using a.add b)
  · filter_upwards [h] with i v
    linarith [(abs_lt.mp v).1]
  filter_upwards [h] with i v
  linarith [(abs_lt.mp v).2]

end YMCS.Marked.Refinement
end

end

-- RefineShrink
section
/-! Every choice in the moving window has the same limiting periods and lifted sites. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I : Type} {l : Filter I} {d : I → ℕ} {T : I → Period}
variable {Y : I → Samples n} {X : Samples n} {w : I → Observation 1 n}
variable {Q : I → Mesh 1}

lemma step_small (b : Tendsto Q l (approach thermalNode L)) (u : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) :
    Tendsto (fun i => 2*stepSize o θ (Q i)) l (𝓝 0) := by
  have g : Tendsto (stepSize o θ) (approach thermalNode L) (𝓝 0) := (radix_small u a v L).2
  simpa only [mul_zero,Function.comp_apply] using (g.comp b).const_mul 2

lemma shrink_box (b : Tendsto Q l (approach thermalNode L)) (u : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) (e : ∀ᶠ i in l, boxNear o θ (Q i) (T i)) :
    Tendsto T l (𝓝 L) := by
  have z : Tendsto (fun i => lengths (Q i)) l (𝓝 L) := (tendsto_comap_iff.mp b).snd_nhds
  exact tendsto_pi_nhds.mpr fun j =>
    close_real (tendsto_pi_nhds.mp z j) (step_small b u a v) (e.mono fun _ h => h j)

lemma shrink_sites (b : Tendsto w l (approach fieldNode X)) (h : X.1 ∈ sizes) (u : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) (e : ∀ᶠ i in l, sitesNear o θ (w i) (Y i)) :
    Tendsto Y l (𝓝 X) := by
  have z : Tendsto (fun i => sample (w i)) l (𝓝 X) := (tendsto_comap_iff.mp b).snd_nhds
  have q : Tendsto (fun i => (w i).grid) l (approach thermalNode X.1) := (grid_tends X).comp b
  have y := shrink_box (T:=fun i => (Y i).1) q u a v (e.mono fun _ g => g.1)
  suffices t : Tendsto (fun i => (Y i).2) l (𝓝 X.2) from y.prodMk_nhds t
  refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun m => ?_
  have t := (step_small q u a v).div (tendsto_pi_nhds.mp z.fst_nhds m) (h m).ne'
  rw [zero_div] at t
  exact close_real (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp z.snd_nhds j) m) t
    (e.mono fun _ g => g.2 j m)

lemma moving_grid (h : L ∈ sizes) (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    (t : Tendsto T l (𝓝 L)) (b : Tendsto d l atTop) :
    Tendsto (fun i => rungGrid o θ (T i) (d i)) l (approach thermalNode L) := by
  have s : Tendsto (fun i => 2*rungSize o θ (d i)) l (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using ((rung_small u a v).comp b).const_mul 2
  have x : Tendsto (fun i => lengths (rungGrid o θ (T i) (d i))) l (𝓝 L) := by
    refine tendsto_pi_nhds.mpr fun j => close_real (tendsto_pi_nhds.mp t j) s ?_
    filter_upwards [t.eventually (sizes_near h)] with i z
    rw [abs_sub_comm]
    exact rung_box_near z _ _ _ j
  exact tendsto_comap_iff.mpr ((ladder_small.comp b).prodMk_nhds x)

lemma moving_sites (h : X.1 ∈ sizes) (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    (t : Tendsto Y l (𝓝 X)) (b : Tendsto d l atTop) :
    Tendsto (fun i => rungObs o θ (Y i) (d i)) l (approach fieldNode X) := by
  have q := moving_grid h u a v t.fst_nhds b
  have z := (tendsto_comap_iff.mp q).snd_nhds
  have c : Tendsto (fun i => (sample (rungObs o θ (Y i) (d i))).2) l (𝓝 X.2) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun m => ?_
    have f := (step_small q u a v).div (tendsto_pi_nhds.mp z m) (h m).ne'
    rw [zero_div] at f
    refine close_real (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.snd_nhds j) m) f ?_
    filter_upwards [t.fst_nhds.eventually (sizes_near h)] with i y
    rw [abs_sub_comm]
    exact (rung_sites_near (X:=Y i) y o θ (d i)).2 j m
  exact tendsto_comap_iff.mpr ((ladder_small.comp b).prodMk_nhds (z.prodMk_nhds c))

end YMCS.Marked.Refinement
end

end

-- RefineEdges
section
/-! A single set of pairs between each admissible mesh and its next dyadic refinements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I Y E : Type} [MetricSpace Y] [MetricSpace E]
variable {G : Y → Filter I} {x : Y} {Q : I → Mesh 1} {U : Y → ℕ → I}
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ}
variable {l : Filter I} {f : I → Y} {V : I → Y → Prop}

def edges (l : Filter I) (V : I → Y → Prop) : Filter (I × Y) :=
  comap Prod.fst l ⊓ principal {p | V p.1 p.2}

omit [MetricSpace Y] in
lemma edges_start (l : Filter I) (V : I → Y → Prop) :
    Tendsto Prod.fst (edges l V) l := tendsto_comap.mono_left inf_le_left

omit [MetricSpace Y] in
lemma edges_live (l : Filter I) (V : I → Y → Prop) : ∀ᶠ e in edges l V, V e.1 e.2 :=
  (show ∀ᶠ e in principal {p : I × Y | V p.1 p.2}, V e.1 e.2 from
    eventually_principal.mpr fun _ h => h).filter_mono inf_le_right

omit [MetricSpace Y] in
lemma edges_iff {A : I × Y → Prop} :
    (∀ᶠ e in edges l V, A e) ↔ ∀ᶠ i in l, ∀ y, V i y → A (i,y) := by
  rw [edges,eventually_inf_principal,eventually_comap]
  exact eventually_congr (.of_forall fun i => by
    constructor
    · exact fun b y h => b (i,y) rfl h
    rintro b ⟨j,y⟩ e h
    change j = i at e
    subst j
    exact b y h)

def targetAt (Q : I → Mesh 1) (U : Y → ℕ → I) (e : I × Y) :=
  U e.2 (ladderIndex (Q e.1))

def edgeRate (l : Filter I) (V : I → Y → Prop) (Q : I → Mesh 1)
    (U : Y → ℕ → I) (D : I → I → ℝ) :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ e in edges l V,
    D e.1 (targetAt Q U e) ≤ c (ladderIndex (Q e.1))

structure Scheme (l : Filter I) (V : I → Y → Prop) (Q : I → Mesh 1)
    (f : I → Y) (U : Y → ℕ → I) (x : Y) (L : Period) : Prop where
  grid : Tendsto Q l (approach thermalNode L)
  sample : Tendsto f l (𝓝 x)
  inside : ∀ i, V i (f i)
  level : ∀ y d, ladderIndex (Q (U y d)) = d+1
  joint : Tendsto (fun p : Y × ℕ => U p.1 p.2) (𝓝 x ×ˢ atTop) l
  cover : ∀ᶠ y in 𝓝 x, ∀ d, ∀ᶠ z in 𝓝 y, V (U y d) z
  nearby : Tendsto Prod.snd (edges l V) (𝓝 x)

lemma Scheme.target (a : Scheme l V Q f U x L) :
    Tendsto (targetAt Q U) (edges l V) l := by
  have b := ((ladder_index_tends L).comp a.grid).comp (edges_start l V)
  exact a.joint.comp (a.nearby.prodMk b)

lemma Scheme.control (a : Scheme l V Q f U x L) (r : Reads l F W D) (b : edgeRate l V Q U D) :
    edgeRate l V Q U (fun i j => dist (F i) (F j)) := by
  obtain ⟨S,s,z⟩ := r.control
  obtain ⟨c,w,h⟩ := b
  refine ⟨_,w.mul_left 4,?_⟩
  filter_upwards [(edges_start l V).eventually s,a.target.eventually s,h] with e v u g
  exact (z _ v _ u).trans (mul_le_mul_of_nonneg_left g (by norm_num))

end YMCS.Marked.Refinement
end

end

-- RefineConvergence
section
/-! One moving-window estimate controls both the ladder and all intermediate measurements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {I Y E : Type} [MetricSpace Y] [MetricSpace E]
variable {G : Y → Filter I} {x : Y} {Q : I → Mesh 1} {U : Y → ℕ → I}
variable {F : I → E} {W : I → ℝ} {D : I → I → ℝ}
variable {l : Filter I} {f : I → Y} {V : I → Y → Prop}

def distanceOf (F : I → E) (i j : I) := dist (F i) (F j)

theorem Scheme.step (a : Scheme l V Q f U x L)
    (b : edgeRate l V Q U (distanceOf F)) :
    ∃ c, StepBudget x (fun y d => F (U y d)) c := by
  obtain ⟨c,w,h⟩ := b
  have y := a.joint.eventually (edges_iff.mp h)
  obtain ⟨A,s,B,t,r⟩ := eventually_prod_iff.mp y
  obtain ⟨m,v⟩ := eventually_atTop.mp t
  refine ⟨fun d => ‖c (d+1)‖,(summable_nat_add_iff 1).mpr w.norm,
    fun _ => norm_nonneg _,{y | A y ∧ ∀ d, ∀ᶠ z in 𝓝 y, V (U y d) z},
    s.and a.cover,m,?_⟩
  intro d e y k
  filter_upwards [k.2 d] with z g
  have u := r k.1 (v d e) z g
  simp only [targetAt,a.level,distanceOf] at u
  exact u.trans (le_abs_self _)

theorem Scheme.moving (a : Scheme l V Q f U x L)
    (b : edgeRate l V Q U (distanceOf F)) :
    MovingCheck l Q f x (fun y d => F (U y d)) F := by
  refine ⟨a.step b,?_⟩
  obtain ⟨c,s,h⟩ := b
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (s.tendsto_atTop_zero.comp ((ladder_index_tends L).comp a.grid))
  filter_upwards [edges_iff.mp h] with i e
  exact e _ (a.inside i)

theorem Scheme.limit [CompleteSpace E] (a : Scheme l V Q f U x L) (r : Reads l F W D)
    (b : edgeRate l V Q U D) : ∃ z, Tendsto F l (𝓝 z) :=
  (a.moving (F:=F) (a.control r b)).limit a.grid a.sample

lemma Scheme.necessary (a : Scheme l V Q f U x L) (r : Reads l F W D)
    {z : E} (t : Tendsto F l (𝓝 z)) :
    Tendsto (fun e => D e.1 (targetAt Q U e)) (edges l V) (𝓝 0) := by
  have y := (t.comp (edges_start l V)).dist (t.comp a.target)
  rw [dist_self] at y
  exact (r.compare (edges_start l V) a.target).mpr y

end YMCS.Marked.Refinement
end

end

-- RefineTorus
section
/-! The actual anchored and marked grids satisfy the moving comparison hypotheses. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


theorem anchor_scheme (δ : ℝ) (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    (h : L ∈ sizes) :
    Scheme (anchorFilter (CenteredNet δ) o θ L) (boxNear o θ) id lengths
      (rungGrid o θ) L L := by
  have z := first_to_mesh (CenteredNet δ) o θ L
  refine ⟨z,(tendsto_comap_iff.mp z).snd_nhds,box_self _ _,rung_level _ _,?_,?_,?_⟩
  · exact tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨moving_grid h u a v tendsto_fst tendsto_snd,
      tendsto_principal.mpr (.of_forall fun _ => rung_divides _ _ _ _)⟩,
      tendsto_principal.mpr (.of_forall fun _ => Or.inr (rung_exact _ _ _ _))⟩
  · exact (sizes_near h).mono fun _ t d => box_open (rung_box_near t _ _ d)
  · exact shrink_box (z.comp (edges_start _ _)) u a v (edges_live _ _)

theorem marked_scheme (δ : ℝ) (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    {X : Samples n} (h : X.1 ∈ sizes) :
    Scheme (markFilter (CenteredNet δ) o θ X) (sitesNear o θ) Observation.grid sample
      (rungObs o θ) X X.1 := by
  have z : Tendsto id (markFilter (CenteredNet δ) o θ X) (approach fieldNode X) :=
    tendsto_id.mono_left ((net_le _ _ _).trans (stride_le _ _ _))
  refine ⟨word_to_mesh _ _ _ _,(tendsto_comap_iff.mp z).snd_nhds,sites_self _ _,
    fun x => rung_level o θ x.1,?_,?_,?_⟩
  · exact tendsto_inf.mpr ⟨tendsto_inf.mpr ⟨moving_sites h u a v tendsto_fst tendsto_snd,
      tendsto_principal.mpr (.of_forall fun e i _ => rung_divides o θ e.1.1 e.2 i)⟩,
      tendsto_principal.mpr (.of_forall fun e => Or.inr (rung_exact o θ e.1.1 e.2))⟩
  · refine ((continuous_fst.tendsto X).eventually (sizes_near h)).mono fun Y t d => ?_
    exact sites_open (rung_sites_near (X:=Y) t _ _ d)
  · exact shrink_sites (z.comp (edges_start _ _)) h u a v (edges_live _ _)

end YMCS.Marked.Refinement
end

end

-- RefineMoving
section
/-! A moving signed sufficient condition for the original fixed-torus target. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {g r : ℝ} {c : FirstOffsets} {b : WordOffsets} {R' P' : Selection}

def localRates (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ) (R P : Selection)
    (c : FirstOffsets) (b : WordOffsets) :=
  (∀ L ∈ sizes, edgeRate (anchorFilter (CenteredNet δ) o θ L) (boxNear o θ) id
    (rungGrid o θ) (firstError k R P c)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    edgeRate (markFilter (CenteredNet δ) o θ X) (sitesNear o θ) Observation.grid
      (rungObs o θ) (productError k R p (b n p)))

theorem local_suffices (k : ℤ) (d : 0 < δ) (u : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r)
    (s : Reliable k.natAbs R) (t : Reliable k.natAbs P)
    (z : localRates δ o θ k.natAbs R P c b) : FixedTorusLimit g k r := by
  apply (net_selection k (center_net δ) d s t u a v hg hr).mpr
  constructor
  · intro L h
    apply complex_real_limit.mpr
    exact (anchor_scheme δ u a v h).limit
      ((first_reads s t h c).mono ((net_le _ _ _).trans inf_le_left)) (z.1 L h)
  intro n m p X h
  exact (marked_scheme (X:=X) δ u a v h.1).limit
    ((word_reads (X:=X) s h.1 p (b n p)).mono ((net_le _ _ _).trans (stride_le _ _ _)))
    (z.2 n m p X h)

def localPaired (W : Books R P) (δ : ℝ) (o : ℕ+) (θ : ℝ) (k : ℤ)
    (c : FirstOffsets) (b : WordOffsets) :=
  (∀ L ∈ sizes, edgeRate (anchorFilter (CenteredNet δ) o θ L) (boxNear o θ) id
    (rungGrid o θ) (maskedFirst W.anchor k c)) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n,
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ᶠ e in edges (markFilter (CenteredNet δ) o θ X)
      (sitesNear o θ), ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖paired (pulse W k p (b n p) e.1 (nextObs o θ e.2 e.1)) t‖ ≤ C (ladderIndex e.1.grid))

theorem recover_rate {W : Books R P} (z : localPaired W δ o θ k c b) :
    localRates δ o θ k R P c b := by
  constructor
  · simpa only [masked_first] using z.1
  intro n m p X h
  obtain ⟨C,w,e⟩ := z.2 n m p X h
  refine ⟨C,w,?_⟩
  filter_upwards [e] with i j
  simp only [pulse_eq] at j
  exact paired_bound (drive_cont _ _) j

theorem local_paired_suffices (k : ℤ) (d : 0 < δ) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (v : θ < 1) (hg : 0 < g) (hr : 0 < r)
    {W : Books (activeRoute o p o.val θ) (activeRoute 1 p o.val θ)}
    (y : localPaired W δ o θ k.natAbs c b) : FixedTorusLimit g k r :=
  local_suffices k d u a.le v hg hr (Stress.active_reliable _ p u a o)
    (Stress.active_reliable _ p u a 1) (recover_rate y)

end YMCS.Marked.Refinement
end

end

-- RefineLength
section
/-! A nonconstant test observable obeys the new bound. Each dyadic Assembly.allowance is explicit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


def side (i : Axis) (q : Mesh 1) := lengths q i

lemma step_power (o : ℕ+) (a : 0 ≤ θ) (q : Mesh 1) (u : q.a ≤ 1) :
    stepSize o θ q ≤ q.a^(1-θ) := by
  refine le_trans ?_ (powerStride_bound a q u)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (radix_le o.val θ q)) q.pos.le

def lengthBill (θ : ℝ) (d : ℕ) := (2*(4:ℝ)^(1-θ)+2) * (ladderUnit d).a^(1-θ)

lemma length_bound (o : ℕ+) (a : 0 ≤ θ) (v : θ < 1) (i : Axis) (h : L ∈ sizes)
    (y : boxNear o θ q L) (u : q.a ≤ 1)
    (e : q.a ≤ Assembly.allowance (ladderIndex q)) (z : (ladderUnit (ladderIndex q)).a ≤ 1) :
    dist (side i q) (side i (rungGrid o θ L (ladderIndex q))) ≤ lengthBill θ (ladderIndex q) := by
  let d := ladderIndex q
  have A := step_power o a q u
  have B := step_power o a (rungGrid o θ L d) z
  have H := Real.rpow_le_rpow q.pos.le e (sub_nonneg.mpr v.le)
  rw [Assembly.allowance,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (ladderUnit _).pos.le] at H
  refine (dist_triangle _ (L i) _).trans ?_
  rw [dist_comm (side i q),Real.dist_eq,Real.dist_eq]
  have w := (y i).le.trans (mul_le_mul_of_nonneg_left (A.trans H) zero_le_two)
  have r := (rung_box_near h o θ d i).le.trans (mul_le_mul_of_nonneg_left B zero_le_two)
  refine (add_le_add w r).trans_eq ?_
  unfold lengthBill
  change 2 * ((4:ℝ) ^ (1-θ) * (ladderUnit d).a ^ (1-θ)) +
    2 * (ladderUnit d).a ^ (1-θ) = (2 * (4:ℝ)^(1-θ)+2) * (ladderUnit d).a ^ (1-θ)
  ring

theorem side_rate (δ : ℝ) (u : 1 < o.val) (a : 0 ≤ θ) (v : θ < 1)
    (h : L ∈ sizes) (i : Axis) :
    edgeRate (anchorFilter (CenteredNet δ) o θ L) (boxNear o θ) id (rungGrid o θ)
      (distanceOf (side i)) := by
  have s := anchor_scheme δ u a v h
  have m := s.grid.comp (edges_start _ (boxNear o θ))
  have b := (spacing L).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  refine ⟨lengthBill θ,rung_series _ (sub_pos.mpr v),?_⟩
  filter_upwards [s.nearby.eventually (sizes_near h),edges_live _ _,m.eventually b,
    allowance_bound m,(s.grid.comp s.target).eventually b] with e c y j z f
  exact length_bound o a v i c y j.le z f.le

theorem side_limit (L : Period) (i : Axis) :
    Tendsto (side i) (approach thermalNode L) (𝓝 (L i)) :=
  tendsto_pi_nhds.mp (show Tendsto lengths (approach thermalNode L) (𝓝 L) from
    (tendsto_comap_iff.mp (show Tendsto id (approach (thermalNode (R:=1)) L) (approach thermalNode L) from tendsto_id)).snd_nhds) i

end YMCS.Marked.Refinement
end

end

-- RefineSwitch
section
/-! The allowance for discarded histories also works with a moving next geometry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {g r : ℝ} {c : FirstOffsets} {b : WordOffsets} {R' P' : Selection}

lemma edge_transfer {I Y : Type} {l : Filter I} {Q : I → Mesh 1} {V : I → Y → Prop}
    {U : Y → ℕ → I} {D E : I → I → ℝ} (w : edgeRate l V Q U E)
    (h : ∀ᶠ e in edges l V, D e.1 (targetAt Q U e) ≤ E e.1 (targetAt Q U e) +
      Assembly.allowance (ladderIndex (Q e.1))) :
    edgeRate l V Q U D := by
  obtain ⟨c,u,p⟩ := w
  refine ⟨_,u.add allowance_sum,?_⟩
  filter_upwards [h,p] with i d f
  exact d.trans (add_le_add_left f _)

lemma moving_scales {I : Type} {l : Filter I} {Q V : I → Mesh 1}
    (x : Tendsto Q l (approach thermalNode L))
    (d : ∀ i, (V i).a = (ladderUnit (ladderIndex (Q i))).a) :
    Comparable l (fun i => (Q i).a) (fun i => (V i).a) := by
  have z := old_length x
  refine ⟨4,?_⟩
  filter_upwards [z.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2<1)),
    z.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with i b c
  rw [d]
  exact next_spacing _ b c

theorem switch_local (r : Reliable k R) (s : Reliable k P)
    (r' : Reliable k R') (s' : Reliable k P') (u : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1)
    (w : localRates δ o θ k R' P' 0 0) : localRates δ o θ k R P 0 0 := by
  constructor
  · intro L h
    have m := anchor_scheme δ u a v h
    have x := m.grid.comp (edges_start _ (boxNear o θ))
    have y := m.grid.comp m.target
    refine edge_transfer (w.1 L h) ?_
    have z := Fast.cost x (first_small r s r' s' h x y (moving_scales x fun _ => rfl))
    simpa only [Complex.norm_real,Real.norm_eq_abs,firstGap,firstError,
      Pi.zero_apply,Function.comp_apply,id_eq] using z
  intro n hn p X h
  have m := marked_scheme (X:=X) δ u a v h.1
  have x := m.grid.comp (edges_start _ (sitesNear o θ))
  have y := m.grid.comp m.target
  have z := gap_small (w:=Prod.fst) (v:=targetAt Observation.grid (rungObs o θ))
    r r r' r' h.1 h.1 (by omega : 0 < n) x y
    (moving_scales x fun _ => rfl) p
  exact edge_transfer (w.2 n hn p X h) (Fast.cost x z)

theorem local_iff (r : Reliable k R) (s : Reliable k P)
    (r' : Reliable k R') (s' : Reliable k P') (u : 1 < o.val)
    (a : 0 ≤ θ) (v : θ < 1) :
    localRates δ o θ k R P 0 0 ↔ localRates δ o θ k R' P' 0 0 :=
  ⟨switch_local r' s' r s u a v,switch_local r s r' s' u a v⟩

end YMCS.Marked.Refinement
end

end

-- RefineDifferences
section
/-! Iterated centered time differences of reflection pairs preserve the Hankel identity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

structure Line (N : Shape) where
  front : ℤ → Field N → ℂ
  back : ℤ → Field N → ℂ
  cf : ∀ i, Continuous (front i)
  cb : ∀ i, Continuous (back i)

variable {A : Line N}

def Line.delta (A : Line N) : Line N where
  front i U := A.front (i-1) U - A.front (i+1) U
  back i U := A.back (i-1) U - A.back (i+1) U
  cf _ := (A.cf _).sub (A.cf _)
  cb _ := (A.cb _).sub (A.cb _)

def Line.iter (A : Line N) : ℕ → Line N
  | 0 => A
  | h+1 => (A.iter h).delta

def Line.entry (A : Line N) (β : ℝ) (k : ℤ) (i j : ℤ) := bil β k (A.front i) (A.back j)
def Line.sq (A : Line N) (β : ℝ) (k : ℤ) (i : ℤ) := (A.entry β k i i).re

def Hankel (A : Line N) (β : ℝ) (k : ℤ) :=
  ∀ i j s : ℤ, A.entry β k i j = A.entry β k (i+s) (j-s)

def Admits (e : (N 2).val = r+1+r+1) (A : Line N) (u d : ℤ) :=
  ∀ i : ℤ, u-d ≤ i → i ≤ u+d → MirrorPair e (A.front i) (A.back i)

lemma Admits.shrink (w : Admits e A u d) {i t : ℤ} (b : u-d ≤ i-t) (c : i+t ≤ u+d) :
    Admits e A i t :=
  fun _ p q => w _ (by omega) (by omega)

lemma Admits.delta (w : Admits e A u d) : Admits e A.delta u (d-1) :=
  fun i b c => (w (i-1) (by omega) (by omega)).sub (w (i+1) (by omega) (by omega))

lemma Admits.iter (w : Admits e A u d) (h : ℕ) : Admits e (A.iter h) u (d-h) := by
  induction h with
  | zero => simpa only [Nat.cast_zero,sub_zero,Line.iter] using w
  | succ h ih =>
    rw [Line.iter,show d-↑(h+1) = d-(h:ℤ)-1 by omega]
    exact ih.delta

lemma delta_entry (A : Line N) (β : ℝ) (k : ℤ) (i j : ℤ) :
    A.delta.entry β k i j =
      A.entry β k (i-1) (j-1) - A.entry β k (i-1) (j+1) -
      (A.entry β k (i+1) (j-1) - A.entry β k (i+1) (j+1)) := by
  simp only [Line.entry,Line.delta]
  have c : Continuous (fun U => A.back (j-1) U - A.back (j+1) U) := A.delta.cb j
  rw [bil_sub_left β k (A.cf _) (A.cf _) c,
    bil_sub_right β k (A.cf _) (A.cb _) (A.cb _),
    bil_sub_right β k (A.cf _) (A.cb _) (A.cb _)]

lemma Hankel.delta (w : Hankel A β k) : Hankel A.delta β k := by
  intro i j s
  rw [delta_entry,delta_entry]
  simp only [w (i-1) (j-1) s,w (i-1) (j+1) s,w (i+1) (j-1) s,w (i+1) (j+1) s]
  ring_nf

lemma Hankel.iter (w : Hankel A β k) (h : ℕ) : Hankel (A.iter h) β k := by
  induction h with
  | zero => exact w
  | succ h ih => exact ih.delta

end YMCS.Marked.Refinement
end

end

-- RefinePositive
section
/-! Reflection positivity amplifies the second difference by four on every doubling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}
variable {A : Line N}

lemma Admits.form (w : Admits e A u d) (g : 0 ≤ β) (k : ℤ)
    {J : Type} [Fintype J] (t : J → ℤ) (z : ∀ i, u-d ≤ t i ∧ t i ≤ u+d) :
    formPositive (fun i j => A.entry β k (t i) (t j)) :=
  link_form e g k (fun i => A.front (t i)) (fun i => A.back (t i)) (fun _ => A.cf _)
    (fun _ => A.cb _) (fun i => (w _ (z i).1 (z i).2).early)
    (fun i => (w _ (z i).1 (z i).2).image)

lemma Admits.nonnegative (w : Admits e A u d) (g : 0 ≤ β) (k : ℤ) (p : 0 ≤ d) :
    0 ≤ A.sq β k u :=
  (Complex.nonneg_iff.mp (diag_pos
    (w.form g k (fun _ : Unit => u) (fun _ => by constructor <;> omega)) ())).1

lemma Hankel.mid (f : Hankel A β k) {i j z : ℤ} (b : i+j=2*z) :
    (A.entry β k i j).re = A.sq β k z := by
  rw [f i j (z-i),show i+(z-i)=z by omega,show j-(z-i)=z by omega]
  rfl

lemma Hankel.delta_sq (f : Hankel A β k) (i : ℤ) :
    A.delta.sq β k i = rise (A.sq β k) i 1 := by
  rw [Line.sq,delta_entry,Complex.sub_re,Complex.sub_re,Complex.sub_re,
    f.mid (z:=i) (i:=i-1) (j:=i+1) (by omega),
    f.mid (z:=i) (i:=i+1) (j:=i-1) (by omega)]
  unfold rise Line.sq
  ring

lemma Hankel.grow (f : Hankel A β k) (g : 0 ≤ β) (h : Admits e A u (2*v)) (b : 0 ≤ v) :
    4*rise (A.sq β k) u v ≤ rise (A.sq β k) u (2*v) := by
  let t : Fin 3 → ℤ := fun i => u + (2*i.val - 2 : ℤ)*v
  have z : ∀ i : Fin 3, u-2*v ≤ t i ∧ t i ≤ u+2*v := by
    intro i
    fin_cases i <;> norm_num [t] <;> omega
  apply rise_double (h.form g k t z)
  intro i j
  apply f.mid
  unfold t
  ring

theorem Hankel.dilate (f : Hankel A β k) (g : 0 ≤ β) (j : ℕ)
    (w : Admits e A u (2^j)) :
    (4:ℝ)^j * A.delta.sq β k u ≤ rise (A.sq β k) u (2^j) := by
  induction j with
  | zero => simp only [pow_zero,one_mul,f.delta_sq,le_refl]
  | succ j ih =>
    rw [pow_succ' (2:ℤ)] at w ⊢
    have p : (0:ℤ) ≤ 2^j := by positivity
    have i := ih (w.shrink (by omega) (by omega))
    rw [pow_succ' (4:ℝ),mul_assoc]
    exact (mul_le_mul_of_nonneg_left i (by norm_num)).trans (f.grow g w p)

end YMCS.Marked.Refinement
end

end

-- RefinePowers
section
/-! All-order discrete time regularity from a single uniform bound on reflected squares. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}
variable {A : Line N}

lemma room_power (w : Admits e A u ((h:ℤ)*2^j)) :
    Admits e (A.iter h) u 0 := by
  have b : (1:ℤ) ≤ 2^j := one_le_pow₀ (by decide)
  have c : (h:ℤ) ≤ h*2^j := le_mul_of_one_le_right (by positivity) b
  exact (w.iter h).shrink (by omega) (by omega)

theorem energy_decay (f : Hankel A β k) (g : 0 ≤ β) (z : ∀ i, A.sq β k i ≤ B)
    (j h : ℕ) (w : Admits e A u ((h:ℤ)*2^j)) :
    ((4:ℝ)^j)^h * (A.iter h).sq β k u ≤ 2^h * B := by
  induction h generalizing u with
  | zero => simpa only [pow_zero,one_mul,Line.iter] using z u
  | succ h ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at w
    have b : (1:ℤ) ≤ 2^j := one_le_pow₀ (by decide)
    have c : (h:ℤ) ≤ h*2^j := le_mul_of_one_le_right (by positivity) b
    have l := ih (u:=u-2^j) (w.shrink (by omega) (by omega))
    have r := ih (u:=u+2^j) (w.shrink (by omega) (by omega))
    have v : Admits e (A.iter h) u (2^j) := (w.iter h).shrink (by omega) (by omega)
    have q := (f.iter h).dilate g j v
    have p := v.nonnegative g k (by omega)
    have t := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ((4:ℝ)^j)^h)
    rw [pow_succ,pow_succ (2:ℝ),Line.iter,mul_assoc]
    unfold rise at t
    have m := mul_nonneg (by positivity : 0 ≤ ((4:ℝ)^j)^h) p
    linarith only [l,r,m,t]

def deltaTime (F : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => F
  | h+1 => fun i => deltaTime F h (i-1) - deltaTime F h (i+1)

lemma delta_bil {G : Field N → ℂ} (a : Continuous G) (A : Line N)
    (β : ℝ) (k : ℤ) (h : ℕ) (i : ℤ) :
    deltaTime (fun t => bil β k (A.front t) G) h i = bil β k ((A.iter h).front i) G := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    simp only [deltaTime,ih,Line.iter]
    exact (bil_sub_left β k ((A.iter h).cf _) ((A.iter h).cf _) a).symm

theorem mixed_decay (f : Hankel A β k) (g : 0 ≤ β) (z : ∀ i, A.sq β k i ≤ B)
    {F G : Field N → ℂ} (a : MirrorPair e F G) (y : (bil β k F G).re ≤ C)
    (j h : ℕ) (w : Admits e A u ((h:ℤ)*2^j)) :
    ((4:ℝ)^j)^h * ‖deltaTime (fun t => bil β k (A.front t) G) h u‖^2 ≤
      2^h * B * C := by
  have r := room_power w
  have m := MirrorPair.cauchy g k (r u (by omega) (by omega)) a
  have q : 0 ≤ (bil β k F G).re :=
    (Complex.nonneg_iff.mp (diag_pos
      (link_form e g k (fun _ : Unit => F) (fun _ => G) (fun _ => a.left)
        (fun _ => a.right) (fun _ => a.early) (fun _ => a.image)) ())).1
  have p := energy_decay f g z j h w
  rw [delta_bil a.right]
  refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ ((4:ℝ)^j)^h)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul p y q ((mul_nonneg (by positivity) (r.nonnegative g k le_rfl)).trans p)

end YMCS.Marked.Refinement
end

end

-- RefineCentered
section
/-! Uniform signed centered moments, including every coincidence, without a variation ratio. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

def heatEnvelope (n : ℕ) (B : ℝ) (s : ℕ) := |heatFee (n+1) ^ s * baseBound (n+1) B|

def centeredBill (n : ℕ) (B : ℝ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powerset, heatEnvelope n B S.card *
    ∏ _i ∈ univ \ S, heatEnvelope n B 1

lemma measured_mean (w : Wide N) (s : Products β k N (n+1) B) (a : 0 < β)
    (x : Site N) (p : Label) : ‖target β k p x‖ ≤ heatEnvelope n B 1 := by
  have h := raw_clover_bound w s a (Nat.succ_pos n) (by omega : 1 ≤ n+1)
    (fun _ => x) (fun _ => p)
  simpa only [target,Fin.prod_univ_one,heatEnvelope] using h.trans (le_abs_self _)

theorem centered_heat (w : Wide N) (s : Products β k N (n+1) B) (a : 0 < β)
    (x : Fin n → Site N) (p : Fin n → Label) :
    ‖prodMean β k (fun i U => Y β U (x i) (p i) - target β k (p i) (x i))‖ ≤
      centeredBill n B := by
  rw [add_const (fun i U => Y β U (x i) (p i)) (fun _ => Y_continuous _ _ _),
    assemble,Complex.ofReal_one,one_pow,one_pow,mul_one]
  refine (norm_sum_le _ _).trans (sum_le_sum fun S _ => ?_)
  rw [norm_mul,norm_prod]
  have y : S.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ S
  have y' : Fintype.card S ≤ n+1 := by rw [Fintype.card_coe]; omega
  have t := raw_clover_bound w s a (Nat.succ_pos n) y'
    (x ∘ slots S) (p ∘ slots S)
  have t₀ : ‖prodMean β k ((fun i U => Y β U (x i) (p i)) ∘ slots S)‖ ≤ heatEnvelope n B S.card := by
    unfold heatEnvelope
    rw [← Fintype.card_coe]
    exact t.trans (le_abs_self _)
  refine mul_le_mul t₀ ?_ (by positivity) (abs_nonneg _)
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_neg]
    exact measured_mean w s a _ _

lemma array_cost (q : Mesh 1)
    (p : Fin n → Label) (x : Fin n → Site N) (k : ℤ) :
    q.a^(3*n) * ‖Torus.expectation (beta 1 q.a) k (Stencil.array q.a k p x x)‖ =
      ‖prodMean (beta 1 q.a) k (fun i U => Y (beta 1 q.a) U (x i) (p i) -
        target (beta 1 q.a) k (p i) (x i))‖ := by
  unfold Stencil.array
  simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    LocalPhase.expect_div,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le]
  rw [mul_div_cancel₀ _ (pow_pos q.pos _).ne']
  rfl

theorem uniform_centered (k : ℤ) (e : L ∈ sizes) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (p : Fin n → Label) (x : Fin n → Site q.sides),
        q.a^(3*n) * ‖Torus.expectation (beta 1 q.a) k (Stencil.array q.a k p x x)‖ ≤ C := by
  obtain ⟨B,_,h₀⟩ := all_products k e (Nat.succ_pos n)
  refine ⟨|centeredBill n B|+1,by positivity,?_⟩
  filter_upwards [h₀,wide_eventually e] with q s w p x
  rw [array_cost q]
  exact (centered_heat w s (beta_pos q) x p).trans ((le_abs_self _).trans (lt_add_one _).le)

end YMCS.Marked.Refinement
end

end

-- RefineSquares
section
/-! A uniform signed bound for the input squares of the reflection argument. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

def trajectory (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) :
    Line N where
  front i := LinkRP.word a β k p (later x i)
  back i := farWord a β k p (later x i)
  cf _ := word_cont _ _ _ _ _
  cb _ := continuous_const.mul (word_cont _ _ _ _ _)

lemma trajectory_hankel (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N) :
    Hankel (trajectory a β k p x) β k :=
  fun i j s => cross_move a β k p x p x i j s

lemma trajectory_room (e : (N 2).val = r+1+r+1) (a β : ℝ) (k : ℤ)
    (p : Fin n → Label) (v : roomFor r x u d) :
    Admits e (trajectory a β k p x) u d :=
  fun i b c => word_pair e a β k p (v i b c)

def squareCap (q : Mesh 1) (k : ℤ) (n : ℕ) (C : ℝ) :=
  ∀ (p : Fin n → Label) (x : Fin n → Site q.sides),
    (crossed q.a (beta 1 q.a) k p x p x).re ≤ C / (q.a^(3*n))^2

theorem uniform_squares (k : ℤ) (e : L ∈ sizes) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in approach thermalNode L, squareCap q k n C := by
  obtain ⟨C,b,h⟩ := uniform_centered k e (n+n)
  refine ⟨C,b,?_⟩
  filter_upwards [h] with q z p x
  rw [le_div_iff₀ (pow_pos (pow_pos q.pos _) _),mul_comm,crossed_array]
  refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _)).trans ?_
  rw [norm_mul,sign_norm,one_mul,← pow_mul,show 3*n*2 = 3*(n+n) by omega]
  exact z _ _

end YMCS.Marked.Refinement
end

end

-- RefineSmoothing
section
/-! Uniform high order differences for actual mixed reflected signed clover observables. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

def response (q : Mesh 1) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site q.sides)
    (s : Fin m → Label) (y : Fin m → Site q.sides) (t : ℤ) :=
  crossed q.a (beta 1 q.a) k p (later x t) s y

lemma mixed_estimate (v : squareCap q k n B) (z : squareCap q k m C)
    {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
    (p : Fin n → Label) (s : Fin m → Label)
    (e : (q.sides 2).val = r+1+r+1) (i : insideCut r y)
    (w : roomFor r x u ((h:ℤ)*2^j)) :
    ((4:ℝ)^j)^h * ‖deltaTime (response q k p x s y) h u‖^2 ≤
      2^h * (B / (q.a^(3*n))^2) * (C / (q.a^(3*m))^2) :=
  mixed_decay (trajectory_hankel q.a (beta 1 q.a) k p x) (beta_pos q).le
    (fun t => v p (later x t)) (word_pair e q.a (beta 1 q.a) k s i)
    (z s y) j h (trajectory_room e _ _ _ _ w)

def timeBound (k : ℤ) (n m : ℕ) (C : ℝ) (q : Mesh 1) :=
  ∀ {r : ℕ}, (q.sides 2).val = r+1+r+1 →
    ∀ (p : Fin n → Label) (x : Fin n → Site q.sides)
      (s : Fin m → Label) (y : Fin m → Site q.sides), insideCut r y →
    ∀ u : ℤ, ∀ h j : ℕ, roomFor r x u ((h:ℤ)*2^j) →
      ((2:ℝ)^j)^h * (q.a^(3*(n+m))) * ‖deltaTime (response q k p x s y) h u‖ ≤
        2^h * C

theorem time_bound (b : 0 < B) (c : 0 < C)
    (v : squareCap q k n B) (z : squareCap q k m C) :
    timeBound k n m (B+C) q := by
  intro r e p x s y i u h j w
  have g := mixed_estimate v z p s e i w
  have l := pow_pos q.pos (3*n)
  have t := pow_pos q.pos (3*m)
  have f := mul_le_mul_of_nonneg_left g (sq_nonneg (q.a^(3*(n+m))))
  have A : (q.a^(3*(n+m)))^2 * (2^h * (B / (q.a^(3*n))^2) * (C / (q.a^(3*m))^2)) =
      2^h * (B*C) := by
    rw [Nat.mul_add,pow_add]
    field_simp
  rw [A] at f
  have H : (((2:ℝ)^j)^h)^2 = ((4:ℝ)^j)^h := by
    rw [← pow_mul,mul_comm h, pow_mul,← pow_mul (2:ℝ) j 2,mul_comm j,pow_mul (2:ℝ) 2 j]
    norm_num
  have J : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,H,mul_pow]
  refine le_trans (le_trans (le_of_eq ?_) f) (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · ring
  · exact le_self_pow₀ J (by decide)
  · nlinarith [sq_nonneg (B-C)]

theorem signed_smoothing (k : ℤ) (e : L ∈ sizes) (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in approach thermalNode L, timeBound k n m C q := by
  obtain ⟨B,b,s⟩ := uniform_squares k e n
  obtain ⟨C,c,t⟩ := uniform_squares k e m
  exact ⟨_,add_pos b c,(s.and t).mono fun _ h => time_bound b c h.1 h.2⟩

end YMCS.Marked.Refinement
end

end

-- RefinePhysical
section
/-! The rescaled differences decay in fixed physical clearance. No positivity of the density is used. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = r+1+r+1} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {ρ : ℝ}

lemma remove_scale {X : ℝ} {q : Mesh 1} (b : 0 ≤ X) (a : 0 < q.a) (d : 0 < ρ)
    (z : ρ ≤ (2:ℝ)^j*q.a)
    (e : ((2:ℝ)^j)^(n+h) * q.a^n * X ≤ 2^(n+h) * C) :
    X ≤ (2/ρ)^(n+h) * C * q.a^h := by
  have w := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.le z (n+h)) b
  have u := mul_le_mul_of_nonneg_right e (pow_nonneg a.le h)
  have t : ρ^(n+h)*X ≤ 2^(n+h)*C*q.a^h := by
    refine w.trans (le_trans (le_of_eq ?_) u)
    rw [mul_pow,pow_add q.a]
    ring
  rw [div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (pow_pos d _),mul_comm X]
  exact t

theorem timeBound.interior (b : timeBound k n m C q) (d : 0 < ρ)
    (z : ρ ≤ (2:ℝ)^j*q.a) (e : (q.sides 2).val = r+1+r+1)
    (p : Fin n → Label) {x : Fin n → Site q.sides}
    (s : Fin m → Label) {y : Fin m → Site q.sides} (i : insideCut r y)
    (w : roomFor r x u (((3*(n+m)+h:ℕ):ℤ)*2^j)) :
    ‖deltaTime (response q k p x s y) (3*(n+m)+h) u‖ ≤
      (2/ρ)^(3*(n+m)+h)*C*q.a^h :=
  remove_scale (norm_nonneg _) q.pos d z (b e p x s y i u _ j w)

theorem two_point_difference (k : ℤ) (l : L ∈ sizes) {ρ : ℝ} (d : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ r j : ℕ,
      (q.sides 2).val = r+1+r+1 → ρ ≤ (2:ℝ)^j*q.a →
      ∀ (p : Fin 1 → Label) (x : Fin 1 → Site q.sides)
        (s : Fin 1 → Label) (y : Fin 1 → Site q.sides),
        insideCut r y → ∀ u, roomFor r x u (7*2^j) →
        ‖deltaTime (response q k p x s y) 7 u‖ ≤ C*q.a := by
  obtain ⟨C,t,z⟩ := signed_smoothing k l 1 1
  refine ⟨(2/ρ)^7*C,by positivity,?_⟩
  filter_upwards [z] with q b r j e a p x s y i u w
  simpa only [pow_one] using b.interior (h:=1) d a e p s i (x:=x) (u:=u) w

end YMCS.Marked.Refinement
end

end

-- RefineSteps
section
/-! Discrete estimates for reconstructing a time series from sparse measurements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {f g : ℕ → ℝ} {b w i j M h : ℕ} {ε K : ℝ}

def forward (f : ℕ → ℝ) (i : ℕ) := f (i+1) - f i

def bracket (f : ℕ → ℝ) (M w : ℕ) (ε : ℝ) :=
  ∀ i, i+w ≤ M →
    (∃ s, i ≤ s ∧ s ≤ i+w ∧ f s ≤ ε) ∧
    (∃ t, i ≤ t ∧ t ≤ i+w ∧ -ε ≤ f t)

lemma increment_lower (p : i < j) (d : ∀ t, i ≤ t → t < j → K < forward f t) :
    ((j-i:ℕ):ℝ)*K < f j - f i := by
  have b : 0 < j-i := by omega
  have s : ∑ _t ∈ range (j-i), K < ∑ t ∈ range (j-i), forward f (i+t) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr b.ne') fun t ht =>
      d _ (by omega) (by have := mem_range.mp ht; omega)
  have a := sum_range_sub (fun t => f (i+t)) (j-i)
  rw [sum_const,card_range,nsmul_eq_mul] at s
  simp only [forward,add_assoc] at s
  rw [a,Nat.add_sub_of_le p.le,add_zero] at s
  exact s

lemma small_step (x : 0 < w) (y : i+w ≤ j) (c : 0 ≤ ε) (a : -ε ≤ f i) (b : f j ≤ ε) :
    ∃ t, i ≤ t ∧ t < j ∧ forward f t ≤ 2*ε/w := by
  by_contra! v
  have h := increment_lower (by omega : i < j) v
  have d : (w:ℝ) ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast (by omega : w ≤ j-i)
  have u : 2*ε = w*(2*ε/w) := (mul_div_cancel₀ _ (by positivity : (w:ℝ) ≠ 0)).symm
  linarith only [a,b,h,u,mul_le_mul_of_nonneg_right d (by positivity : 0 ≤ 2*ε/w)]

lemma bracket.neg (u : bracket f M w ε) : bracket (fun t => -f t) M w ε := by
  intro i h
  obtain ⟨⟨s,k,r,a⟩,⟨t,p,q,b⟩⟩ := u i h
  exact ⟨⟨t,p,q,by linarith⟩,⟨s,k,r,by linarith⟩⟩

lemma bracket.down (u : bracket f M w ε) (c : 0 ≤ ε) (x : 0 < w) (d : i+3*w ≤ M) :
    ∃ t, i ≤ t ∧ t ≤ i+3*w ∧ forward f t ≤ 2*ε/w := by
  obtain ⟨a,l,r,b⟩ := (u i (by omega)).2
  obtain ⟨z,p,q,e⟩ := (u (i+2*w) (by omega)).1
  obtain ⟨t,m,n,h⟩ := small_step x (by omega : a+w ≤ z) c b e
  exact ⟨t,by omega,by omega,h⟩

lemma bracket.advance (u : bracket f M w ε) (c : 0 ≤ ε) (x : 0 < w) :
    bracket (forward f) M (3*w) (2*ε/w) := by
  intro i d
  obtain ⟨t,a,b,h⟩ := u.neg.down c x d
  refine ⟨u.down c x d,t,a,b,?_⟩
  unfold forward at *
  linarith

end YMCS.Marked.Refinement
end

end

-- RefineBracket
section
/-! The discrete interpolation error uses only a bound on the highest forward difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {f g : ℕ → ℝ} {b w i j M h : ℕ} {ε K : ℝ}

lemma forward_bound (p : i ≤ j) (q : j ≤ M) (d : ∀ t ≤ M, |forward f t| ≤ K) :
    |f j - f i| ≤ ((j-i:ℕ):ℝ)*K := by
  have a := sum_range_sub (fun t => f (i+t)) (j-i)
  rw [Nat.add_sub_of_le p,add_zero] at a
  rw [← a]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have c : ∑ _t ∈ range (j-i), K = ((j-i:ℕ):ℝ)*K := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [← c]
  apply sum_le_sum
  intro t ht
  have b := mem_range.mp ht
  simpa only [forward,add_assoc] using d (i+t) (by omega)

lemma local_variation (d : ∀ t ≤ M, |forward f t| ≤ K) (a : b ≤ i) (p : i ≤ b+w)
    (z : b ≤ j) (u : j ≤ b+w) (y : b+w ≤ M) : |f j - f i| ≤ w*K := by
  have x := (abs_nonneg _).trans (d 0 (by omega))
  rcases le_total i j with h|h
  · refine (forward_bound h (by omega) d).trans (mul_le_mul_of_nonneg_right ?_ x)
    exact_mod_cast (by omega : j-i ≤ w)
  rw [abs_sub_comm]
  refine (forward_bound h (by omega) d).trans (mul_le_mul_of_nonneg_right ?_ x)
  exact_mod_cast (by omega : i-j ≤ w)

lemma bracket.control (t : bracket f M w ε) (p : w ≤ M)
    (d : ∀ i ≤ M, |forward f i| ≤ K) (z : j ≤ M) : |f j| ≤ ε + w*K := by
  let b := min j (M-w)
  have x : b+w ≤ M := by unfold b; omega
  have y : b ≤ j := min_le_left _ _
  have u : j ≤ b+w := by unfold b; omega
  obtain ⟨⟨s,p₁,p₂,p₃⟩,⟨r,q₁,q₂,q₃⟩⟩ := t b x
  have l := abs_le.mp (local_variation d p₁ p₂ y u x)
  have h := abs_le.mp (local_variation d q₁ q₂ y u x)
  rw [abs_le]
  constructor <;> linarith

def forwardN (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => f
  | h+1 => forwardN (forward f) h

theorem bracket.approx (t : bracket f M w ε) (p : 0 < w) (c : 0 ≤ ε)
    (a : 3^h*w ≤ M) (d : ∀ i ≤ M, |forwardN f h i| ≤ K) (z : j ≤ M) :
    |f j| ≤ sampleA h * ε + sampleB h * K * (w:ℝ)^h := by
  induction h generalizing f ε w j with
  | zero => simpa [forwardN,sampleA,sampleB] using d j z
  | succ h ih =>
    have y : w ≤ M := (le_mul_of_one_le_left (by omega : 0 ≤ w)
      (one_le_pow₀ (by decide : 1 ≤ (3:ℕ)) (n:=h+1))).trans a
    have k (i : ℕ) (e : i ≤ M) := ih (t.advance c p) (by omega) (by positivity)
      (by rwa [pow_succ,mul_assoc] at a) d e
    refine (t.control y k z).trans_eq ?_
    rw [sampleA,sampleB,Nat.cast_mul,Nat.cast_ofNat,mul_pow,pow_succ]
    field_simp
    ring

end YMCS.Marked.Refinement
end

end

-- RefineSampling
section
/-! Recover an entire parity interval of a complex signal from sparse time samples. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {F G : ℤ → ℂ} {f : ℕ → ℝ} {w i j M h : ℕ} {ε K : ℝ}
variable {s : ℤ}

lemma forwardN_succ (f : ℕ → ℝ) (h : ℕ) :
    forwardN f (h+1) = forward (forwardN f h) := by
  induction h generalizing f with
  | zero => rfl
  | succ h ih => exact ih (forward f)

def atTime (s : ℤ) (i : ℕ) := s-2*i

def sampled (F : ℤ → ℂ) (s : ℤ) (M w : ℕ) (ε : ℝ) :=
  ∀ i, i+w ≤ M → ∃ j, i ≤ j ∧ j ≤ i+w ∧ ‖F (atTime s j)‖ ≤ ε

def limited (F : ℤ → ℂ) (s : ℤ) (M h : ℕ) (K : ℝ) :=
  ∀ i ≤ M, ‖deltaTime F h (atTime s i - h)‖ ≤ K

lemma forward_time (P : ℂ →L[ℝ] ℝ) (F : ℤ → ℂ) (s : ℤ) (h i : ℕ) :
    forwardN (fun j => P (F (atTime s j))) h i = P (deltaTime F h (atTime s i - h)) := by
  induction h generalizing i with
  | zero => simp only [forwardN,deltaTime,Nat.cast_zero,sub_zero]
  | succ h ih =>
    rw [forwardN_succ,forward,ih,ih,← map_sub]
    simp only [deltaTime]
    rw [show atTime s (i+1) - ↑h = atTime s i - ↑(h+1) - 1 by unfold atTime; omega,
      show atTime s i - ↑h = atTime s i - ↑(h+1) + 1 by omega]

lemma sampled.project (p : sampled F s M w ε) (t : 0 < w) (c : 0 ≤ ε)
    (a : 3^h*w ≤ M) (u : limited F s M h K) (d : i ≤ M)
    (P : ℂ →L[ℝ] ℝ) (r : ∀ z, |P z| ≤ ‖z‖) :
    |P (F (atTime s i))| ≤ sampleA h * ε + sampleB h * K * (w:ℝ)^h := by
  have b : bracket (fun j => P (F (atTime s j))) M w ε := by
    intro j y
    obtain ⟨z,l,q,g⟩ := p _ y
    have e := abs_le.mp ((r _).trans g)
    exact ⟨⟨z,l,q,e.2⟩,z,l,q,e.1⟩
  refine b.approx t c a (fun j y => ?_) d
  rw [forward_time]
  exact (r _).trans (u j y)

theorem sampled.recover (p : sampled F s M w ε) (t : 0 < w) (c : 0 ≤ ε)
    (a : 3^h*w ≤ M) (u : limited F s M h K) (d : i ≤ M) :
    ‖F (atTime s i)‖ ≤ 2*(sampleA h * ε + sampleB h * K * (w:ℝ)^h) := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (p.project t c a u d Complex.reCLM Complex.abs_re_le_norm)
    (p.project t c a u d Complex.imCLM Complex.abs_im_le_norm))

lemma deltaTime_sub (F G : ℤ → ℂ) (h : ℕ) (u : ℤ) :
    deltaTime (fun i => F i-G i) h u = deltaTime F h u - deltaTime G h u := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    simp only [deltaTime,ih]
    ring

lemma limited.sub {D : ℝ} (p : limited F s M h K) (v : limited G s M h D) :
    limited (fun i => F i-G i) s M h (K+D) := by
  intro j d
  rw [deltaTime_sub]
  exact (norm_sub_le _ _).trans (add_le_add (p j d) (v j d))

end YMCS.Marked.Refinement
end

end

-- RefineStride
section
/-! A change of integer time stride costs exactly one factor of the stride in each difference bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

variable {F G : ℤ → ℂ} {f : ℕ → ℝ} {w i j M h : ℕ} {ε K : ℝ}
variable {s : ℤ}

def wideDelta (d : ℕ) (F : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => F
  | h+1 => fun i => wideDelta d F h (i-d) - wideDelta d F h (i+d)

def stretch (F : ℤ → ℂ) (d : ℕ) (b t : ℤ) := F (b+d*t)

lemma stretch_delta (F : ℤ → ℂ) (d : ℕ) (b : ℤ) (h : ℕ) (u : ℤ) :
    deltaTime (stretch F d b) h u = wideDelta d F h (b+d*u) := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    simp only [deltaTime,ih,wideDelta]
    ring_nf

lemma wide_commute (F : ℤ → ℂ) (h d : ℕ) (u : ℤ) :
    wideDelta d F h (u-1) - wideDelta d F h (u+1) =
      wideDelta d (fun v => F (v-1) - F (v+1)) h u := by
  induction h generalizing u with
  | zero => rfl
  | succ h ih =>
    simp only [wideDelta]
    rw [← ih (u-d),← ih (u+d)]
    ring_nf

lemma delta_more (F : ℤ → ℂ) (h : ℕ) :
    deltaTime (fun t => F (t-1) - F (t+1)) h = deltaTime F (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    funext i
    change deltaTime (fun t => F (t-1) - F (t+1)) h (i-1) - deltaTime (fun t => F (t-1) - F (t+1)) h (i+1) =
      deltaTime F (h+1) (i-1) - deltaTime F (h+1) (i+1)
    rw [ih]

lemma wide_one {u : ℤ} {d : ℕ}
    (a : ∀ v : ℤ, u-d ≤ v → v ≤ u+d → ‖F (v-1) - F (v+1)‖ ≤ K) :
    ‖F (u-d) - F (u+d)‖ ≤ (d:ℝ)*K := by
  induction d generalizing u with
  | zero => simp
  | succ d ih =>
    have g := a (u-d) (by omega) (by omega)
    have b := ih (u:=u+1) (fun i l r => a i (by omega) (by omega))
    rw [show u - ↑(d+1) = u-d-1 by omega,show u + ↑(d+1) = u+1+d by omega,
      Nat.cast_succ,add_mul,one_mul,add_comm ((d:ℝ)*K)]
    rw [show u+1-d = u-d+1 by omega] at b
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add g b)

theorem wide_control {u : ℤ} (d h : ℕ)
    (a : ∀ v : ℤ, u-d*h ≤ v → v ≤ u+d*h → ‖deltaTime F h v‖ ≤ K) :
    ‖wideDelta d F h u‖ ≤ (d:ℝ)^h*K := by
  induction h generalizing F u with
  | zero => simpa [wideDelta,deltaTime] using a u (by simp) (by simp)
  | succ h ih =>
    simp only [wideDelta]
    rw [pow_succ',mul_assoc]
    apply wide_one
    intro v l r
    rw [wide_commute]
    refine ih (u:=v) ?_
    intro t b c
    rw [delta_more]
    simp only [Nat.cast_succ,mul_add,mul_one] at a
    exact a t (by omega) (by omega)

end YMCS.Marked.Refinement
end

end

-- RefineTrack
section
/-! Measurements inside one reflected interval, with a separate stride and offset on each mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

structure Track (q : Mesh 1) (n m : ℕ) where
  r : ℕ
  even : (q.sides 2).val = r+1+r+1
  p : Fin n → Label
  x : Fin n → Site q.sides
  s : Fin m → Label
  y : Fin m → Site q.sides
  other : insideCut r y
  stride : ℕ
  pos : 0 < stride
  offset : ℤ

def Track.signal (A : Track q n m) (k : ℤ) : ℤ → ℂ :=
  stretch (response q k A.p A.x A.s A.y) A.stride A.offset

def Track.clear (A : Track q n m) (ρ : ℝ) (M h : ℕ) :=
  ∃ j : ℕ, ρ ≤ (2:ℝ)^j*q.a ∧ roomFor A.r A.x A.offset
    (2*A.stride*(M+h:ℤ)+(h:ℤ)*2^j)

lemma Track.window (A : Track q n m) (z : A.clear ρ M h) :
    ∃ j : ℕ, ρ ≤ (2:ℝ)^j*q.a ∧ ∀ i ≤ M, ∀ t : ℤ,
      A.offset + A.stride*(atTime 0 i - h) - A.stride*h ≤ t →
      t ≤ A.offset + A.stride*(atTime 0 i - h) + A.stride*h →
      roomFor A.r A.x t ((h:ℤ)*2^j) := by
  obtain ⟨j,c,w⟩ := z
  refine ⟨j,c,fun i g t l r u a b => ?_⟩
  have p : (i:ℤ) ≤ M := by exact_mod_cast g
  have d := mul_le_mul_of_nonneg_left p (by positivity : (0:ℤ) ≤ A.stride)
  unfold atTime at l r
  apply w
  · linarith
  · nlinarith [show 0 ≤ (A.stride:ℤ)*i by positivity,show 0 ≤ (A.stride:ℤ)*M by positivity,
      show 0 ≤ (A.stride:ℤ)*h by positivity]

theorem Track.limited (A : Track q n m) (a : 0 < ρ) (d : timeBound k n m K q)
    (c : A.clear ρ M (3*(n+m)+b)) :
    Refinement.limited (A.signal k) 0 M (3*(n+m)+b)
      ((A.stride:ℝ)^(3*(n+m)+b)*((2/ρ)^(3*(n+m)+b)*K*q.a^b)) := by
  obtain ⟨j,f,w⟩ := A.window c
  intro i g
  rw [Track.signal,stretch_delta]
  exact wide_control _ _ fun t l r =>
    d.interior a f A.even A.p A.s A.other (w i g t l r)

end YMCS.Marked.Refinement
end

end

-- RefineSparse
section
/-! Two physically scaled signed observations can be compared by checking only stride multiples. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

def checkedTimes (k : ℤ) (A : Track q n m) (B : Track q' n m) (M w : ℕ) (ε : ℝ) :=
  ∀ i ≤ M, w ∣ i → ‖A.signal k (atTime 0 i) - B.signal k (atTime 0 i)‖ ≤ ε

lemma checkedTimes.samples {A : Track q n m} {B : Track q' n m}
    (e : checkedTimes k A B M w ε) (p : 0 < w) :
    sampled (fun i => A.signal k i - B.signal k i) 0 M w ε := by
  intro i y
  have h := Nat.mod_lt i p
  have d := Nat.mod_add_div i w
  have a : i ≤ w*(i/w+1) := by rw [mul_add,mul_one]; omega
  have z : w*(i/w+1) ≤ i+w := by rw [mul_add,mul_one]; omega
  exact ⟨_,a,z,e _ (z.trans y) (dvd_mul_right _ _)⟩

def samplingError (A : Track q n m) (h b w : ℕ) :=
  ((w:ℝ)*A.stride)^h * q.a^b

theorem track_comparison (A : Track q n m) (B : Track q' n m)
    (a : 0 < ρ) (d : timeBound k n m K q) (d' : timeBound k n m K q')
    (l : A.clear ρ M (3*(n+m)+b)) (r : B.clear ρ M (3*(n+m)+b))
    (p : 0 < w) (z : 3^(3*(n+m)+b)*w ≤ M)
    (c : 0 ≤ ε) (e : checkedTimes k A B M w ε) (i : ℕ) (u : i ≤ M) :
    let h := 3*(n+m)+b
    ‖A.signal k (atTime 0 i) - B.signal k (atTime 0 i)‖ ≤
      2*sampleA h*ε + 2*sampleB h*(2/ρ)^h*K*
        (samplingError A h b w + samplingError B h b w) := by
  have g := ((A.limited a d l).sub (B.limited a d' r))
  refine ((e.samples p).recover p c z g u).trans_eq ?_
  simp only [samplingError,mul_pow]
  ring

lemma sampling_cost_bound (A : Track q n m) (b : ℕ) (d : ((w:ℝ)*A.stride)^2*q.a ≤ 1) :
    samplingError A (2*b) (b+1) w ≤ q.a := by
  rw [samplingError,pow_mul,pow_succ q.a,← mul_assoc,← mul_pow]
  exact mul_le_of_le_one_left q.pos.le (pow_le_one₀ (mul_nonneg (sq_nonneg _) q.pos.le) d)

end YMCS.Marked.Refinement
end

end

-- RefineSquareRoot
section
/-! Only a square-root density of time samples is needed, with a remainder linear in the two spacings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

def depth (n m : ℕ) := 2*(3*(n+m)+1)
def sparseEnough (A : Track q n m) (w : ℕ) := ((w:ℝ)*A.stride)^2*q.a ≤ 1

lemma sampleB_pos (h : ℕ) : 0 < sampleB h := by
  induction h with
  | zero => exact one_pos
  | succ h ih =>
    rw [sampleB]
    positivity

theorem sharp_compare {A : Track q n m} {B : Track q' n m} (a : 0 < ρ) (t : 0 < K)
    (d : timeBound k n m K q) (d' : timeBound k n m K q')
    (l : A.clear ρ M (depth n m)) (r : B.clear ρ M (depth n m))
    (p : 0 < w) (z : 3^(depth n m)*w ≤ M) (v : sparseEnough A w) (g : sparseEnough B w)
    (c : 0 ≤ ε) (e : checkedTimes k A B M w ε) (i : ℕ) (u : i ≤ M) :
    let h := depth n m
    ‖A.signal k (atTime 0 i) - B.signal k (atTime 0 i)‖ ≤
      2*sampleA h*ε + 2*sampleB h*(2/ρ)^h*K*(q.a+q'.a) := by
  have j : depth n m = 3*(n+m)+(3*(n+m)+1+1) := by unfold depth; omega
  rw [j] at l r z
  have f := track_comparison A B a d d' l r p z c e i u
  dsimp only at f ⊢
  rw [← j] at f
  refine f.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ?_) _)
  · exact add_le_add (sampling_cost_bound A _ v) (sampling_cost_bound B _ g)
  · have := sampleB_pos (depth n m)
    positivity

def sparseBound (k : ℤ) (ρ K : ℝ) (n m : ℕ) (q q' : Mesh 1) :=
  ∀ (A : Track q n m) (B : Track q' n m) (M w : ℕ) (ε : ℝ),
    A.clear ρ M (depth n m) → B.clear ρ M (depth n m) →
    0 < w → 3^(depth n m)*w ≤ M → sparseEnough A w → sparseEnough B w →
    0 ≤ ε → checkedTimes k A B M w ε → ∀ i ≤ M,
      ‖A.signal k (atTime 0 i) - B.signal k (atTime 0 i)‖ ≤
        2*sampleA (depth n m)*ε + K*(q.a+q'.a)

theorem sparse_uniform (k : ℤ) (l : L ∈ sizes) (a : 0 < ρ) (n m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ S ∈ approach thermalNode L,
      ∀ q ∈ S, ∀ q' ∈ S, sparseBound k ρ K n m q q' := by
  obtain ⟨C,t,v⟩ := signed_smoothing k l n m
  have h := sampleB_pos (depth n m)
  refine ⟨2*sampleB (depth n m)*(2/ρ)^(depth n m)*C,by positivity,
    {q | timeBound k n m C q},v,?_⟩
  intro q d q' d' A B M w ε x y p z j f c e i b
  exact sharp_compare a t d d' x y p z j f c e i b

end YMCS.Marked.Refinement
end

end

-- RefineMeasurements
section
/-! The sampled reflected entries are exactly the marked readings with the reflection sign. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

def Track.obs (A : Track q n m) (i : ℕ) : Observation 1 (n+m) :=
  ⟨q,Fin.append (later A.x (A.offset + A.stride*atTime 0 i)) (reflectSite ∘ A.y),
    fun _ _ => 0⟩

def Track.labels (A : Track q n m) := Fin.append A.p A.s

lemma Track.read (A : Track q n m) (k : ℤ) (i : ℕ) :
    A.signal k (atTime 0 i) = signs A.s * localRead k A.labels (A.obs i) := by
  rw [Track.signal,stretch,response,crossed_array]
  rfl

def Track.agrees (A : Track q n m) (B : Track q' n m) := A.p = B.p ∧ A.s = B.s

lemma Track.compare {A : Track q n m} {B : Track q' n m} (h : A.agrees B)
    (k : ℤ) (i : ℕ) :
    ‖A.signal k (atTime 0 i) - B.signal k (atTime 0 i)‖ =
    dist (localRead k A.labels (A.obs i)) (localRead k A.labels (B.obs i)) := by
  have e : A.labels = B.labels := by rw [Track.labels,Track.labels,h.1,h.2]
  rw [A.read,B.read,h.2,e,← mul_sub,norm_mul,sign_norm,one_mul,dist_eq_norm]

def calibrated (k : ℤ) (n : ℕ) (R : Selection) (q : Mesh 1) :=
  mass k R q ≠ 0 ∧ 1/2 ≤ ‖mass k R q‖^(n+1) ∧ ‖mass k R q‖^(n+1) ≤ 2 ∧
  ∀ o : Observation 1 n, o.grid = q → ∀ p : Fin n → Label,
    ‖chosenWord k R p o - localRead k p o‖ ≤ q.a

theorem calibrate (s : Reliable k R) (e : L ∈ sizes) (h : 0 < n) :
    ∀ᶠ q in approach thermalNode L, calibrated k n R q := by
  have p := Assembly.mass_limit s e
  have q := p.norm.pow (n+1)
  rw [norm_one,one_pow] at q
  filter_upwards [p.eventually_ne one_ne_zero,
    q.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    q.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),s.words e h 0] with i a b c d
  exact ⟨a,b.le,c.le,by simpa only [zero_add,pow_one] using d⟩

end YMCS.Marked.Refinement
end

end

-- RefineCalibrated
section
/-! Quantitative comparison of the signed packet error with the time signal on each pair of meshes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

variable {A : Track q n m} {B : Track q' n m}

lemma two_distances {a b c d : ℂ} {x y : ℝ} (u : ‖a-b‖ ≤ x) (v : ‖c-d‖ ≤ y) :
    dist b d ≤ dist a c + (x+y) ∧ dist a c ≤ dist b d + (x+y) := by
  rw [← dist_eq_norm] at u v
  have r := dist_triangle b a d
  have s := dist_triangle a c d
  have t := dist_triangle a b c
  have w := dist_triangle b d c
  rw [dist_comm b a] at r
  rw [dist_comm d c] at w
  constructor <;> linarith

lemma packet_distance {o v : Observation 1 n} (r : calibrated k n R o.grid)
    (s : calibrated k n R v.grid) (p : Fin n → Label) (b : Offsets n) :
    let D := dist (localRead k p o) (localRead k p v)
    let E := productError k R p b o v
    D ≤ 4*E+(o.grid.a+v.grid.a) ∧ E ≤ 4*(D+(o.grid.a+v.grid.a)) := by
  dsimp only
  rw [product_error r.1 s.1,wordWeight,wordWeight]
  have x := two_distances (r.2.2.2 o rfl p) (s.2.2.2 v rfl p)
  have z := mul_le_mul r.2.1 s.2.1 (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans r.2.1)
  have t := mul_le_mul r.2.2.1 s.2.2.1 (by positivity) (by norm_num)
  constructor
  · apply x.1.trans
    rw [← mul_assoc]
    exact add_le_add_left (le_mul_of_one_le_left dist_nonneg (by linarith only [z])) _
  exact (mul_le_mul_of_nonneg_right (t.trans_eq (by norm_num : (2:ℝ)*2=4))
    dist_nonneg).trans (mul_le_mul_of_nonneg_left x.2 (by norm_num))

def packetAt (R : Selection) (k : ℤ) (A : Track q n m) (B : Track q' n m)
    (b : Offsets (n+m)) (i : ℕ) :=
  productError k R A.labels b (A.obs i) (B.obs i)

theorem measured_cost (h : A.agrees B) (r : calibrated k (n+m) R q)
    (s : calibrated k (n+m) R q') (b : Offsets (n+m)) (i : ℕ) :
    let D := ‖A.signal k (atTime 0 i) - B.signal k (atTime 0 i)‖
    D ≤ 4*packetAt R k A B b i+(q.a+q'.a) ∧ packetAt R k A B b i ≤ 4*(D+(q.a+q'.a)) := by
  rw [Track.compare h]
  exact packet_distance (o:=A.obs i) (v:=B.obs i) r s A.labels b

end YMCS.Marked.Refinement
end

end

-- RefinePacket
section
/-! Sparse estimates for the reassembled comparison incur a summable loss on comparable dyadic grids. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

lemma sampleA_nn (h : ℕ) : 0 ≤ sampleA h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => rw [sampleA]; positivity

def sparseFactor (n m : ℕ) := 2*sampleA (depth n m)

def packetBound (k : ℤ) (R : Selection) (ρ K : ℝ) (n m : ℕ) (q q' : Mesh 1) :=
  ∀ (A : Track q n m) (B : Track q' n m) (b : Offsets (n+m)) (M w : ℕ) (ε : ℝ),
    A.agrees B → A.clear ρ M (depth n m) → B.clear ρ M (depth n m) →
    0 < w → 3^(depth n m)*w ≤ M → sparseEnough A w → sparseEnough B w →
    0 ≤ ε → (∀ i ≤ M, w ∣ i → packetAt R k A B b i ≤ ε) →
    ∀ i ≤ M, packetAt R k A B b i ≤ 16*sparseFactor n m*ε + K*(q.a+q'.a)

lemma packet_recover (a : calibrated k (n+m) R q) (d : calibrated k (n+m) R q')
    (h : sparseBound k ρ K n m q q') :
    packetBound k R ρ (4*(sparseFactor n m+K+1)) n m q q' := by
  intro A B b M w ε g l r p z v t c e i u
  have y := q.pos
  have x := q'.pos
  have f : checkedTimes k A B M w (4*ε+(q.a+q'.a)) := by
    intro j j₀ j₁
    exact (measured_cost g a d b j).1.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (e j j₀ j₁) (by norm_num)) _)
  refine (measured_cost g a d b i).2.trans ?_
  have m₀ := h A B M w _ l r p z v t (by positivity) f i u
  refine (mul_le_mul_of_nonneg_left (add_le_add_left m₀ _) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold sparseFactor
  ring

theorem packet_uniform (s : Reliable k R) (l : L ∈ sizes) (a : 0 < ρ) (z : 0 < n+m) :
    ∃ K : ℝ, 0 < K ∧ ∃ S ∈ approach thermalNode L,
      ∀ q ∈ S, ∀ q' ∈ S, packetBound k R ρ K n m q q' := by
  obtain ⟨K,b,S,u,d⟩ := sparse_uniform k l a n m
  have t : 0 ≤ sparseFactor n m := mul_nonneg zero_le_two (sampleA_nn _)
  refine ⟨4*(sparseFactor n m+K+1),by positivity,
    S ∩ {q | calibrated k (n+m) R q},inter_mem u (calibrate s l z),?_⟩
  intro q h q' e
  exact packet_recover h.2 e.2 (d q h.1 q' e.1)

end YMCS.Marked.Refinement
end

end

-- RefineSeries
section
/-! On summable meshes, sparse and full signed strip estimates are equivalent. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {ρ ε K : ℝ} {m M w h b : ℕ} {q' : Mesh 1}

variable {Q V : ℕ → Mesh 1} {A : ∀ d, Track (Q d) n m} {B : ∀ d, Track (V d) n m}
variable {J W : ℕ → ℕ}

structure SamplingPlan (ρ : ℝ) (A : ∀ d, Track (Q d) n m) (B : ∀ d, Track (V d) n m)
    (J W : ℕ → ℕ) : Prop where
  valid : ∀ᶠ d in atTop, (A d).agrees (B d) ∧ (A d).clear ρ (J d) (depth n m) ∧
    (B d).clear ρ (J d) (depth n m) ∧ 0 < W d ∧ 3^(depth n m)*W d ≤ J d ∧
    sparseEnough (A d) (W d) ∧ sparseEnough (B d) (W d)

def seriesTest (k : ℤ) (R : Selection)
    (A : ∀ d, Track (Q d) n m) (B : ∀ d, Track (V d) n m)
    (b : Offsets (n+m)) (J W : ℕ → ℕ) :=
  ∃ c : ℕ → ℝ, Summable c ∧ ∀ᶠ d in atTop,
    ∀ i ≤ J d, W d ∣ i → packetAt R k (A d) (B d) b i ≤ c d

theorem series_iff (s : Reliable k R) (h : L ∈ sizes) (z : 0 < n+m) (a : 0 < ρ)
    (x : Tendsto Q atTop (approach thermalNode L)) (y : Tendsto V atTop (approach thermalNode L))
    (u : Summable (fun d => (Q d).a + (V d).a)) (v : SamplingPlan ρ A B J W)
    (b : Offsets (n+m)) :
    seriesTest k R A B b J W ↔ seriesTest k R A B b J (fun _ => 1) := by
  constructor
  · obtain ⟨K,_,S,t,f⟩ := packet_uniform s h a z
    rintro ⟨c,r,g⟩
    refine ⟨_,(r.mul_left (16*sparseFactor n m)).add (u.mul_left K),?_⟩
    filter_upwards [x.eventually t,y.eventually t,v.valid,g] with d p q l e i j _
    obtain ⟨w,l₁,l₂,o₁,m₁,f₁,f₂⟩ := l
    have c₀ : 0 ≤ c d := (norm_nonneg _).trans (e 0 (Nat.zero_le _) (dvd_zero _))
    exact f _ p _ q (A d) (B d) b _ _ (c d) w l₁ l₂ o₁ m₁ f₁ f₂ c₀ e i j
  rintro ⟨c,r,g⟩
  exact ⟨c,r,g.mono fun d h i j _ => h i j (one_dvd _)⟩

theorem dyadic_pair_cost (o : ℕ+) (θ : ℝ) (X Y : ℕ → Period) :
    Summable (fun d => (rungGrid o θ (X d) d).a + (rungGrid o θ (Y d) (d+1)).a) := by
  have s : Summable (fun d => (ladderUnit d).a) := by
    simpa only [Real.rpow_one,one_mul] using rung_series 1 (γ:=1) one_pos
  exact s.add ((summable_nat_add_iff 1).mpr s)

end YMCS.Marked.Refinement
end

end

-- RefineExample
section
/-! An explicit two-point family with an increasing number of skipped same-parity time samples. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {d e w z : ℕ}

def span (d : ℕ) := (2^d)^2
def cubeAt (d e : ℕ) := ladderUnit (2*d+8+e)

lemma span_pos (d : ℕ) : 0 < span d := by unfold span; positivity

lemma cube_count (d e : ℕ) : ladderCount (2*d+8+e) = 512 * (2^e * span d) := by
  rw [ladderCount,span,← pow_mul,show 2*d+8+e+1 = 9+(e+d*2) by omega,pow_add,pow_add]
  norm_num

lemma cube_even (d e : ℕ) :
    ((cubeAt d e).sides 2).val =
      (256*(2^e*span d)-1)+1+(256*(2^e*span d)-1)+1 := by
  change ladderCount (2*d+8+e) = _
  have h : 0 < 2^e*span d := mul_pos (by positivity) (span_pos _)
  rw [cube_count]
  omega

def quarterSite (d e : ℕ) : Fin 1 → Site (cubeAt d e).sides :=
  fun _ => clockStep _ (128*(2^e*(span d:ℤ)))

lemma margin_clock {N : Shape} {t : ℤ} {r : ℕ}
    (u : 2 ≤ t) (v : t+2 < r) (p : r ≤ (N 2).val) :
    margin r 2 (clockStep N t) := by
  have b : (clockStep N t 2).val = t.toNat := by
    rw [clockStep,Pi.single_eq_same]
    have g : ((t.toNat:ℕ):ZMod (N 2).val) = (t:ZMod (N 2).val) := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    rw [← g]
    exact ZMod.val_natCast_of_lt (by omega)
  rw [LinkRP.margin,b]
  omega

lemma quarter_room (d e : ℕ) :
    roomFor (256*(2^e*span d)-1) (quarterSite d e) 0 (100*(2^e*(span d:ℤ))) := by
  intro t a b i
  have p : 0 < 2^e*span d := mul_pos (by positivity) (span_pos _)
  have m : ((2^e*span d:ℕ):ℤ) = (2:ℤ)^e*span d := by push_cast; rfl
  rw [Shell.later,quarterSite,← clock_add]
  apply margin_clock
  · omega
  · omega
  · rw [cube_even]
    omega

def demonstration (d e : ℕ) (p s : Label) : Track (cubeAt d e) 1 1 where
  r := 256*(2^e*span d)-1
  even := cube_even d e
  p := fun _ => p
  s := fun _ => s
  x := quarterSite d e
  y := quarterSite d e
  other := by
    have h := quarter_room d e 0 (by simp) (by simp)
    have b : Shell.later (quarterSite d e) 0 = quarterSite d e := by
      funext i
      simp [Shell.later,clock_zero]
    exact b ▸ h
  stride := 2^e
  pos := by positivity
  offset := 0

end YMCS.Marked.Refinement
end

end

-- RefineExampleRoom
section
/-! Verification of the reflection and sampling margins on the two actual cubes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {d e w z : ℕ}

lemma cube_scale (d e : ℕ) :
    (cubeAt d e).a = (512*((2:ℝ)^e*(2^d)^2))⁻¹ := by
  change (ladderCount (2*d+8+e):ℝ)⁻¹ = _
  rw [cube_count,span]
  push_cast
  rfl

lemma demo_scale (d : ℕ) (h : e ≤ 1) :
    1/1024 ≤ (2:ℝ)^(2*d) * (cubeAt d e).a := by
  rw [cube_scale,mul_comm 2 d,pow_mul]
  interval_cases e <;> field_simp <;> norm_num

lemma demo_sparse (d : ℕ) (h : e ≤ 1) (p s : Label) :
    sparseEnough (demonstration d e p s) (2^d) := by
  rw [sparseEnough,cube_scale]
  change (((2^d:ℕ):ℝ)*((2^e:ℕ):ℝ))^2 * _ ≤ 1
  push_cast
  interval_cases e <;> field_simp <;> norm_num

lemma demo_clear (d : ℕ) (h : e ≤ 1) (p s : Label) :
    (demonstration d e p s).clear (1/1024) (span d) (depth 1 1) := by
  refine ⟨2*d,demo_scale d h,?_⟩
  apply (quarter_room d e).weaken
  have t : (2:ℤ)^(2*d) = (span d:ℤ) := by
    rw [mul_comm 2 d,pow_mul,span]
    push_cast
    rfl
  have g : 1 ≤ (span d:ℤ) := by exact_mod_cast span_pos d
  change 2*((2^e:ℕ):ℤ)*((span d:ℤ)+14) + 14*2^(2*d) ≤ _
  rw [t]
  interval_cases e <;> norm_num <;> omega

lemma cube_approach (e : ℕ) :
    Tendsto (fun d => cubeAt d e) atTop (approach thermalNode (fun _ => 1)) :=
  ladder_unit_limit.comp (show Tendsto (fun d : ℕ => 2*d+8+e) atTop atTop by
    exact tendsto_atTop.mpr fun b => (eventually_ge_atTop b).mono fun i h => by omega)

end YMCS.Marked.Refinement
end

end

-- RefineUnitPair
section
/-! A concrete sparse equivalence for every label pair on the doubled cubes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Refinement
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
variable {d e w z : ℕ}

theorem demo_plan (p s : Label) :
    SamplingPlan (1/1024) (fun d => demonstration d 0 p s)
      (fun d => demonstration d 1 p s) span (fun d => 2^d) := by
  constructor
  have t := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  filter_upwards [t.eventually (eventually_ge_atTop (3^(depth 1 1)))] with d g
  refine ⟨⟨rfl,rfl⟩,demo_clear _ (by decide) _ _,demo_clear _ (by decide) _ _,
    by positivity,?_,demo_sparse _ (by decide) _ _,demo_sparse _ (by decide) _ _⟩
  rw [span,sq]
  exact Nat.mul_le_mul_right _ g

lemma cube_sum (e : ℕ) : Summable (fun d => (cubeAt d e).a) := by
  have s : Summable (fun d => (ladderUnit d).a) := by
    simpa only [Real.rpow_one,one_mul] using rung_series 1 (γ:=1) one_pos
  exact s.comp_injective (i:=fun d : ℕ => 2*d+8+e) (fun _ _ a => by dsimp at a; omega)

theorem cube_pair_iff (r : Reliable k R) (p s : Label) (b : Offsets 2) :
    seriesTest k R (fun d => demonstration d 0 p s) (fun d => demonstration d 1 p s)
      b span (fun d => 2^d) ↔
    seriesTest k R (fun d => demonstration d 0 p s) (fun d => demonstration d 1 p s)
      b span (fun _ => 1) :=
  series_iff r (fun _ => one_pos) (by decide) (by norm_num)
    (cube_approach 0) (cube_approach 1) ((cube_sum 0).add (cube_sum 1)) (demo_plan p s) b

end YMCS.Marked.Refinement
end

end

-- AcrossMirror
section
/-! Relate the gapped positive form to a unit shift of the link reflection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP Torus.Bridge.Plane
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

def panel (e : (N 2).val = Plane.gap r 0) := withGaps (N := N) (r := r) (s := 0) e

variable (e)

lemma tick (z : Base N) (s t : Fin (Plane.gap r 0)) (h : t.val = s.val+1) :
    point e (z,s) + clockStep N 1 = point e (z,t) := by
  have q (j : Fin (Plane.gap r 0)) : (↑j.val : ZMod (N 2).val) = clock e j := by
    rw [← clock_val e j,ZMod.natCast_zmod_val]
  funext i
  fin_cases i <;> simp [Plane.point,Bridge.Plane.join,clockStep,← q,h]

lemma far_eq (U : Field N) :
    (panel e).far U = (panel e).near (slide (clockStep N 1) (reflectField U)) := by
  apply Prod.ext
  · funext j a
    let b : Fin (Plane.gap r 0) := ⟨r+1+1+j.rev.val,by unfold Plane.gap panelWidth; omega⟩
    have hb : bot (r+1) j.succ = b := by
      apply Fin.ext
      simp [bot,b,Fin.val_rev]
    change U (point e (a.1,b),a.2.castSucc) =
      reflectField U (point e (a.1,top (r+1) j.castSucc) + clockStep N 1,a.2.castSucc)
    rw [tick e a.1 _ (top (r+1) j.succ) rfl,
      space _ _ (Fin.castSucc_ne_last a.2 : a.2.castSucc ≠ (2:Axis)),turn_point,hb]
  funext j z
  let b : Fin (Plane.gap r 0) := ⟨r+1+1+j.rev.val,by unfold Plane.gap panelWidth; omega⟩
  have hb : botBond (r+1) j.succ = b := by
    apply Fin.ext
    simp [botBond,b,Fin.val_rev]
  change (U (point e (z,b),2))⁻¹ =
    reflectField U (point e (z,topBond (r+1) j.castSucc) + clockStep N 1,2)
  rw [tick e z _ (topBond (r+1) j.succ) rfl,time,turn_bond,hb]

end YMCS.Marked.SiteRegularity
end

end

-- AcrossPatch
section
/-! Local support and the positive form on the shorter time panel. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP Torus.Bridge.Plane
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable (e)

theorem panel_positive (h : 0 ≤ β) (k : ℤ) {F : Field N → ℂ} (w : Continuous F)
    (q : ∀ U, F (fill ((panel e).near U)) = F U) :
    0 ≤ expectation β k (fun U => F U * conj (F (slide (clockStep N 1) (reflectField U)))) := by
  obtain ⟨C,H⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuousOn
  have t := (panel e).positive h k (w.comp fill_cont).measurable
    (fun p => show ‖F (fill p)‖ ≤ C from H _ (Set.mem_univ _))
  unfold expectation
  apply divide _ N h
  simpa only [Function.comp_apply,far_eq e,q,mul_assoc] using t

lemma panel_fill_slice (U : Field N) (x : Site N) (i : Axis) (h : (x 2).val < r) :
    fill ((panel e).near U) (x,i) = U (x,i) := by
  cases i using Fin.lastCases
  · simp only [LinkRP.fill,Fin.lastCases_last,dif_pos h]
    change U (point e ((x 0,x 1),topBond (r+1) (Fin.castSucc ⟨_,h⟩)),2) = U (x,2)
    rw [point_at e x _ rfl]
  rename_i j
  have h' : (x 2).val < r+1 := by omega
  simp only [LinkRP.fill,Fin.lastCases_castSucc,dif_pos h']
  change U (point e ((x 0,x 1),top (r+1) (Fin.castSucc ⟨_,h'⟩)),j.castSucc) = U (x,j.castSucc)
  rw [point_at e x _ rfl]

def margin (r l : ℕ) (x : Site N) := l ≤ (x 2).val ∧ (x 2).val+l < r

include e in
lemma panel_shift_margin {l : ℕ} {x : Site N} (h : margin r (l+1) x) (i : Axis) (s : Bool) :
    margin r l (moveTo x i s) := by
  unfold Plane.gap panelWidth at e
  unfold margin at *
  by_cases d : i = 2
  · subst i
    have a : (x 2).val + 1 < (N 2).val := by omega
    have b : x 2 - 1 = ↑((x 2).val - 1 : ℕ) := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_zmod_val,Nat.cast_one]
    cases s
    · simp [moveTo,Torus.step,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt a]
      omega
    simp [moveTo,b,ZMod.val_natCast_of_lt (show (x 2).val - 1 < (N 2).val by omega)]
    omega
  cases s <;> simp [moveTo,Torus.step,Pi.single_eq_of_ne (Ne.symm d)] <;> omega

lemma panel_link_same (U : Field N) {x : Site N} (h : margin r 1 x) (i : Axis) (s : Bool) :
    link (fill ((panel e).near U)) x i s = link U x i s := by
  cases s
  · exact panel_fill_slice e U x i (by unfold margin at h; omega)
  exact congrArg Inv.inv (panel_fill_slice e U (moveTo x i true) i (panel_shift_margin e h i true).2)

lemma panel_leaf_same (U : Field N) {x : Site N} (h : margin r 2 x) (i j : Axis) (s t : Bool) :
    leaf (fill ((panel e).near U)) x i j s t = leaf U x i j s t := by
  have hx : margin r 1 x := by unfold margin at *; omega
  rw [Half.oriented,Half.oriented,loopAt,loopAt,panel_link_same e U hx,panel_link_same e U (panel_shift_margin e h i s),
    panel_link_same e U (panel_shift_margin e h j t),panel_link_same e U hx]


lemma panel_word (a β : ℝ) (k : ℤ) (p : Fin n → Label)
    (h : insideCut r x) (U : Field N) :
    word a β k p x (fill ((panel e).near U)) = word a β k p x U := by
  apply prod_congr rfl
  intro i _
  simp only [localQ,Y,clover,panel_leaf_same e U (h i)]

end YMCS.Marked.SiteRegularity
end

end

-- AcrossWalk
section
/-! Simultaneous link and site reflection hypotheses are stable under adjacent differences. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

structure Walk (e : (N 2).val = Plane.gap r 0) (A : Line N) (u d : ℤ) : Prop where
  link : Admits (r := r+1) e A u d
  site : ∀ i, u-d ≤ i → i ≤ u+d → ∀ U, A.front i (LinkRP.fill ((panel e).near U)) = A.front i U
  shift : ∀ i U, A.front i (slide (clockStep N 1) U) = A.front (i+1) U

lemma Walk.shrink (w : Walk e A u d) {i t : ℤ} (l : u-d ≤ i-t) (b : i+t ≤ u+d) :
    Walk e A i t :=
  ⟨w.link.shrink l b,fun _ p q => w.site _ (by omega) (by omega),w.shift⟩

theorem Walk.next (w : Walk e A u d) (g : 0 ≤ β) (k : ℤ)
    {i : ℤ} (l : u-d ≤ i) (b : i+1 ≤ u+d) : 0 ≤ A.entry β k i (i+1) := by
  have h := panel_positive e g k (A.cf i) (w.site i l (by omega))
  have p := (w.link (i+1) (by omega) b).image
  simpa only [w.shift,p,Line.entry,bil] using h

def short (A : Line N) : Line N where
  front i U := A.front i U - A.front (i+1) U
  back i U := A.back i U - A.back (i+1) U
  cf _ := (A.cf _).sub (A.cf _)
  cb _ := (A.cb _).sub (A.cb _)

def rounds (A : Line N) : ℕ → Line N
  | 0 => A
  | h+1 => short (rounds A h)

lemma Walk.shorter (w : Walk e A u d) : Walk e (short A) u (d-1) := by
  constructor
  · intro i l b
    exact (w.link i (by omega) (by omega)).sub (w.link (i+1) (by omega) (by omega))
  · intro i l b U
    simp only [short,w.site i (by omega) (by omega),w.site (i+1) (by omega) (by omega)]
  · intro i U
    simp only [short,w.shift]

lemma Walk.iterate (w : Walk e A u d) (h : ℕ) :
    Walk e (rounds A h) u (d-h) := by
  induction h with
  | zero => simpa only [Nat.cast_zero,sub_zero,rounds] using w
  | succ h ih =>
    rw [rounds,show d-↑(h+1) = d-(h:ℤ)-1 by omega]
    exact ih.shorter

end YMCS.Marked.SiteRegularity
end

end

-- AcrossCompare
section
/-! The adjacent difference is dominated in energy by the centered two-link difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

lemma short_entry (A : Line N) (β : ℝ) (k : ℤ) (i j : ℤ) :
    (short A).entry β k i j =
      A.entry β k i j - A.entry β k i (j+1) -
      (A.entry β k (i+1) j - A.entry β k (i+1) (j+1)) := by
  simp only [Line.entry,short]
  have c : Continuous (fun U => A.back j U - A.back (j+1) U) := (short A).cb j
  rw [bil_sub_left β k (A.cf _) (A.cf _) c,
    bil_sub_right β k (A.cf _) (A.cb _) (A.cb _),
    bil_sub_right β k (A.cf _) (A.cb _) (A.cb _)]

lemma short_hankel (w : Hankel A β k) : Hankel (short A) β k := by
  intro i j s
  rw [short_entry,short_entry]
  simp only [w i j s,w i (j+1) s,w (i+1) j s,w (i+1) (j+1) s]
  ring_nf

lemma rounds_hankel (w : Hankel A β k) (h : ℕ) : Hankel (rounds A h) β k := by
  induction h with
  | zero => exact w
  | succ h ih => exact short_hankel ih


lemma split_energy (f : Hankel A β k) (i : ℤ) :
    A.delta.sq β k (i+1) =
      (short A).sq β k i + (short A).sq β k (i+1) + 2*((short A).entry β k i (i+1)).re := by
  have z := short_hankel f (i+1) i (-1)
  rw [show i+1+(-1) = i by omega,show i-(-1) = i+1 by omega] at z
  rw [two_mul,← z]
  conv_rhs => rhs; rhs; rw [z]
  simp only [Line.sq,delta_entry,short_entry,add_sub_cancel_right,Complex.sub_re]
  ring

theorem Walk.dominate (w : Walk e A u d) (f : Hankel A β k) (g : 0 ≤ β) (b : 2 ≤ d) :
    (short A).sq β k u ≤ A.delta.sq β k (u+1) := by
  have z := (Complex.nonneg_iff.mp (w.shorter.next g k (i:=u) (by omega) (by omega))).1
  have y : Admits (r:=r+1) e (short A) (u+1) 0 :=
    w.shorter.link.shrink (by omega) (by omega)
  rw [split_energy f]
  linarith only [z,y.nonnegative g k le_rfl]

end YMCS.Marked.SiteRegularity
end

end

-- AcrossEnergy
section
/-! Local bounds for all iterated one-link differences in the signed reflection form. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

def Ceiling (A : Line N) (β : ℝ) (k : ℤ) (u d : ℤ) (B : ℝ) :=
  ∀ i, u-d ≤ i → i ≤ u+d → A.sq β k i ≤ B

lemma Ceiling.shrink (z : Ceiling A β k u d B) {i t : ℤ} (b : u-d ≤ i-t) (c : i+t ≤ u+d) :
    Ceiling A β k i t B := fun _ p q => z _ (by omega) (by omega)

def reach (j h : ℕ) : ℤ := (h:ℤ)*(2^j+1)

lemma reach_succ (j h : ℕ) : reach j (h+1) = reach j h + (2^j+1) := by
  simp only [reach,Nat.cast_succ,add_mul,one_mul]

lemma reach_ge (j h : ℕ) : (h:ℤ) ≤ reach j h :=
  le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))

lemma room_center (w : Walk e A u (reach j h)) :
    Admits (r:=r+1) e (rounds A h) u 0 := by
  have := reach_ge j h
  exact (w.iterate h).link.shrink (by omega) (by omega)

theorem one_energy (f : Hankel A β k) (g : 0 ≤ β) (j h : ℕ)
    (w : Walk e A u (reach j h)) (z : Ceiling A β k u (reach j h) B) :
    ((4:ℝ)^j)^h * (rounds A h).sq β k u ≤ 2^h * B := by
  induction h generalizing u with
  | zero =>
    have b : reach j 0 = 0 := by simp [reach]
    simpa only [pow_zero,one_mul,rounds] using z u (by omega) (by omega)
  | succ h ih =>
    rw [reach_succ] at w z
    have b : (1:ℤ) ≤ 2^j := one_le_pow₀ (by decide)
    have c := reach_ge j h
    have l := ih (u:=u+1-2^j) (w.shrink (by omega) (by omega)) (z.shrink (by omega) (by omega))
    have p := ih (u:=u+1+2^j) (w.shrink (by omega) (by omega)) (z.shrink (by omega) (by omega))
    have v : Admits (r:=r+1) e (rounds A h) (u+1) (2^j) :=
      (w.iterate h).link.shrink (by omega) (by omega)
    have a := (w.iterate h).dominate (rounds_hankel f h) g (by omega)
    have q := (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (4:ℝ)^j)).trans
      ((rounds_hankel f h).dilate g j v)
    have y := v.nonnegative g k (by omega)
    have t := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ ((4:ℝ)^j)^h)
    rw [pow_succ,pow_succ (2:ℝ),rounds,mul_assoc]
    unfold rise at t
    have m := mul_nonneg (by positivity : 0 ≤ ((4:ℝ)^j)^h) y
    linarith only [l,p,m,t]

end YMCS.Marked.SiteRegularity
end

end

-- AcrossMixed
section
/-! The signed Cauchy inequality controls adjacent differences against a second word. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

def stepTime (F : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => F
  | h+1 => fun i => stepTime F h i - stepTime F h (i+1)

lemma step_bil {G : Field N → ℂ} (a : Continuous G) (A : Line N)
    (β : ℝ) (k : ℤ) (h : ℕ) (i : ℤ) :
    stepTime (fun t => bil β k (A.front t) G) h i = bil β k ((rounds A h).front i) G := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    simp only [stepTime,ih,rounds]
    exact (bil_sub_left β k ((rounds A h).cf _) ((rounds A h).cf _) a).symm

theorem one_mixed (f : Hankel A β k) (g : 0 ≤ β)
    {F G : Field N → ℂ} (a : MirrorPair (r:=r+1) e F G) (y : (bil β k F G).re ≤ C)
    (j h : ℕ) (w : Walk e A u (reach j h)) (z : Ceiling A β k u (reach j h) B) :
    ((4:ℝ)^j)^h * ‖stepTime (fun t => bil β k (A.front t) G) h u‖^2 ≤
      2^h * B * C := by
  have core := room_center w
  have m := MirrorPair.cauchy g k (core u (by omega) (by omega)) a
  have q : 0 ≤ (bil β k F G).re :=
    (Complex.nonneg_iff.mp (diag_pos
      (link_form (r:=r+1) e g k (fun _ : Unit => F) (fun _ => G) (fun _ => a.left)
        (fun _ => a.right) (fun _ => a.early) (fun _ => a.image)) ())).1
  have p := one_energy f g j h w z
  rw [step_bil a.right]
  refine (mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ ((4:ℝ)^j)^h)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul p y q ((mul_nonneg (by positivity) (core.nonnegative g k le_rfl)).trans p)

end YMCS.Marked.SiteRegularity
end

end

-- AcrossSigned
section
/-! All levels, all arities and every single-link difference order on the actual regulator. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

lemma within (v : insideCut r x) : insideCut (r+1) x :=
  fun i => ⟨(v i).1, Nat.lt_succ_of_lt (v i).2⟩

lemma walking (e : (N 2).val = Plane.gap r 0) (a β : ℝ) (k : ℤ)
    (p : Fin n → Label) (v : roomFor r x u d) :
    Walk e (trajectory a β k p x) u d := by
  constructor
  · exact trajectory_room (r:=r+1) e _ _ _ _ (fun i b c => within (v i b c))
  · exact fun i b c => panel_word e a β k p (v i b c)
  · intro i U
    simp only [trajectory,word_slide,later_shift]

lemma mixed_step (v : squareCap q k n B) (z : squareCap q k m C)
    {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
    (p : Fin n → Label) (s : Fin m → Label)
    (e : (q.sides 2).val = Plane.gap r 0) (i : insideCut r y)
    (w : roomFor r x u (reach j h)) :
    ((4:ℝ)^j)^h * ‖stepTime (response q k p x s y) h u‖^2 ≤
      2^h * (B / (q.a^(3*n))^2) * (C / (q.a^(3*m))^2) :=
  one_mixed (trajectory_hankel q.a (beta 1 q.a) k p x) (beta_pos q).le
    (word_pair (r:=r+1) e q.a (beta 1 q.a) k s (within i))
    (z s y) j h (walking e _ _ _ _ w) (fun t _ _ => v p (later x t))

def stepBound (k : ℤ) (n m : ℕ) (C : ℝ) (q : Mesh 1) :=
  ∀ {r : ℕ}, (q.sides 2).val = Plane.gap r 0 →
    ∀ (p : Fin n → Label) (x : Fin n → Site q.sides)
      (s : Fin m → Label) (y : Fin m → Site q.sides), insideCut r y →
    ∀ u : ℤ, ∀ h j : ℕ, roomFor r x u (reach j h) →
      ((2:ℝ)^j)^h * (q.a^(3*(n+m))) * ‖stepTime (response q k p x s y) h u‖ ≤
        2^h * C

theorem step_bound (b : 0 < B) (c : 0 < C)
    (v : squareCap q k n B) (z : squareCap q k m C) :
    stepBound k n m (B+C) q := by
  intro r e p x s y i u h j w
  have g := mixed_step v z p s e i w
  have l := pow_pos q.pos (3*n)
  have t := pow_pos q.pos (3*m)
  have f := mul_le_mul_of_nonneg_left g (sq_nonneg (q.a^(3*(n+m))))
  have A : (q.a^(3*(n+m)))^2 * (2^h * (B / (q.a^(3*n))^2) * (C / (q.a^(3*m))^2)) =
      2^h * (B*C) := by
    rw [Nat.mul_add,pow_add]
    field_simp
  rw [A] at f
  have H : (((2:ℝ)^j)^h)^2 = ((4:ℝ)^j)^h := by
    rw [← pow_mul,mul_comm h, pow_mul,← pow_mul (2:ℝ) j 2,mul_comm j,pow_mul (2:ℝ) 2 j]
    norm_num
  have J : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,H,mul_pow]
  refine le_trans (le_trans (le_of_eq ?_) f) (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · ring
  · exact le_self_pow₀ J (by decide)
  · nlinarith [sq_nonneg (B-C)]

theorem one_link_smoothing (k : ℤ) (e : L ∈ sizes) (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q in approach thermalNode L, stepBound k n m C q := by
  obtain ⟨B,b,s⟩ := uniform_squares k e n
  obtain ⟨C,c,t⟩ := uniform_squares k e m
  exact ⟨_,add_pos b c,(s.and t).mono fun _ h => step_bound b c h.1 h.2⟩

end YMCS.Marked.SiteRegularity
end

end

-- AcrossInterior
section
/-! Unscaled adjacent differences in a time interval with fixed physical room. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {ρ : ℝ}

theorem stepBound.interior (b : stepBound k n m C q) (d : 0 < ρ)
    (z : ρ ≤ (2:ℝ)^j*q.a) (e : (q.sides 2).val = Plane.gap r 0)
    (p : Fin n → Label) {x : Fin n → Site q.sides}
    (s : Fin m → Label) {y : Fin m → Site q.sides} (i : insideCut r y)
    (w : roomFor r x u (reach j (3*(n+m)+h))) :
    ‖stepTime (response q k p x s y) (3*(n+m)+h) u‖ ≤
      (2/ρ)^(3*(n+m)+h)*C*q.a^h :=
  remove_scale (norm_nonneg _) q.pos d z (b e p x s y i u _ j w)

theorem pair_seventh (k : ℤ) (l : L ∈ sizes) {ρ : ℝ} (d : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ r j : ℕ,
      (q.sides 2).val = Plane.gap r 0 → ρ ≤ (2:ℝ)^j*q.a →
      ∀ (p : Fin 1 → Label) (x : Fin 1 → Site q.sides)
        (s : Fin 1 → Label) (y : Fin 1 → Site q.sides),
        insideCut r y → ∀ u, roomFor r x u (reach j 7) →
        ‖stepTime (response q k p x s y) 7 u‖ ≤ C*q.a := by
  obtain ⟨C,t,z⟩ := one_link_smoothing k l 1 1
  refine ⟨(2/ρ)^7*C,by positivity,?_⟩
  filter_upwards [z] with q b r j e a p x s y i u w
  simpa only [pow_one] using b.interior (h:=1) d a e p s i (x:=x) (u:=u) w

end YMCS.Marked.SiteRegularity
end

end

-- AcrossProfile
section
/-! Nonnegative discrete convexity on the full integer sum coordinate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

def profile (A : Line N) (β : ℝ) (k : ℤ) (i : ℤ) := (A.entry β k i 0).re

lemma profile_at (f : Hankel A β k) {i j t : ℤ} (z : t = i+j) :
    profile A β k t = (A.entry β k i j).re := by
  unfold profile
  rw [f t 0 (-j),show t+ -j=i by omega,show 0- -j=j by omega]

lemma Walk.profile_nn (w : Walk e A u d) (f : Hankel A β k) (g : 0 ≤ β)
    {i : ℤ} (l : 2*(u-d) ≤ i) (b : i ≤ 2*(u+d)) :
    0 ≤ profile A β k i := by
  let t := i/2
  have z : i = t+t ∨ i = t+(t+1) := by unfold t; omega
  rcases z with p|p
  · rw [profile_at f p]
    have y : Admits (r:=r+1) e A t 0 := w.link.shrink (by omega) (by omega)
    exact y.nonnegative g k le_rfl
  rw [profile_at f p]
  exact (Complex.nonneg_iff.mp (w.next g k (i:=t) (by omega) (by omega))).1

lemma profile_short (f : Hankel A β k) (t : ℤ) :
    profile (short A) β k t =
      profile A β k t - 2*profile A β k (t+1) + profile A β k (t+2) := by
  have z := profile_at f (show t+1=t+1 from rfl)
  have y := profile_at f (show t+2=(t+1)+1 by omega)
  unfold profile at *
  rw [short_entry]
  simp only [Complex.sub_re,zero_add]
  linarith only [z,y]

theorem Walk.convex (w : Walk e A u (d+1)) (f : Hankel A β k) (g : 0 ≤ β)
    {i : ℤ} (l : 2*(u-d) ≤ i) (b : i+2 ≤ 2*(u+d)) :
    2*profile A β k (i+1) ≤ profile A β k i + profile A β k (i+2) := by
  have z := w.shorter.profile_nn (short_hankel f) g (i:=i) (by omega) (by omega)
  rw [profile_short f] at z
  linarith

end YMCS.Marked.SiteRegularity
end

end

-- AcrossSides
section
/-! A convex sequence cannot peak strictly above both ends. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {f : ℤ → ℝ} {l b x₀ y₀ : ℤ}

def Bend (f : ℤ → ℝ) (l b : ℤ) := ∀ t, l ≤ t → t+2 ≤ b → 2*f (t+1) ≤ f t + f (t+2)

lemma Bend.up {x₀ y₀ : ℤ} (h : Bend f l b) (a : l ≤ x₀) (c : x₀ ≤ y₀) (z : y₀ ≤ b)
    (p : f x₀ ≤ f (x₀+1)) : f x₀ ≤ f y₀ := by
  by_cases t : y₀ ≤ x₀+1
  · rcases (show x₀ = y₀ ∨ x₀+1 = y₀ by omega) with rfl|rfl
    · exact le_rfl
    · exact p
  have d := h x₀ a (by omega)
  have v : f (x₀+1) ≤ f (x₀+1+1) := by rw [show x₀+1+1=x₀+2 by omega]; linarith
  exact p.trans (Bend.up h (x₀:=x₀+1) (by omega) (by omega) z v)
termination_by (y₀-x₀).toNat
decreasing_by omega

lemma Bend.either {u v : ℤ} (h : Bend f l b) (a : l ≤ u) (c : u ≤ v) (z : v < b) :
    f v ≤ f u ∨ f v ≤ f (v+1) := by
  by_cases t : f v ≤ f (v+1)
  · exact Or.inr t
  by_cases s : u = v
  · exact Or.inl (le_of_eq (congrArg f s.symm))
  have d := h (v-1) (by omega) (by omega)
  rw [sub_add_cancel,show v-1+2=v+1 by omega] at d
  have p : f v < f (v-1) := by linarith
  rcases Bend.either h a (v:=v-1) (by omega) (by omega) with w|w
  · exact Or.inl (p.le.trans w)
  rw [sub_add_cancel] at w
  exact False.elim (p.not_ge w)
termination_by (v-u).toNat
decreasing_by omega

theorem Bend.edges (h : Bend f l b) (a : l ≤ u) (c : u ≤ v) (z : v ≤ d) (t : d ≤ b) :
    f v ≤ f u ∨ f v ≤ f d := by
  by_cases w : v = d
  · exact Or.inr (le_of_eq (congrArg f w))
  exact (h.either a c (by omega)).imp_right fun g => h.up (by omega) z t g

end YMCS.Marked.SiteRegularity
end

end

-- AcrossBlend
section
/-! Finite positive time averages with arbitrary mesh-dependent weights. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

structure Blend where
  count : ℕ
  time : Fin count → ℤ
  w : Fin count → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Blend
variable (P : Blend)

def fits (a b : ℤ) : Prop := ∀ i, a ≤ P.time i ∧ P.time i ≤ b

def mean (F : ℤ → ℝ) : ℝ := ∑ i, P.w i * F (P.time i)

def avg (F : ℤ → ℂ) : ℂ := ∑ i, (P.w i : ℂ) * F (P.time i)

lemma lower {F : ℤ → ℝ} (b : ∀ i, B ≤ F (P.time i)) : B ≤ P.mean F := by
  have h := sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (b i) (P.pos i)
  rw [← sum_mul,P.total,one_mul] at h
  exact h

lemma upper {F : ℤ → ℝ} (b : ∀ i, F (P.time i) ≤ B) : P.mean F ≤ B := by
  have h := sum_le_sum (s:=Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (b i) (P.pos i)
  rw [← sum_mul,P.total,one_mul] at h
  exact h

lemma re_avg (F : ℤ → ℂ) : (P.avg F).re = P.mean (fun i => (F i).re) := by
  simp [avg,mean,Complex.re_sum]

lemma avg_sub (F G : ℤ → ℂ) :
    P.avg F - P.avg G = P.avg (fun i => F i - G i) := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_const (z : ℂ) : P.avg (fun _ => z) = z := by
  unfold avg
  rw [← sum_mul,← Complex.ofReal_sum,P.total,Complex.ofReal_one,one_mul]

lemma bound {F : ℤ → ℂ} (b : ∀ i, ‖F (P.time i)‖ ≤ B) : ‖P.avg F‖ ≤ B := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.pos _),mean] using
    (P.upper (F:=fun i => ‖F i‖) b)

lemma approx {F : ℤ → ℂ} {z : ℂ} (b : ∀ i, ‖F (P.time i)-z‖ ≤ B) :
    ‖P.avg F-z‖ ≤ B := by
  rw [← P.avg_const z,P.avg_sub]
  exact P.bound b

end Blend

end YMCS.Marked.SiteRegularity
end

end

-- AcrossAverage
section
/-! Two normalized reflected time averages control every interior diagonal. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

def smear (A : Line N) (β : ℝ) (k : ℤ) (P : Blend) : ℝ :=
  (P.avg fun i => P.avg fun j => A.entry β k i j).re

lemma smear_low {P : Blend} (q : ∀ i j, B ≤ (A.entry β k (P.time i) (P.time j)).re) :
    B ≤ smear A β k P := by
  unfold smear
  rw [Blend.re_avg]
  apply P.lower
  intro i
  rw [Blend.re_avg]
  exact P.lower (q i)

structure Flanks (u d b : ℤ) where
  left : Blend
  right : Blend
  lo : left.fits (u-b) (u-d)
  hi : right.fits (u+d) (u+b)

variable {b : ℤ}

theorem Walk.from_averages (w : Walk e A u (b+1)) (f : Hankel A β k) (g : 0 ≤ β)
    (P : Flanks u d b) :
    Ceiling A β k u d (max (smear A β k P.left) (smear A β k P.right)) := by
  have bend : Bend (profile A β k) (2*(u-b)) (2*(u+b)) := fun _ => w.convex f g
  intro t l c
  by_cases z : ∀ i j, A.sq β k t ≤ (A.entry β k (P.left.time i) (P.left.time j)).re
  · exact le_max_of_le_left (smear_low z)
  push Not at z
  obtain ⟨i,j,z⟩ := z
  apply le_max_of_le_right
  apply smear_low
  intro m n
  have li := P.lo i
  have lj := P.lo j
  have rm := P.hi m
  have rn := P.hi n
  have h := bend.edges (u:=P.left.time i+P.left.time j) (v:=t+t)
    (d:=P.right.time m+P.right.time n) (by omega) (by omega) (by omega) (by omega)
  rw [profile_at f (show t+t=t+t from rfl),
      profile_at f (show P.left.time i+P.left.time j=_ from rfl),
      profile_at f (show P.right.time m+P.right.time n=_ from rfl)] at h
  exact h.resolve_left z.not_ge

end YMCS.Marked.SiteRegularity
end

end

-- AcrossControl
section
/-! Local control by smeared squares on either side of each word. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

def Control (e : (N 2).val = Plane.gap r 0) (A : Line N) (β : ℝ) (k : ℤ)
    (u d : ℤ) (B : ℝ) : Prop :=
  ∃ b : ℤ, d ≤ b ∧ Walk e A u (b+1) ∧ ∃ P : Flanks u d b,
    smear A β k P.left ≤ B ∧ smear A β k P.right ≤ B

lemma Control.walk (a : Control e A β k u d B) : Walk e A u d := by
  obtain ⟨_,z,w,_⟩ := a
  exact w.shrink (by omega) (by omega)

lemma Control.ceiling (a : Control e A β k u d B) (f : Hankel A β k) (g : 0 ≤ β) :
    Ceiling A β k u d B := by
  obtain ⟨_,_,w,P,l,c⟩ := a
  exact fun _ p q => (w.from_averages f g P _ p q).trans (max_le l c)

def observe (A D : Line N) (β : ℝ) (k : ℤ) (v i : ℤ) :=
  bil β k (A.front i) (D.back v)

theorem controlled_decay (f : Hankel A β k) (p : Hankel D β k) (g : 0 ≤ β)
    (a : Control e A β k u d B) (c : Control e D β k v 0 C)
    (j h : ℕ) (l : u-d ≤ t-reach j h) (z : t+reach j h ≤ u+d) :
    ((4:ℝ)^j)^h * ‖stepTime (observe A D β k v) h t‖^2 ≤ 2^h * B * C :=
  one_mixed f g (c.walk.link v (by omega) (by omega))
    (c.ceiling p g v (by omega) (by omega)) j h (a.walk.shrink l z)
    ((a.ceiling f g).shrink l z)

end YMCS.Marked.SiteRegularity
end

end

-- AcrossRegular
section
/-! Unscaled adjacent Hölder estimates from fixed smeared bounds. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

lemma strip_root {X : ℝ} (c : 0 ≤ C)
    (p : ((4:ℝ)^j)^h * X^2 ≤ 2^h * C * C) :
    ((2:ℝ)^j)^h * X ≤ 2^h * C := by
  have H : (((2:ℝ)^j)^h)^2 = ((4:ℝ)^j)^h := by
    rw [← pow_mul,mul_comm h,pow_mul,← pow_mul (2:ℝ) j 2,mul_comm j,pow_mul (2:ℝ) 2 j]
    norm_num
  have J : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,H,mul_pow]
  refine p.trans ?_
  rw [mul_assoc,← sq C]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ J (by decide)) (sq_nonneg _)

theorem controlled_regular (f : Hankel A β k) (p : Hankel D β k) (g : 0 ≤ β)
    (a : Control e A β k u d C) (c : Control e D β k v 0 C)
    (K : 0 ≤ C) (j h : ℕ) (l : u-d ≤ t-reach j h) (z : t+reach j h ≤ u+d)
    (s : 0 < ρ) (m : ρ ≤ (2:ℝ)^j*q.a) :
    ‖stepTime (observe A D β k v) h t‖ ≤ (2/ρ)^h*C*q.a^h := by
  have y := strip_root K (controlled_decay f p g a c j h l z)
  have b := remove_scale (n:=0) (h:=h) (j:=j) (C:=C)
    (norm_nonneg (stepTime (observe A D β k v) h t)) q.pos s m
  simpa only [zero_add,pow_zero,mul_one] using b (by simpa using y)

theorem controlled_step (f : Hankel A β k) (p : Hankel D β k) (g : 0 ≤ β)
    (a : Control e A β k u d C) (c : Control e D β k v 0 C)
    (K : 0 ≤ C) (j : ℕ) (l : u-d ≤ t-reach j 1) (z : t+reach j 1 ≤ u+d)
    (s : 0 < ρ) (m : ρ ≤ (2:ℝ)^j*q.a) :
    ‖observe A D β k v t - observe A D β k v (t+1)‖ ≤ (2/ρ)*C*q.a := by
  simpa only [stepTime,pow_one] using controlled_regular f p g a c K j 1 l z s m

end YMCS.Marked.SiteRegularity
end

end

-- AcrossDistance
section
/-! Telescoping in physical distance, with both signs of the shift. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {F : ℤ → ℂ}

lemma march {u v : ℤ} (a : u ≤ v) (b : ∀ i, u ≤ i → i < v → ‖F i-F (i+1)‖ ≤ C) :
    ‖F u-F v‖ ≤ ((v:ℝ)-u)*C := by
  by_cases h : u = v
  · subst u
    simp
  have l := b u le_rfl (by omega)
  have q := march (u:=u+1) (v:=v) (by omega)
    (fun i p z => b i (by omega) z)
  refine (norm_sub_le_norm_sub_add_norm_sub (F u) (F (u+1)) (F v)).trans ?_
  refine (add_le_add l q).trans ?_
  push_cast
  exact le_of_eq (by ring)
termination_by (v-u).toNat
decreasing_by omega

lemma distance_bound (a : u-b ≤ t) (c : t ≤ u+b)
    (p : ∀ i, u-b ≤ i → i < u+b → ‖F i-F (i+1)‖ ≤ C) :
    ‖F t-F u‖ ≤ |(t:ℝ)-u| *C := by
  rcases le_total u t with z|z
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast z : (u:ℝ) ≤ t)),norm_sub_rev]
    exact march z (fun i l r => p i (by omega) (by omega))
  rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast z : (t:ℝ) ≤ u)),neg_sub]
  exact march z (fun i l r => p i (by omega) (by omega))

theorem controlled_distance (f : Hankel A β k) (p : Hankel D β k) (g : 0 ≤ β)
    (a : Control e A β k u d C) (c : Control e D β k v 0 C)
    (K : 0 ≤ C) (j : ℕ) (s : 0 < ρ) (m : ρ ≤ (2:ℝ)^j*q.a)
    (l : u-d+reach j 1 ≤ t) (z : t ≤ u+d-reach j 1) :
    ‖observe A D β k v t - observe A D β k v u‖ ≤ (2/ρ)*C*(|(t:ℝ)-u| *q.a) := by
  rw [show (2/ρ)*C*(|(t:ℝ)-u| *q.a) = |(t:ℝ)-u| *((2/ρ)*C*q.a) by ring]
  apply distance_bound (b:=d-reach j 1) (by omega) (by omega)
  intro i y w
  exact controlled_step f p g a c K j (by omega) (by omega) s m

end YMCS.Marked.SiteRegularity
end

end

-- AcrossScale
section
/-! Choose a dyadic step that fits in a fixed physical margin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

theorem choose_step (q : Mesh 1) (p : 0 < ρ) (l : q.a ≤ ρ) :
    ∃ j : ℕ, ρ ≤ (2:ℝ)^j*q.a ∧ (reach j 1 : ℝ)*q.a ≤ 3*ρ := by
  have z : ∃ j : ℕ, ρ ≤ (2:ℝ)^j*q.a := by
    obtain ⟨j,h⟩ := pow_unbounded_of_one_lt (ρ/q.a) (by norm_num : (1:ℝ) < 2)
    exact ⟨j,((div_lt_iff₀ q.pos).mp h).le⟩
  have y := Nat.find_spec z
  have h : (2:ℝ)^(Nat.find z)*q.a ≤ 2*ρ := by
    cases w : Nat.find z with
    | zero => rw [pow_zero,one_mul]; linarith
    | succ j =>
      have a := Nat.find_min z (show j < Nat.find z by omega)
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge a) (by norm_num)
  refine ⟨_,y,?_⟩
  simp only [reach,Nat.cast_one,one_mul,Int.cast_add,Int.cast_pow,Int.cast_one,Int.cast_ofNat]
  linarith

lemma room_at_scale (p : 0 < ρ) (a : q.a ≤ ρ) (b : 4*ρ ≤ (d:ℝ)*q.a)
    (l : |(t:ℝ)-u| * q.a ≤ ρ) :
    ∃ j : ℕ, ρ ≤ (2:ℝ)^j*q.a ∧ u-d+reach j 1 ≤ t ∧ t ≤ u+d-reach j 1 := by
  obtain ⟨j,m,s⟩ := choose_step q p a
  refine ⟨j,m,?_⟩
  rw [← abs_of_pos q.pos,← abs_mul,abs_le] at l
  have y : (u:ℝ)-d+(reach j 1:ℝ) ≤ t := by
    apply le_of_mul_le_mul_right _ q.pos
    linarith
  have w : (t:ℝ) ≤ u+(d:ℝ)-(reach j 1:ℝ) := by
    apply le_of_mul_le_mul_right _ q.pos
    linarith
  exact ⟨by exact_mod_cast y,by exact_mod_cast w⟩

end YMCS.Marked.SiteRegularity
end

end

-- AcrossSystem
section
/-! A mixed word and its two diagonal time probes on the actual YM–CS lattice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

structure Twin (n m : ℕ) where
  q : Mesh 1
  k : ℤ
  p : Fin n → Label
  x : Fin n → Site q.sides
  s : Fin m → Label
  y : Fin m → Site q.sides

namespace Twin

variable (T : Twin n m)

def first := trajectory T.q.a (beta 1 T.q.a) T.k T.p T.x
def second := trajectory T.q.a (beta 1 T.q.a) T.k T.s T.y

def corr (i j : ℤ) :=
  crossed T.q.a (beta 1 T.q.a) T.k T.p (later T.x i) T.s (later T.y j)

def value := T.corr 0 0

def test (P Q : Blend) := P.avg fun i => Q.avg fun j => T.corr i j

lemma at_sum (i j : ℤ) : T.corr i j = T.corr (i+j) 0 := by
  unfold corr
  rw [cross_move _ _ _ _ _ _ _ i j j,sub_self]

lemma unshifted : T.value = crossed T.q.a (beta 1 T.q.a) T.k T.p T.x T.s T.y := by
  have z {l : ℕ} (x : Fin l → Site T.q.sides) : Shell.later x 0 = x := by
    funext i
    simp only [Shell.later,clock_zero,add_zero]
  rw [value,corr,z,z]

def guarded (ρ C : ℝ) : Prop :=
  T.q.a ≤ ρ ∧ ∃ (r : ℕ) (e : (T.q.sides 2).val = Plane.gap r 0) (d : ℤ),
    4*ρ ≤ (d:ℝ)*T.q.a ∧ Control e T.first (beta 1 T.q.a) T.k 0 d C ∧
    Control e T.second (beta 1 T.q.a) T.k 0 0 C

lemma nearby (a : T.guarded ρ C) (p : 0 < ρ) (c : 0 ≤ C)
    {i j : ℤ} (z : |(i:ℝ)+j| * T.q.a ≤ ρ) :
    ‖T.corr i j - T.value‖ ≤ (2/ρ)*C*(|(i:ℝ)+j| * T.q.a) := by
  obtain ⟨l,r,e,d,b,y,w⟩ := a
  obtain ⟨m,v,o,h⟩ := room_at_scale (u:=0) (t:=i+j) p l b (by simpa using z)
  have k := controlled_distance (trajectory_hankel _ _ _ T.p T.x)
    (trajectory_hankel _ _ _ T.s T.y) (beta_pos T.q).le y w c m p v o h
  rw [T.at_sum]
  rw [Int.cast_add,Int.cast_zero,sub_zero] at k
  exact k

end Twin

end YMCS.Marked.SiteRegularity
end

end

-- AcrossProbe
section
/-! Quantitative approximation by a product of two normalized time probes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

def Blend.radius (P : Blend) (a η : ℝ) : Prop := ∀ i, |(P.time i : ℝ)| * a ≤ η

lemma sum_small (a : P₁.radius q.a (η/2)) (b : P₂.radius q.a (η/2))
    (i : Fin P₁.count) (j : Fin P₂.count) :
    |(P₁.time i:ℝ)+P₂.time j| * q.a ≤ η := by
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) q.pos.le).trans ?_
  rw [add_mul]
  linarith only [a i,b j]

theorem Twin.approx (g : T.guarded ρ C) (p : 0 < ρ) (c : 0 ≤ C) (l : η ≤ ρ)
    (a : P₁.radius T.q.a (η/2)) (b : P₂.radius T.q.a (η/2)) :
    ‖T.test P₁ P₂ - T.value‖ ≤ (2/ρ)*C*η := by
  apply P₁.approx
  intro i
  apply P₂.approx
  intro j
  have h := sum_small a b i j
  exact (T.nearby g p c (h.trans l)).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem Twin.bound (g : T.guarded ρ C) (c : 0 ≤ C) (p : 0 < ρ) : ‖T.value‖ ≤ C := by
  obtain ⟨l,r,e,d,b,y,w⟩ := g
  have z : 0 ≤ d := by
    have m : 0 ≤ (d:ℝ)*T.q.a := by linarith
    have : 0 ≤ (d:ℝ) := nonneg_of_mul_nonneg_left m T.q.pos
    exact_mod_cast this
  have k := controlled_decay (trajectory_hankel _ _ _ T.p T.x)
    (trajectory_hankel _ _ _ T.s T.y) (beta_pos T.q).le y w 0 0 (t:=0)
    (by simp [reach,z]) (by simp [reach,z])
  have v := strip_root c k
  simp only [pow_zero,one_mul,stepTime] at v
  exact v

end YMCS.Marked.SiteRegularity
end

end

-- AcrossTight
section
/-! Transfer convergence through arbitrarily accurate limiting measurements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

theorem from_balls [H.NeBot] (p : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ, ∀ᶠ i in H, ‖F i-z‖ < ε) :
    ∃ z : ℂ, Tendsto F H (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε e
  obtain ⟨z,w⟩ := p (ε/2) (by positivity)
  refine ⟨{v : ℂ | ‖v-z‖ < ε/2},w,?_⟩
  intro v a x b
  change ‖v-z‖ < ε/2 at a
  change ‖x-z‖ < ε/2 at b
  rw [dist_eq_norm]
  have h := norm_sub_le_norm_sub_add_norm_sub v z x
  rw [norm_sub_rev z x] at h
  linarith only [a,b,h]

theorem from_nearby_limits [H.NeBot]
    (p : ∀ ε : ℝ, 0 < ε → ∃ (G : ι → ℂ) (z : ℂ), Tendsto G H (𝓝 z) ∧
      ∀ᶠ i in H, ‖G i - F i‖ ≤ ε) : ∃ z : ℂ, Tendsto F H (𝓝 z) := by
  refine from_balls ?_
  intro ε e
  obtain ⟨G,z,q,r⟩ := p (ε/2) (by positivity)
  refine ⟨z,?_⟩
  filter_upwards [r,Metric.tendsto_nhds.mp q (ε/2) (by positivity)] with i a b
  rw [dist_eq_norm] at b
  have h := norm_sub_le_norm_sub_add_norm_sub (F i) (G i) z
  rw [norm_sub_rev (F i) (G i)] at h
  linarith only [a,b,h]

lemma choose_radius (p : 0 < ρ) (c : 0 ≤ C) {ε : ℝ} (a : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ρ ∧ (2/ρ)*C*η ≤ ε := by
  let M := (2/ρ)*C
  have m : 0 ≤ M := by unfold M; positivity
  let t := min ρ (ε/(M+1))
  have h : 0 < t := by unfold t; positivity
  have z := (le_div_iff₀ (by positivity : 0 < M+1)).mp
    (show t ≤ ε/(M+1) from min_le_right _ _)
  exact ⟨t,h,min_le_left _ _,show M*t ≤ ε by linarith⟩

end YMCS.Marked.SiteRegularity
end

end

-- AcrossWeak
section
/-! Convergence of normalized time averages at fixed physical widths implies point convergence. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

def timeTests (H : Filter ι) (U : ι → Twin n m) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ (P Q : ι → Blend) (z : ℂ),
    Tendsto (fun i => (U i).test (P i) (Q i)) H (𝓝 z) ∧
    ∀ᶠ i in H, (P i).radius (U i).q.a (η/2) ∧ (Q i).radius (U i).q.a (η/2)

theorem point_of_time_tests [H.NeBot] (p : 0 < ρ) (c : 0 ≤ C)
    (h : ∀ᶠ i in H, (U i).guarded ρ C) (w : timeTests H U) :
    ∃ z : ℂ, Tendsto (fun i => (U i).value) H (𝓝 z) := by
  apply from_nearby_limits
  intro ε a
  obtain ⟨η,s,l,k⟩ := choose_radius p c a
  obtain ⟨P,Q,z,r,b⟩ := w η s
  refine ⟨_,_,r,?_⟩
  filter_upwards [h,b] with i g q
  exact (Twin.approx g p c l q.1 q.2).trans k

theorem time_tests_error [H.NeBot] (p : 0 < ρ) (c : 0 ≤ C)
    (h : ∀ᶠ i in H, (U i).guarded ρ C) {z v : ℂ}
    (t : Tendsto (fun i => (U i).value) H (𝓝 z))
    (l : η ≤ ρ) {P Q : ι → Blend}
    (b : ∀ᶠ i in H, (P i).radius (U i).q.a (η/2) ∧ (Q i).radius (U i).q.a (η/2))
    (r : Tendsto (fun i => (U i).test (P i) (Q i)) H (𝓝 v)) :
    ‖v-z‖ ≤ (2/ρ)*C*η := by
  apply le_of_tendsto (r.sub t).norm
  filter_upwards [h,b] with i g q
  exact Twin.approx g p c l q.1 q.2

end YMCS.Marked.SiteRegularity
end

end

-- AcrossBoxes
section
/-! Explicit normalized boxes, with fixed physical width before passage to the limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

def box (u : ℤ) (l : ℕ) : Blend where
  count := l+1
  time i := u+i.val
  w _ := ((l:ℝ)+1)⁻¹
  pos _ := by positivity
  total := by
    simp only [sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact mul_inv_cancel₀ (by positivity)

lemma box_fits (u : ℤ) (l : ℕ) : (box u l).fits u (u+l) := by
  intro i
  have hi : i.val < l+1 := i.isLt
  change u ≤ u+(i.val:ℤ) ∧ u+(i.val:ℤ) ≤ u+l
  omega

def lengthAt (q : Mesh 1) (η : ℝ) : ℕ := ⌊η/q.a⌋₊

lemma length_max (q : Mesh 1) (s : 0 ≤ η) :
    (lengthAt q η : ℝ)*q.a ≤ η := by
  apply (le_div_iff₀ q.pos).mp
  exact Nat.floor_le (div_nonneg s q.pos.le)

lemma length_min (q : Mesh 1) (η : ℝ) :
    η-q.a ≤ (lengthAt q η : ℝ)*q.a := by
  have b := (div_lt_iff₀ q.pos).mp (Nat.lt_floor_add_one (η/q.a))
  unfold lengthAt
  linarith

def probeBox (q : Mesh 1) (η : ℝ) := box 0 (lengthAt q η)

lemma probeBox_radius (q : Mesh 1) (s : 0 ≤ η) : (probeBox q η).radius q.a η := by
  intro i
  have v := box_fits 0 (lengthAt q η) i
  have w : |((probeBox q η).time i:ℝ)| ≤ lengthAt q η := by
    rw [abs_of_nonneg (by exact_mod_cast v.1)]
    exact_mod_cast (by simpa using v.2 : (box 0 (lengthAt q η)).time i ≤ (lengthAt q η:ℤ))
  exact (mul_le_mul_of_nonneg_right w q.pos.le).trans (length_max q s)

theorem length_grows (s : 0 < η) {V : ι → Mesh 1} (p : Tendsto (fun i => (V i).a) H (𝓝 0)) :
    Tendsto (fun i => lengthAt (V i) η) H atTop := by
  apply tendsto_atTop.2
  intro b
  have a := p.eventually (gt_mem_nhds (show 0 < η/((b:ℝ)+1) by positivity))
  filter_upwards [a] with i l
  have z := (lt_div_iff₀ (by positivity : (0:ℝ) < b+1)).mp l
  apply Nat.le_floor
  apply (le_div_iff₀ (V i).pos).mpr
  linarith [(V i).pos]

end YMCS.Marked.SiteRegularity
end

end

-- AcrossFlank
section
/-! Translate the two reflected box bounds into the local hypotheses for regularity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

def leftBox (j : ℕ) := box (-2*(j:ℤ)) j
def rightBox (j : ℕ) := box (j:ℤ) j

def boxFlanks (j : ℕ) (h : d ≤ j) : Flanks 0 d (2*j) where
  left := leftBox j
  right := rightBox j
  lo i := by
    have t := box_fits (-2*(j:ℤ)) j i
    unfold leftBox
    clear * - h t
    constructor <;> omega
  hi i := by
    have t := box_fits (j:ℤ) j i
    unfold rightBox
    clear * - h t
    constructor <;> omega

def boxesBelow (A : Line N) (β : ℝ) (k : ℤ) (j : ℕ) (C : ℝ) : Prop :=
  smear A β k (leftBox j) ≤ C ∧ smear A β k (rightBox j) ≤ C

lemma controlled_boxes (v : Walk e A 0 (2*(j:ℤ)+1))
    (c : boxesBelow A β k j C) (h : d ≤ j) : Control e A β k 0 d C :=
  ⟨2*(j:ℤ),by omega,v,boxFlanks j h,c⟩

def breadth (q : Mesh 1) (ρ : ℝ) := lengthAt q (5*ρ)

lemma breadth_min (h : q.a ≤ ρ) : 4*ρ ≤ (breadth q ρ : ℝ)*q.a := by
  unfold breadth
  linarith [length_min q (5*ρ)]

def Twin.sidesFit (T : Twin n m) (ρ : ℝ) : Prop :=
  ∃ r : ℕ, (T.q.sides 2).val = Plane.gap r 0 ∧
    roomFor r T.x 0 (2*(breadth T.q ρ:ℤ)+1) ∧
    roomFor r T.y 0 (2*(breadth T.q ρ:ℤ)+1)

def Twin.four (T : Twin n m) (ρ C : ℝ) : Prop :=
  boxesBelow T.first (beta 1 T.q.a) T.k (breadth T.q ρ) C ∧
  boxesBelow T.second (beta 1 T.q.a) T.k (breadth T.q ρ) C

theorem Twin.guard (h : T.q.a ≤ ρ) (s : T.sidesFit ρ) (b : T.four ρ C) : T.guarded ρ C := by
  obtain ⟨r,e,l,w⟩ := s
  refine ⟨h,r,e,(breadth T.q ρ:ℤ),?_,?_,?_⟩
  · exact_mod_cast breadth_min h
  · exact controlled_boxes (walking e _ _ _ T.p l) b.1 le_rfl
  · exact controlled_boxes (walking e _ _ _ T.s w) b.2 (by omega)

end YMCS.Marked.SiteRegularity
end

end

-- AcrossRecovery
section
/-! A countable family of fixed physical box tests recovers the mixed continuum value. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

def width (ρ : ℝ) (l : ℕ) : ℝ := ρ / ((l:ℝ)+1)

lemma width_small (p : 0 < ρ) (s : 0 < η) :
    ∃ l : ℕ, 0 < width ρ l ∧ width ρ l ≤ η := by
  obtain ⟨l,h⟩ := exists_nat_gt (ρ/η)
  refine ⟨l,div_pos p (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (l:ℝ)+1)).mpr
  linarith [(div_lt_iff₀ s).mp h]

def Twin.boxTest (T : Twin n m) (ρ : ℝ) (l : ℕ) : ℂ :=
  let P := probeBox T.q (width ρ l/2)
  T.test P P

def boxLimits (H : Filter ι) (U : ι → Twin n m) (ρ : ℝ) : Prop :=
  ∀ l : ℕ, ∃ z : ℂ, Tendsto (fun i => (U i).boxTest ρ l) H (𝓝 z)

lemma tests_of_boxes (p : 0 < ρ) (w : boxLimits H U ρ) : timeTests H U := by
  intro η s
  obtain ⟨l,t,v⟩ := width_small p s
  obtain ⟨z,h⟩ := w l
  let P : ι → Blend := fun i => probeBox (U i).q (width ρ l/2)
  refine ⟨P,P,z,h,Eventually.of_forall fun i => ?_⟩
  have b : (P i).radius (U i).q.a (η/2) :=
    fun j => (probeBox_radius _ (by positivity : 0 ≤ width ρ l/2) j).trans (by linarith)
  exact ⟨b,b⟩

theorem point_of_boxes [H.NeBot] (p : 0 < ρ) (c : 0 ≤ C)
    (a : Tendsto (fun i => (U i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (U i).sidesFit ρ) (b : ∀ᶠ i in H, (U i).four ρ C)
    (w : boxLimits H U ρ) : ∃ z : ℂ, Tendsto (fun i => (U i).value) H (𝓝 z) := by
  refine point_of_time_tests p c ?_ (tests_of_boxes p w)
  filter_upwards [a.eventually (gt_mem_nhds p),h,b] with i l s y
  exact Twin.guard (le_of_lt l) s y

end YMCS.Marked.SiteRegularity
end

end

-- AcrossSubbox
section
/-! Domination of a subaverage by a larger positive average. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

structure Subsample (P Q : Blend) where
  index : Fin P.count → Fin Q.count
  unique : Function.Injective index
  time : ∀ i, P.time i = Q.time (index i)
  ratio : ∀ i, P.w i ≤ 4*Q.w (index i)

lemma Subsample.bound {P Q : Blend} (a : Subsample P Q) {f : ℤ → ℝ}
    (p : ∀ i, 0 ≤ f (Q.time i)) : P.mean f ≤ 4*Q.mean f := by
  let g (i : Fin Q.count) := 4*(Q.w i * f (Q.time i))
  have z : P.mean f ≤ ∑ i, g (a.index i) := by
    apply sum_le_sum
    intro i _
    rw [a.time]
    exact (mul_le_mul_of_nonneg_right (a.ratio i) (p _)).trans_eq (mul_assoc _ _ _)
  rw [← sum_image a.unique.injOn] at z
  unfold Blend.mean
  rw [Finset.mul_sum]
  exact z.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (by norm_num) (mul_nonneg (Q.pos i) (p i))))

def broad (j : ℕ) := box (-2*(j:ℤ)) (4*j)

def box_subsample (j : ℕ) (u : ℤ) (l : -2*(j:ℤ) ≤ u) (h : u ≤ j) :
    Subsample (box u j) (broad j) where
  index i := ⟨(u+2*(j:ℤ)).toNat+i.val,by
    have y : i.val < j+1 := i.isLt
    change _ < 4*j+1
    clear * - l h y
    omega⟩
  unique := by
    intro i k p
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val p)
  time i := by
    change u + (i.val:ℤ) = -2*(j:ℤ) + ((↑((u+2*(j:ℤ)).toNat+i.val)):ℤ)
    clear * - l i
    omega
  ratio i := by
    change ((j:ℝ)+1)⁻¹ ≤ 4*((↑(4*j:ℕ):ℝ)+1)⁻¹
    push_cast
    rw [← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith

end YMCS.Marked.SiteRegularity
end

end

-- AcrossBroad
section
/-! A single symmetric average for each word controls both exterior squares. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

theorem Subsample.squares {P Q : Blend} (a : Subsample P Q)
    (w : ∀ i j, 0 ≤ (A.entry β k (Q.time i) (Q.time j)).re) :
    smear A β k P ≤ 16*smear A β k Q := by
  simp only [smear,Blend.re_avg]
  let f (t : ℤ) := Q.mean fun y => (A.entry β k t y).re
  have g : ∀ i, 0 ≤ f (Q.time i) := fun i => Q.lower (w i)
  have b := a.bound g
  have z : P.mean (fun i => P.mean (fun j => (A.entry β k i j).re)) ≤ 4*P.mean f := by
    unfold Blend.mean
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [a.time i,mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (a.bound (f:=fun t => (A.entry β k (Q.time (a.index i)) t).re) (w (a.index i))) (P.pos _)
  change _ ≤ 16 * Q.mean f
  linarith only [z,b]

lemma Walk.broad_entries (w : Walk e A 0 (2*(j:ℤ)+1)) (f : Hankel A β k) (g : 0 ≤ β)
    (i l : Fin (broad j).count) :
    0 ≤ (A.entry β k ((broad j).time i) ((broad j).time l)).re := by
  have q (s : Fin (broad j).count) :
      -2*(j:ℤ) ≤ (broad j).time s ∧ (broad j).time s ≤ -2*(j:ℤ)+(↑(4*j:ℕ):ℤ) :=
    box_fits _ _ s
  rw [← profile_at f (t:=(broad j).time i+(broad j).time l) rfl]
  have y := q i
  have z := q l
  exact w.profile_nn f g (by omega) (by omega)

theorem Walk.broad_sides (w : Walk e A 0 (2*(j:ℤ)+1)) (f : Hankel A β k) (g : 0 ≤ β)
    (b : smear A β k (broad j) ≤ C) : boxesBelow A β k j (16*C) := by
  have p := w.broad_entries f g
  have z := mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 16)
  exact ⟨((box_subsample j (-2*(j:ℤ)) le_rfl (by omega)).squares p).trans z,
    ((box_subsample j j (by omega) le_rfl).squares p).trans z⟩

end YMCS.Marked.SiteRegularity
end

end

-- AcrossReduction
section
/-! Recovery from a single real upper bound and a sequence of signed box limits. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

def Twin.broadSum (T : Twin n m) (ρ : ℝ) :=
  let P := broad (breadth T.q ρ)
  let β := beta 1 T.q.a
  smear T.first β T.k P + smear T.second β T.k P

lemma Twin.reduce (s : T.sidesFit ρ) (b : T.broadSum ρ ≤ C) : T.four ρ (16*C) := by
  obtain ⟨r,e,l,w⟩ := s
  have x : Walk e T.first 0 (2*(breadth T.q ρ:ℤ)+1) :=
    walking e T.q.a (beta 1 T.q.a) T.k T.p l
  have y : Walk e T.second 0 (2*(breadth T.q ρ:ℤ)+1) :=
    walking e T.q.a (beta 1 T.q.a) T.k T.s w
  have f : Hankel T.first (beta 1 T.q.a) T.k := trajectory_hankel _ _ _ _ _
  have g : Hankel T.second (beta 1 T.q.a) T.k := trajectory_hankel _ _ _ _ _
  have a := (beta_pos T.q).le
  have z := smear_low (x.broad_entries f a)
  have q := smear_low (y.broad_entries g a)
  exact ⟨x.broad_sides f a ((le_add_of_nonneg_right q).trans b),
    y.broad_sides g a ((le_add_of_nonneg_left z).trans b)⟩

def boundedBroad (H : Filter ι) (U : ι → Twin n m) (ρ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in H, (U i).broadSum ρ ≤ C

theorem weak_to_point [H.NeBot] (p : 0 < ρ)
    (a : Tendsto (fun i => (U i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (U i).sidesFit ρ)
    (b : boundedBroad H U ρ) (w : boxLimits H U ρ) :
    ∃ z : ℂ, Tendsto (fun i => (U i).value) H (𝓝 z) := by
  obtain ⟨K,b⟩ := b
  refine point_of_boxes p (C:=16*max K 0) (by positivity) a h ?_ w
  filter_upwards [h,b] with i v q
  exact Twin.reduce v (q.trans (le_max_left _ _))

theorem broad_of_limit {v : ℝ} (w : Tendsto (fun i => (U i).broadSum ρ) H (𝓝 v)) :
    boundedBroad H U ρ :=
  ⟨v+1,(w.eventually (gt_mem_nhds (by linarith : v < v+1))).mono fun _ z => le_of_lt z⟩

end YMCS.Marked.SiteRegularity
end

end

-- AcrossRead
section
/-! Transfer the recovered mixed value to the original intrinsic field reader. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SiteRegularity
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}

open Half Reversal LinkRP
open scoped ComplexOrder
variable {r : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u v d : ℤ} {B C : ℝ} {m h j : ℕ}
variable {x : Fin n → Site N} {y : Fin m → Site N}

variable {A : Line N}

variable {D : Line N} {b t : ℤ} {ρ : ℝ}

variable {T : Twin n m} {P₁ P₂ : Blend} {η : ℝ}

variable {ι : Type*} {H : Filter ι} {F G : ι → ℂ}
variable {U : ι → Twin n m}

def Twin.obs (T : Twin n m) : Observation 1 (n+m) :=
  ⟨T.q,Fin.append T.x (reflectSite ∘ T.y),0⟩

theorem Twin.read_eq (T : Twin n m) :
    localRead T.k (Fin.append T.p T.s) T.obs = (signs T.s)⁻¹ * T.value := by
  have z : signs T.s ≠ 0 := norm_ne_zero_iff.mp (by rw [sign_norm]; norm_num)
  rw [T.unshifted,crossed_array,inv_mul_cancel_left₀ z]
  rfl

theorem recover_read [H.NeBot] (p : 0 < ρ)
    (a : Tendsto (fun i => (U i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (U i).sidesFit ρ)
    (b : boundedBroad H U ρ) (w : boxLimits H U ρ)
    {s : Fin m → Label} (fixed : ∀ᶠ i in H, (U i).s = s) :
    ∃ z : ℂ, Tendsto (fun i => localRead (U i).k (Fin.append (U i).p (U i).s) (U i).obs)
      H (𝓝 z) := by
  obtain ⟨z,t⟩ := weak_to_point p a h b w
  refine ⟨_,((tendsto_const_nhds (x:=(signs s)⁻¹)).mul t).congr' ?_⟩
  filter_upwards [fixed] with i l
  rw [(U i).read_eq,l]

end YMCS.Marked.SiteRegularity
end

end

-- ChartedCut
section
/-! A periodic time cut separating two marks and avoiding both planes at all marks. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

def Clear (x : Fin n → ℝ) (s : ℝ) :=
  ∀ j, 0 < Int.fract (x j + s) ∧ Int.fract (x j + s) ≠ 1/2

lemma avoid (x : Fin n → ℝ) (i : Fin n) {a b : ℝ} (d : 0 ≤ a) (l : a < b) (u : b ≤ 1) :
    ∃ t ∈ Set.Ioo a b, Clear x (t-x i) := by
  let bad := Set.range fun p : Fin n × Bool =>
    Int.fract (x i-x p.1 + if p.2 then (1/2:ℝ) else 0)
  have w : bad.Finite := Set.finite_range _
  have v : ¬ Set.Ioo a b ⊆ bad := fun h => Set.Ioo_infinite l (w.subset h)
  obtain ⟨t,h,q⟩ := Set.not_subset.mp v
  have ht := d.trans h.1.le
  have z := h.2.trans_le u
  refine ⟨t,h,fun j => ?_⟩
  have miss (c : Bool) :
      Int.fract (x j + (t-x i)) ≠ if c then 1/2 else 0 := by
    intro k
    obtain ⟨_,_,m,hk⟩ := Int.fract_eq_iff.mp k
    apply q
    refine ⟨(j,c),?_⟩
    change Int.fract (x i-x j + if c then (1/2:ℝ) else 0) = t
    apply Int.fract_eq_iff.mpr
    refine ⟨ht,z,-m,?_⟩
    rw [Int.cast_neg]
    linarith
  exact ⟨lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (miss false)),miss true⟩

theorem cut_exists (p : ∀ m : ℤ, x j - x i ≠ (m:ℝ)) :
    ∃ s : ℝ, Clear x s ∧ Int.fract (x i+s) < 1/2 ∧ 1/2 < Int.fract (x j+s) := by
  let d := Int.fract (x j-x i)
  have a : 0 < d := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
    intro e
    obtain ⟨m,w⟩ := Int.fract_eq_zero_iff.mp e.symm
    exact p m w.symm
  have b : d < 1 := Int.fract_lt_one _
  have h : max 0 (1/2-d) < min (1/2) (1-d) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  obtain ⟨t,⟨w,y⟩,c⟩ := avoid x i (le_max_left _ _) h (by exact (min_le_left _ _).trans (by norm_num))
  rw [max_lt_iff] at w
  rw [lt_min_iff] at y
  refine ⟨_,c,?_,?_⟩
  · rw [show x i+(t-x i)=t by ring]
    have r : Int.fract t = t := Int.fract_eq_iff.mpr
      ⟨w.1.le,by linarith,0,by simp⟩
    exact r.trans_lt y.1
  have g : Int.fract (x j+(t-x i)) = d+t := by
    apply Int.fract_eq_iff.mpr
    refine ⟨by linarith,by linarith,⌊x j-x i⌋,?_⟩
    unfold d Int.fract
    ring
  rw [g]
  linarith

end YMCS.Marked.SplitGeometry
end

end

-- ChartedFraction
section
/-! Periodic coordinate arithmetic for the integer time shift and the link reflection. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

def fraction {N : Shape} (x : Site N) := ((x 2).val:ℝ) / (N 2).val

lemma side_pos (N : Shape) : (0:ℝ) < (N 2).val := by exact_mod_cast (N 2).property

lemma unit_fraction (z : Site N) : 0 ≤ fraction z ∧ fraction z < 1 := by
  have t : ((z 2).val:ℝ) < (N 2).val := by exact_mod_cast (z 2).val_lt
  exact ⟨div_nonneg (by positivity) (side_pos N).le,(div_lt_one (side_pos N)).mpr t⟩

lemma translate_fraction (z : Site N) (u : ℤ) :
    fraction (z + clockStep N u) = Int.fract (fraction z+(u:ℝ)/(N 2).val) := by
  let y := z + clockStep N u
  have h : (↑(((z 2).val:ℤ)+u-(y 2).val) : ZMod (N 2).val) = 0 := by
    simp [Int.cast_sub,Int.cast_add,y,clockStep]
  obtain ⟨b,q⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have k := congrArg (Int.cast : ℤ → ℝ) q
  push_cast at k
  symm
  apply Int.fract_eq_iff.mpr
  refine ⟨(unit_fraction y).1,(unit_fraction y).2,b,?_⟩
  change fraction z+(u:ℝ)/(N 2).val-fraction y = _
  unfold fraction
  rw [← add_div,← sub_div,div_eq_iff (side_pos N).ne',mul_comm]
  exact k

def displacement (s : ℝ) (N : Shape) : ℤ := ⌊s*(N 2).val⌋

def shiftedNode (s : ℝ) (o : Observation 1 n) :=
  Shell.later o.node (displacement s o.grid.sides)

lemma shifted_fraction (s : ℝ) (o : Observation 1 n) (j : Fin n) :
    fraction (shiftedNode s o j) =
      Int.fract ((Torus.sample o).2 j 2 + (displacement s o.grid.sides:ℝ)/(o.grid.sides 2).val) := by
  unfold shiftedNode Shell.later
  rw [translate_fraction]
  unfold Torus.sample
  dsimp only
  rw [add_right_comm _ (o.turns j 2:ℝ),Int.fract_add_intCast]
  rfl

end YMCS.Marked.SplitGeometry
end

end

-- ChartedMoving
section
/-! Rounding error vanishes along every approaching observation, including lifted inputs. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

lemma inverse_tends (h : L ∈ sizes) (t : Tendsto V H (approach thermalNode L)) :
    Tendsto (fun i => (1:ℝ)/((V i).sides 2).val) H (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun _ w => Eventually.of_forall fun i => w.trans (one_div_pos.mpr (side_pos _))
  intro e b
  filter_upwards [t.eventually (fine_eventually h (half_pos b))] with i q
  exact (q 2).trans_lt (half_lt_self b)

lemma displacement_error (s : ℝ) (N : Shape) :
    |(displacement s N:ℝ)/(N 2).val-s| ≤ 1/(N 2).val := by
  have h := side_pos N
  rw [div_sub' h.ne',abs_div,abs_of_pos h]
  apply div_le_div_of_nonneg_right _ h.le
  unfold displacement
  have w := Int.floor_le (s*(N 2).val)
  have z := Int.lt_floor_add_one (s*(N 2).val)
  rw [abs_le]
  constructor <;> nlinarith

lemma displacement_tends (s : ℝ) (h : L ∈ sizes) (t : Tendsto V H (approach thermalNode L)) :
    Tendsto (fun i => (displacement s (V i).sides:ℝ)/((V i).sides 2).val) H (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε a
  filter_upwards [(inverse_tends h t).eventually (gt_mem_nhds a)] with i q
  rw [Real.dist_eq]
  exact (displacement_error _ _).trans_lt q

def times (X : Samples n) (j : Fin n) := X.2 j 2

lemma moving_node (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (v : Clear (times X) s) (j : Fin n) :
    Tendsto (fun i => fraction (shiftedNode s (U i) j)) H (𝓝 (Int.fract (times X j+s))) := by
  have a : Tendsto (fun i => fieldNode (U i)) H (𝓝 (0,X)) := tendsto_comap_iff.mp t
  have p : Tendsto (fun i => (Torus.sample (U i)).2 j 2) H (𝓝 (times X j)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp a.snd_nhds.snd_nhds j) 2
  have b := displacement_tends s h.1 ((grid_tends X).comp t)
  have w : times X j+s ≠ (⌊times X j+s⌋:ℝ) := by
    intro c
    have z := (v j).1
    unfold Int.fract at z
    linarith
  simp_rw [shifted_fraction]
  exact (continuousAt_fract w).tendsto.comp (p.add b)

end YMCS.Marked.SplitGeometry
end

end

-- ChartedFold
section
/-! Fold the rear sector by the exact link reflection, retaining the one-site correction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

def ahead (X : Samples n) (s : ℝ) (j : Fin n) := Int.fract (times X j+s) < 1/2

def folded (X : Samples n) (s : ℝ) (o : Observation 1 n) (j : Fin n) : Site o.grid.sides :=
  if ahead X s j then shiftedNode s o j else reflectSite (shiftedNode s o j)

def phaseAt (X : Samples n) (s : ℝ) (j : Fin n) :=
  if ahead X s j then Int.fract (times X j+s) else 1-Int.fract (times X j+s)

lemma folded_inside (v : Clear (times X) s) (j : Fin n) :
    0 < phaseAt X s j ∧ phaseAt X s j < 1/2 := by
  unfold phaseAt ahead
  split
  · exact ⟨(v j).1,by assumption⟩
  rename_i l
  have z := lt_of_le_of_ne (le_of_not_gt l) (v j).2.symm
  have w := Int.fract_lt_one (times X j+s)
  constructor <;> linarith

lemma folded_tends (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (v : Clear (times X) s) (j : Fin n) :
    Tendsto (fun i => fraction (folded X s (U i) j)) H (𝓝 (phaseAt X s j)) := by
  have a := moving_node h t v j
  unfold folded phaseAt
  by_cases l : ahead X s j
  · simp only [if_pos l]
    exact a
  simp only [if_neg l]
  have d := ((tendsto_const_nhds (x:=(1:ℝ))).sub a).sub (inverse_tends h.1 ((grid_tends X).comp t))
  rw [sub_zero] at d
  apply d.congr
  intro i
  exact (reflected_time (shiftedNode s (U i) j)).symm

def slack (q : Mesh 1) (z : Site q.sides) :=
  lengths q 2 * min (fraction z) (1/2-fraction z)

lemma slack_tends (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (v : Clear (times X) s) (j : Fin n) :
    Tendsto (fun i => slack (U i).grid (folded X s (U i) j)) H
      (𝓝 (X.1 2 * min (phaseAt X s j) (1/2-phaseAt X s j))) := by
  have a : Tendsto (fun i => fieldNode (U i)) H (𝓝 (0,X)) := tendsto_comap_iff.mp t
  have b := tendsto_pi_nhds.mp a.snd_nhds.fst_nhds 2
  have c := folded_tends h t v j
  exact b.mul (c.min (tendsto_const_nhds.sub c))

end YMCS.Marked.SplitGeometry
end

end

-- ChartedClearance
section
/-! A common positive physical margin holds eventually for every folded mark. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

def available (X : Samples n) (s ρ : ℝ) : Prop :=
  ∀ j, 18*ρ < X.1 2 * min (phaseAt X s j) (1/2-phaseAt X s j)

lemma available_small (h : X ∈ separated n) (v : Clear (times X) s) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, available X s ρ := by
  apply eventually_all.mpr
  intro j
  obtain ⟨p,c⟩ := folded_inside v j
  have a := mul_pos (h.1 2) (lt_min p (sub_pos.mpr c))
  have m : Tendsto (fun z : ℝ => 18*z) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    simpa only [mul_zero] using z.const_mul 18
  exact m.eventually (gt_mem_nhds a)

lemma all_slack (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (v : Clear (times X) s) (b : available X s ρ) :
    ∀ᶠ i in H, ∀ j, 18*ρ < slack (U i).grid (folded X s (U i) j) :=
  eventually_all.mpr fun j => (slack_tends h t v j).eventually (lt_mem_nhds (b j))

lemma slack_bounds {z : Site q.sides} (h : 18*ρ < slack q z) :
    18*ρ < q.a*(z 2).val ∧ q.a*(z 2).val+18*ρ < q.a*(q.sides 2).val/2 := by
  have a : 0 < lengths q 2 := mul_pos q.pos (side_pos _)
  have p : lengths q 2 * fraction z = q.a*(z 2).val := by
    unfold lengths fraction
    have := side_pos q.sides
    field_simp
  unfold slack at h
  rw [mul_min_of_nonneg _ _ a.le,mul_sub,p,lt_min_iff] at h
  unfold lengths at h
  constructor <;> linarith

end YMCS.Marked.SplitGeometry
end

end

-- ChartedRoom
section
/-! Pass from a physical margin to the exact discrete room for every shift in the broad box. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

lemma cast_shift (z : Site N) {u : ℤ} (a : 0 ≤ ((z 2).val:ℤ) + u)
    (b : ((z 2).val:ℤ)+u < (N 2).val) :
    (((z + clockStep N u) 2).val:ℤ) = ((z 2).val:ℤ)+u := by
  have p : (z + clockStep N u) 2 =
      (↑(((z 2).val:ℤ)+u).toNat : ZMod (N 2).val) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg a,Int.cast_add,Int.cast_natCast]
    simp [clockStep]
  rw [p,ZMod.val_natCast_of_lt (by omega),Int.toNat_of_nonneg a]

lemma room_margin (e : (N 2).val = Plane.gap r 0) {z : Site N} {j : ℕ}
    (h : LinkRP.margin r (2*j+3) z)
    {u : ℤ} (a : 0-(2*(j:ℤ)+1) ≤ u) (b : u ≤ 0+(2*(j:ℤ)+1)) :
    LinkRP.margin r 2 (z + clockStep N u) := by
  unfold Plane.gap Plane.panelWidth at e
  unfold LinkRP.margin at *
  have y := cast_shift z (u:=u) (by omega) (by omega)
  constructor <;> omega

lemma physical_margin (e : (q.sides 2).val = Plane.gap r 0) (p : 0 < ρ) (l : q.a ≤ ρ)
    {z : Site q.sides} (h : 18*ρ < slack q z) :
    LinkRP.margin r (2*breadth q ρ+3) z := by
  have f := length_max q (by positivity : 0 ≤ 5*ρ)
  obtain ⟨a,b⟩ := slack_bounds h
  have w : ((q.sides 2).val:ℝ) = 2*(r:ℝ)+4 := by
    unfold Plane.gap Plane.panelWidth at e
    exact_mod_cast (show (q.sides 2).val = 2*r+4 by omega)
  rw [w] at b
  unfold LinkRP.margin breadth
  constructor
  · have z₁ : (↑(2*lengthAt q (5*ρ)+3:ℕ):ℝ) ≤ (z 2).val := by
      apply le_of_mul_le_mul_left _ q.pos
      push_cast
      linarith
    exact_mod_cast z₁
  · have z₂ : (↑((z 2).val+(2*lengthAt q (5*ρ)+3):ℕ):ℝ) < r := by
      apply lt_of_mul_lt_mul_left _ q.pos.le
      push_cast
      linarith
    exact_mod_cast z₂

lemma folded_room (e : (q.sides 2).val = Plane.gap r 0) (p : 0 < ρ) (l : q.a ≤ ρ)
    {z : Fin n → Site q.sides} (h : ∀ i, 18*ρ < slack q (z i)) :
    roomFor r z 0 (2*(breadth q ρ:ℤ)+1) :=
  fun _ a b i => room_margin e (physical_margin e p l (h i)) a b

end YMCS.Marked.SplitGeometry
end

end

-- ChartedSectors
section
/-! Order the two nonempty sectors by a fixed equivalence of the mark labels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

structure Sectors (X : Samples n) (s : ℝ) where
  left : ℕ
  right : ℕ
  index : Fin left ⊕ Fin right ≃ Fin n
  lo : ∀ i, ahead X s (index (.inl i))
  hi : ∀ j, ¬ ahead X s (index (.inr j))
  lp : 0 < left
  rp : 0 < right

lemma make_sectors (a : ahead X s i) (c : ¬ ahead X s j) : Nonempty (Sectors X s) := by
  let P := ahead X s
  let I := {j : Fin n // P j}
  let J := {j : Fin n // ¬ P j}
  let f := (Fintype.equivFin I).symm
  let g := (Fintype.equivFin J).symm
  have z : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨⟨i,a⟩⟩
  have w : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨⟨j,c⟩⟩
  exact ⟨⟨_,_,(Equiv.sumCongr f g).trans (Equiv.sumCompl P),
    fun l => (f l).2,fun r => (g r).2,z,w⟩⟩

def splittable (X : Samples n) :=
  ∃ i j, ∀ m : ℤ, times X j - times X i ≠ (m:ℝ)

theorem position (z : splittable X) :
    ∃ s, Clear (times X) s ∧ Nonempty (Sectors X s) := by
  obtain ⟨i,j,e⟩ := z
  obtain ⟨s,v,b,w⟩ := cut_exists e
  exact ⟨s,v,make_sectors (X:=X) (s:=s) (i:=i) (j:=j) b (not_lt.mpr w.le)⟩

lemma reflect_twice (z : Site N) : reflectSite (reflectSite z) = z := by
  funext i
  by_cases h : i = 2
  · subst i
    simp [reflectSite,rev,Half.mirror]
  rw [reflected_space _ h,reflected_space _ h]

end YMCS.Marked.SplitGeometry
end

end

-- ChartedRegroup
section
/-! Regrouping and shifting a sector decomposition preserves the intrinsic product. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label}

def Sectors.twin (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (o : Observation 1 n) : Twin S.left S.right where
  q := o.grid
  k := k
  p i := p (S.index (.inl i))
  x i := folded X s o (S.index (.inl i))
  s j := p (S.index (.inr j))
  y j := folded X s o (S.index (.inr j))

lemma mean_slide (k : ℤ) (o : Observation 1 n) (p : Fin n → Label) (s : ℝ) :
    localRead k p o =
      expectation (beta 1 o.grid.a) k (LinkRP.word o.grid.a (beta 1 o.grid.a) k p (shiftedNode s o)) := by
  let a := o.grid.a
  let β := beta 1 a
  let u := displacement s o.grid.sides
  change expectation β k (LinkRP.word a β k p o.node) = _
  rw [same_expectation (slide_law (clockStep o.grid.sides u)) (fun U => density_slide _ U β k)
    _ (word_cont _ _ _ _ _)]
  exact congrArg (expectation β k) (funext (word_slide _ _ _ _ _ _))

lemma Sectors.front (S : Sectors X s) (o : Observation 1 n) (i : Fin S.left) :
    folded X s o (S.index (.inl i)) = shiftedNode s o (S.index (.inl i)) :=
  if_pos (S.lo i)

lemma Sectors.back (S : Sectors X s) (o : Observation 1 n) (j : Fin S.right) :
    reflectSite (folded X s o (S.index (.inr j))) = shiftedNode s o (S.index (.inr j)) := by
  rw [folded,if_neg (S.hi j),reflect_twice]

theorem Sectors.regroup (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (o : Observation 1 n) :
    localRead k p o =
      localRead k (Fin.append (S.twin k p o).p (S.twin k p o).s) (S.twin k p o).obs := by
  rw [mean_slide k o p s]
  unfold localRead prodMean
  refine congrArg (expectation (beta 1 o.grid.a) k) (funext fun W => ?_)
  unfold LinkRP.word
  rw [← S.index.prod_comp, Fintype.prod_sum_type]
  simp only [Fin.prod_univ_add,Twin.obs,Sectors.twin,Fin.append_left,Fin.append_right,
    Function.comp_apply,S.front,S.back]

end YMCS.Marked.SplitGeometry
end

end

-- ChartedEven
section
/-! The existing stride recovery applies to the constant stride two. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

def pairStep (_ : ℝ) := (2:ℕ)

theorem covers_two : Covers pairStep := by
  intro l
  refine ⟨l,fun L => ⟨fun _ => by exact (by decide : 0 < (2:ℕ)),⟨le_rfl,?_⟩,?_⟩⟩
  · simpa only [bySpacing,pairStep,Nat.cast_ofNat,zero_mul] using
      (spacing L).mul_const (2:ℝ)
  · have z (q : Mesh 1) :
        (q.a * bySpacing pairStep q)^(l+1)/q.a^l = q.a*(2:ℝ)^(l+1) := by
      simp only [bySpacing,pairStep,Nat.cast_ofNat,mul_pow,pow_succ q.a]
      have a := q.pos
      field_simp
    simp_rw [z]
    simpa only [zero_mul] using (spacing L).mul_const ((2:ℝ)^(l+1))

def evens (X : Samples n) := strideNode pairStep univ X

theorem even_tends (X : Samples n) :
    Tendsto (fun o : Observation 1 n => o) (evens X) (approach fieldNode X) :=
  tendsto_id.mono_right (stride_le _ _ _)

lemma even_divides (X : Samples n) :
    ∀ᶠ o in evens X, 2 ∣ (o.grid.sides 2).val := by
  filter_upwards [on_stride (tendsto_id : Tendsto id (evens X) (strideNode pairStep univ X))] with o z
  exact z 2 (mem_univ _)

lemma even_panel (h : X ∈ separated n) :
    ∀ᶠ o in evens X, ∃ r : ℕ, (o.grid.sides 2).val = Plane.gap r 0 := by
  have t := (grid_tends X).comp (even_tends X)
  have v : Tendsto (fun o : Observation 1 n => thermalNode o.grid) (evens X) (𝓝 (0,X.1)) :=
    tendsto_comap_iff.mp t
  filter_upwards [even_divides X,eventually_tall (r:=Observation.grid) v.fst_nhds h.1 v.snd_nhds 4]
    with o p b
  have y := b 2
  refine ⟨(o.grid.sides 2).val/2-2,?_⟩
  unfold Plane.gap Plane.panelWidth
  omega

end YMCS.Marked.SplitGeometry
end

end

-- ChartedFit
section
/-! The signed box-test hypotheses now have the required support for all even approaches. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

theorem mesh_shrinks (X : Samples n) :
    Tendsto (fun o => o.grid.a) (evens X) (𝓝 0) :=
  (spacing X.1).comp ((grid_tends X).comp (even_tends X))

lemma Sectors.fits (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (v : Clear (times X) s) (c : 0 < ρ) (b : available X s ρ) :
    ∀ᶠ o in evens X, (S.twin k p o).sidesFit ρ := by
  filter_upwards [even_panel h,(mesh_shrinks X).eventually (gt_mem_nhds c),
    all_slack h (even_tends X) v b] with o e y z
  obtain ⟨r,e⟩ := e
  exact ⟨r,e,folded_room e c (le_of_lt y) (fun i => z (S.index (.inl i))),
    folded_room e c (le_of_lt y) (fun j => z (S.index (.inr j)))⟩

def Sectors.tests (S : Sectors X s) (k : ℤ) (p : Fin n → Label) (ρ : ℝ) : Prop :=
  boundedBroad (evens X) (S.twin k p) ρ ∧ boxLimits (evens X) (S.twin k p) ρ

theorem Sectors.recovers (S : Sectors X s) (h : X ∈ separated n) (v : Clear (times X) s)
    (c : 0 < ρ) (b : available X s ρ) (w : S.tests k p ρ) :
    ∃ z, Tendsto (localRead k p) (evens X) (𝓝 z) := by
  by_cases a : (evens X).NeBot
  · haveI := a
    obtain ⟨z,t⟩ := recover_read c (U:=S.twin k p)
      (mesh_shrinks X) (S.fits k p h v c b) w.1 w.2
      (s:=fun j => p (S.index (.inr j))) (Eventually.of_forall fun _ => rfl)
    exact ⟨z,t.congr fun o => (S.regroup k p o).symm⟩
  have z : evens X = ⊥ := not_neBot.mp a
  exact ⟨0,by rw [z]; exact tendsto_bot⟩

end YMCS.Marked.SplitGeometry
end

end

-- ChartedDirection
section
/-! A cyclic rotation always exposes a splittable time direction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

def Good (k : ℤ) (X : Samples n) :=
  ∀ p : Fin n → Label, ∃ z, Tendsto (localRead k p) (evens X) (𝓝 z)

lemma even_rotate (X : Samples n) : Tendsto rotateObs (evens X) (evens (rotateData X)) := by
  refine tendsto_inf.mpr ⟨(rotate_limit X).mono_left (stride_le _ _ _),tendsto_principal.mpr ?_⟩
  filter_upwards [on_stride (tendsto_id : Tendsto id (evens X) (strideNode pairStep univ X))] with o a
  exact fun d _ => a (cyc d) (mem_univ _)

lemma Good.returning (w : Good k (rotateData X)) : Good k X := by
  intro p
  obtain ⟨z,t⟩ := w (backLabel ∘ p)
  exact ⟨z,(t.comp (even_rotate X)).congr fun o => rotate_local _ _ o⟩

lemma axis_options (d : Axis) : d = 2 ∨ d = cyc 2 ∨ d = cyc (cyc 2) := by
  fin_cases d <;> decide

theorem some_direction (h : X ∈ separated n) (a : 2 ≤ n) :
    splittable X ∨ splittable (rotateData X) ∨ splittable (rotateData (rotateData X)) := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  obtain ⟨d,p⟩ := h.2 j i (by simp [i,j])
  rcases axis_options d with rfl|rfl|rfl
  · exact Or.inl ⟨i,j,p⟩
  · exact Or.inr (Or.inl ⟨i,j,p⟩)
  · exact Or.inr (Or.inr ⟨i,j,p⟩)

theorem all_directions (h : X ∈ separated n) (a : 2 ≤ n)
    (p : ∀ Y ∈ separated n, splittable Y → Good k Y) : Good k X := by
  rcases some_direction h a with v|v|v
  · exact p X h v
  · exact (p _ (rotate_separated h) v).returning
  exact (p _ (rotate_separated (rotate_separated h)) v).returning.returning

end YMCS.Marked.SplitGeometry
end

end

-- ChartedTorus
section
/-! A sufficient signed time-average criterion for the full fixed-torus construction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

def SectorTests (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ,
      0 < ρ ∧ available X s ρ ∧ S.tests k p ρ

def AllCuts (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, ∀ s : ℝ, Clear (times X) s →
    ∀ (S : Sectors X s) (p : Fin n → Label), ∀ᶠ ρ : ℝ in 𝓝[>] 0, S.tests k p ρ

theorem AllCuts.select (w : AllCuts k) : SectorTests k := by
  intro n a X h z p
  obtain ⟨s,v,⟨S⟩⟩ := position z
  have f : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,b,q,g⟩ := (f.and ((available_small h v).and (w n a X h s v S p))).exists
  exact ⟨s,v,S,ρ,b,q,g⟩

theorem SectorTests.on_even (w : SectorTests k) (h : X ∈ separated n) (a : 2 ≤ n) :
    Good k X := by
  apply all_directions h a
  intro Y y q p
  obtain ⟨s,v,S,ρ,c,b,g⟩ := w n a Y y q p
  exact S.recovers y v c b g

theorem products_of_boxes (w : SectorTests (l:ℤ)) : SeparatedProducts (l:ℤ) := by
  apply (stride_all l covers_two).mpr
  intro n a p X h
  exact w.on_even h a p

theorem torus_of_boxes (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R)
    (f : FirstEstimate (k.natAbs:ℤ)) (w : SectorTests (k.natAbs:ℤ)) :
    FixedTorusLimit g k R :=
  (reduced_abs k a b).mpr ⟨f,products_of_boxes w⟩

theorem torus_of_all_cuts (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R)
    (f : FirstEstimate (k.natAbs:ℤ)) (w : AllCuts (k.natAbs:ℤ)) :
    FixedTorusLimit g k R :=
  torus_of_boxes k a b f w.select

end YMCS.Marked.SplitGeometry
end

end

-- ChartedQuantile
section
/-! Pair unequal boxes by shared normalized times on a common finer grid. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

abbrev UnitTime := Set.Icc (0:ℝ) 1

def param {m : ℕ} (i : Fin m) : UnitTime :=
  ⟨(i.val:ℝ)/m,div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast i.isLt.le) (by positivity)⟩

def quant (m : ℕ) (t : UnitTime) : ℕ := ⌊t.val*m⌋₊

lemma param_step {m n : ℕ} (i : Fin m) (j : Fin n) :
    quant m (param (finProdFinEquiv (i,j))) = i.val := by
  have hm : (0:ℝ) < m := by exact_mod_cast ((Nat.zero_le _).trans_lt i.isLt)
  have hn : (0:ℝ) < n := by exact_mod_cast ((Nat.zero_le _).trans_lt j.isLt)
  have y : (j.val:ℝ) < n := by exact_mod_cast j.isLt
  change ⌊(((↑(j.val+n*i.val:ℕ):ℝ)/(↑(m*n:ℕ):ℝ))*m)⌋₊ = i.val
  push_cast
  have z : ((j.val:ℝ)+n*i.val) / (m*n:ℝ)*m = i.val+(j.val:ℝ)/n := by
    field_simp
    ring
  rw [z]
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  exact ⟨le_add_of_nonneg_right (by positivity),add_lt_add_right ((div_lt_one hn).mpr y) _⟩

def uniform (m : ℕ) (f : UnitTime → ℂ) :=
  (m:ℂ)⁻¹ * ∑ i : Fin m, f (param i)

def plain (m : ℕ) (f : ℕ → ℂ) :=
  (m:ℂ)⁻¹ * ∑ i : Fin m, f i.val

theorem refine_uniform (m n : ℕ) (p : 0 < n) (f : ℕ → ℂ) :
    uniform (m*n) (fun t => f (quant m t)) = plain m f := by
  unfold uniform plain
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type]
  simp only [param_step,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,Nat.cast_mul]
  have h : (n:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  rw [mul_inv_rev,← mul_assoc, mul_right_comm _ _ (n:ℂ)]
  field_simp

end YMCS.Marked.SplitGeometry
end

end

-- ChartedDouble
section
/-! Exact refinement and a sup-norm estimate for double time averages. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

abbrev SquareTime := UnitTime × UnitTime

def average2 (n : ℕ) (F : SquareTime → ℂ) :=
  uniform n fun t => uniform n fun u => F (t,u)

def discretize (n : ℕ) (F : ℕ → ℕ → ℂ) (p : SquareTime) :=
  F (quant n p.1) (quant n p.2)

def sum2 (n : ℕ) (F : ℕ → ℕ → ℂ) :=
  plain n fun i => plain n (F i)

lemma refine_double (m n : ℕ) (b : 0 < n) (F : ℕ → ℕ → ℂ) :
    average2 (m*n) (discretize m F) = sum2 m F := by
  unfold average2 discretize sum2
  simp only [refine_uniform m n b]
  exact refine_uniform m n b (fun i => plain m (F i))

lemma unit_bound {F : UnitTime → ℂ} (h : 0 < n) (b : ∀ t, ‖F t‖ ≤ ρ) :
    ‖uniform n F‖ ≤ ρ := by
  unfold uniform
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by exact_mod_cast h : 0 < (n:ℝ))]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun (i : Fin n) _ => b (param i))

lemma unit_sub (n : ℕ) (F G : UnitTime → ℂ) :
    uniform n F - uniform n G = uniform n (fun t => F t - G t) := by
  simp only [uniform,sum_sub_distrib,mul_sub]

theorem coupled {F G : ℕ → ℕ → ℂ} (a : 0 < m) (b : 0 < n)
    (z : ∀ p, ‖discretize m F p - discretize n G p‖ ≤ ρ) :
    ‖sum2 m F - sum2 n G‖ ≤ ρ := by
  rw [← refine_double m n b,← refine_double n m a,mul_comm n m]
  unfold average2
  rw [unit_sub]
  apply unit_bound (Nat.mul_pos a b)
  intro t
  rw [unit_sub]
  exact unit_bound (Nat.mul_pos a b) fun u => z (t,u)

end YMCS.Marked.SplitGeometry
end

end

-- ChartedCompact
section
/-! Joint limits on a compact parameter space give a uniform Cauchy estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {W : Type*} [TopologicalSpace W] [CompactSpace W]

def Joint (H : Filter ι) (F : ι → W → ℂ) : Prop :=
  ∀ p, ∃ z, Tendsto (fun x : ι × W => F x.1 x.2) (H ×ˢ 𝓝 p) (𝓝 z)

lemma compact_tail {E : ι → W → Prop}
    (h : ∀ p, ∀ᶠ x in H ×ˢ 𝓝 p, E x.1 x.2) : ∀ᶠ i in H, ∀ p, E i p := by
  have t := isCompact_univ.mem_prod_nhdsSet_of_forall
    (s:={x : ι × W | E x.1 x.2}) (l:=H) (fun p _ => h p)
  obtain ⟨A,a,B,b,q⟩ := Filter.mem_prod_iff.mp t
  filter_upwards [a] with i d p
  exact q (show (i,p) ∈ A ×ˢ B from ⟨d,subset_of_mem_nhdsSet b (Set.mem_univ _)⟩)

lemma Joint.cauchy {F : ι → W → ℂ} (h : Joint H F) (a : 0 < ρ) :
    ∀ᶠ i in H ×ˢ H, ∀ p, ‖F i.1 p - F i.2 p‖ < ρ := by
  apply compact_tail
  intro p
  obtain ⟨z,t⟩ := h p
  have r : Tendsto (fun i : (ι × ι) × W => (i.1.1,i.2)) ((H ×ˢ H) ×ˢ 𝓝 p) (H ×ˢ 𝓝 p) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have s : Tendsto (fun i : (ι × ι) × W => (i.1.2,i.2)) ((H ×ˢ H) ×ˢ 𝓝 p) (H ×ˢ 𝓝 p) :=
    (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
  have b := ((t.comp r).sub (t.comp s)).norm
  rw [sub_self,norm_zero] at b
  exact b.eventually (gt_mem_nhds a)

end YMCS.Marked.SplitGeometry
end

end

-- ChartedSums
section
/-! Recovery of a complex double box limit from joint pointwise tests. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

theorem sum_limit {M : ι → ℕ} {F : ι → ℕ → ℕ → ℂ}
    (p : ∀ i, 0 < M i) (h : Joint H fun i => discretize (M i) (F i)) :
    ∃ z, Tendsto (fun i => sum2 (M i) (F i)) H (𝓝 z) := by
  by_cases n : H.NeBot
  · haveI := n
    apply from_balls
    intro ε e
    obtain ⟨P,a,Q,b,c⟩ := eventually_prod_iff.mp (h.cauchy (half_pos e))
    obtain ⟨i,v⟩ := b.exists
    refine ⟨sum2 (M i) (F i),?_⟩
    filter_upwards [a] with j w
    exact (coupled (F:=F j) (G:=F i) (ρ:=ε/2) (p j) (p i)
      (fun x => (c w v x).le)).trans_lt (half_lt_self e)
  exact ⟨0,by rw [not_neBot.mp n]; exact tendsto_bot⟩

lemma box_sum (u : ℤ) (m : ℕ) (F : ℤ → ℂ) :
    (box u m).avg F = plain (m+1) (fun i => F (u+i)) := by
  simp only [Blend.avg,box,plain,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_one,Nat.cast_succ,Finset.mul_sum]
  rfl

lemma twin_sum (T : Twin n m) (u : ℤ) (l : ℕ) :
    T.test (box u l) (box u l) = sum2 (l+1) (fun i j => T.corr (u+i) (u+j)) := by
  simp only [Twin.test,box_sum,sum2]

end YMCS.Marked.SplitGeometry
end

end

-- ChartedTracks
section
/-! A moving discrete quantile converges to its prescribed physical displacement. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {a : ι → ℝ} {z : ι → UnitTime} {t : UnitTime}
variable {M : ι → ℕ} {B : ι → ℤ}

lemma floor_tracks {f : ι → ℝ} {w : ℝ} (p : ∀ i, 0 ≤ f i) (q : ∀ i, 0 ≤ a i)
    (g : Tendsto a H (𝓝 0)) (h : Tendsto (fun i => f i*a i) H (𝓝 w)) :
    Tendsto (fun i => (⌊f i⌋₊:ℝ)*a i) H (𝓝 w) := by
  have r := h.sub g
  rw [sub_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le r h
  · intro i
    have e := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (f i)).le (q i)
    linarith
  exact fun i => mul_le_mul_of_nonneg_right (Nat.floor_le (p i)) (q i)

lemma length_tracks (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (p : 0 ≤ ρ) :
    Tendsto (fun i => (lengthAt (V i) ρ:ℝ)*(V i).a) H (𝓝 ρ) := by
  have l := (tendsto_const_nhds (x:=ρ)).sub a
  rw [sub_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    (fun _ => length_min _ _) (fun _ => length_max _ p)

lemma quant_tracks (q : ∀ i, 0 ≤ a i) (g : Tendsto a H (𝓝 0))
    (c : Tendsto (fun i => (M i:ℝ)*a i) H (𝓝 ρ)) (v : Tendsto z H (𝓝 t)) :
    Tendsto (fun i => (quant (M i+1) (z i):ℝ)*a i) H (𝓝 (t.val*ρ)) := by
  have p := (continuous_subtype_val.tendsto t).comp v
  have e := p.mul (c.add g)
  rw [add_zero] at e
  apply floor_tracks (fun i => mul_nonneg (z i).2.1 (by positivity)) q g
  simpa only [Nat.cast_succ,mul_assoc,add_mul,one_mul,Function.comp_apply] using e

def atTime (b : ℤ) (m : ℕ) (t : UnitTime) := b+(quant (m+1) t:ℤ)

lemma at_tracks (q : ∀ i, 0 ≤ a i) (g : Tendsto a H (𝓝 0))
    (l : Tendsto (fun i => (B i:ℝ)*a i) H (𝓝 b))
    (c : Tendsto (fun i => (M i:ℝ)*a i) H (𝓝 ρ)) (v : Tendsto z H (𝓝 t)) :
    Tendsto (fun i => (atTime (B i) (M i) (z i):ℝ)*a i) H (𝓝 (b+t.val*ρ)) := by
  simpa only [atTime,Int.cast_add,Int.cast_natCast,add_mul] using l.add (quant_tracks q g c v)

end YMCS.Marked.SplitGeometry
end

end

-- ChartedRule
section
/-! Reduce a double lattice box to moving correlation limits on a compact square. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {B : ι → ℤ} {M : ι → ℕ} {T : ι → Twin n m} {c : ℝ}

def motion (B : ι → ℤ) (M : ι → ℕ) (i : ι) (t : UnitTime) :=
  atTime (B i) (M i) t

def probeAt (T : ι → Twin n m) (B : ι → ℤ) (M : ι → ℕ) (i : ι) (t : SquareTime) :=
  (T i).corr (motion B M i t.1) (motion B M i t.2)

theorem probe_limit (w : Joint H (probeAt T B M)) :
    ∃ z, Tendsto (fun i => (T i).test (box (B i) (M i)) (box (B i) (M i))) H (𝓝 z) := by
  simp_rw [twin_sum]
  exact sum_limit (M:=fun i => M i+1) (F:=fun i x y => (T i).corr (B i+x) (B i+y))
    (fun _ => Nat.succ_pos _) w

structure Motion (H : Filter ι) (V : ι → Mesh 1) (B : ι → ℤ) (M : ι → ℕ)
    (b c ρ : ℝ) : Prop where
  start : Tendsto (fun i => (B i:ℝ)*(V i).a) H (𝓝 b)
  size : Tendsto (fun i => (M i:ℝ)*(V i).a) H (𝓝 c)
  stay : ∀ t : UnitTime, |b+t.val*c| ≤ 10*ρ

lemma Motion.track {κ : Type*} {K : Filter κ} {P : κ → ι} {z : κ → UnitTime} {t : UnitTime}
    (w : Motion H V B M b c ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    (d : Tendsto P K H) (v : Tendsto z K (𝓝 t)) :
    Tendsto (fun x => (motion B M (P x) (z x):ℝ)*(V (P x)).a) K (𝓝 (b+t.val*c)) :=
  at_tracks (a:=fun x => (V (P x)).a) (B:=B ∘ P) (M:=M ∘ P) (fun _ => (V _).pos.le)
    (a.comp d) (w.start.comp d) (w.size.comp d) v

end YMCS.Marked.SplitGeometry
end

end

-- ChartedWidths
section
/-! The broad square and all countably many mixed probes follow admissible physical paths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {B : ι → ℤ} {M : ι → ℕ} {T : ι → Twin n m} {c : ℝ}

lemma wide_motion (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (w : 0 < ρ) :
    Motion H V (fun i => -2*(breadth (V i) ρ:ℤ)) (fun i => 4*breadth (V i) ρ)
      (-10*ρ) (20*ρ) ρ := by
  have y := length_tracks a (by positivity : 0 ≤ 5*ρ)
  constructor
  · have g := y.const_mul (-2)
    rw [show -2*(5*ρ) = -10*ρ by ring] at g
    simpa only [breadth,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,Int.cast_natCast,mul_assoc] using g
  · have g := y.const_mul 4
    rw [show 4*(5*ρ) = 20*ρ by ring] at g
    simpa only [breadth,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using g
  · intro t
    rw [abs_le]
    constructor <;> nlinarith [t.2.1,t.2.2]

lemma narrow_motion (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (w : 0 < ρ) (l : ℕ) :
    Motion H V (fun _ => 0)
      (fun i => lengthAt (V i) (SiteRegularity.width ρ l/2)) 0
      (SiteRegularity.width ρ l/2) ρ := by
  have y : 0 ≤ SiteRegularity.width ρ l := by unfold SiteRegularity.width; positivity
  have h : SiteRegularity.width ρ l ≤ ρ :=
    div_le_self w.le (le_add_of_nonneg_left (by positivity))
  constructor
  · simpa only [Int.cast_zero,zero_mul] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=H))
  · exact length_tracks a (by positivity)
  intro t
  rw [zero_add,abs_of_nonneg (mul_nonneg t.2.1 (by positivity))]
  nlinarith [mul_le_mul_of_nonneg_right t.2.2 y]

end YMCS.Marked.SplitGeometry
end

end

-- ChartedArms
section
/-! An arm keeps the marks in one sector, so folding preserves internal separation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

structure Arm (X : Samples n) (s : ℝ) (l : ℕ) where
  pick : Fin l ↪ Fin n
  same : (∀ i, ahead X s (pick i)) ∨ (∀ i, ¬ ahead X s (pick i))
  pos : 0 < l

def Sectors.leftArm (S : Sectors X s) : Arm X s S.left :=
  ⟨⟨fun i => S.index (.inl i),fun _ _ e => Sum.inl.inj (S.index.injective e)⟩,Or.inl S.lo,S.lp⟩

def Sectors.rightArm (S : Sectors X s) : Arm X s S.right :=
  ⟨⟨fun j => S.index (.inr j),fun _ _ e => Sum.inr.inj (S.index.injective e)⟩,Or.inr S.hi,S.rp⟩

lemma Arm.phase_inj (A : Arm X s l) {i j : Fin l}
    (h : ∀ z : ℤ, X.2 (A.pick i) 2 - X.2 (A.pick j) 2 ≠ (z:ℝ)) :
    phaseAt X s (A.pick i) ≠ phaseAt X s (A.pick j) := by
  intro a
  have g : Int.fract (times X (A.pick i)+s) = Int.fract (times X (A.pick j)+s) := by
    rcases A.same with q|q
    · simpa only [phaseAt,if_pos (q _)] using a
    · simpa only [phaseAt,if_neg (q _),sub_right_inj] using a
  apply h (⌊times X (A.pick i) +s⌋ - ⌊times X (A.pick j)+s⌋)
  rw [Int.cast_sub]
  unfold Int.fract times at g
  unfold times
  linarith

def displaced (X : Samples n) (s b : ℝ) (i : Fin n) :=
  phaseAt X s i + b/X.1 2

lemma displaced_inside (h : X ∈ separated n) (v : available X s ρ)
    (y : |b| ≤ 10*ρ) (i : Fin n) :
    0 < displaced X s b i ∧ displaced X s b i < 1/2 := by
  have w := h.1 2
  have g := v i
  rw [mul_min_of_nonneg _ _ w.le,lt_min_iff] at g
  rw [abs_le] at y
  have z := div_mul_cancel₀ b w.ne'
  unfold displaced
  constructor <;> apply lt_of_mul_lt_mul_right _ w.le <;> nlinarith

end YMCS.Marked.SplitGeometry
end

end

-- ChartedImages
section
/-! Two displaced images on one face remain separated modulo all three periods. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

def face (rear : Bool) (t : ℝ) := if rear then 1-t else t

def imageAt (X : Samples n) (s b : ℝ) (rear : Bool) (j : Fin n) (d : Axis) :=
  if d = 2 then face rear (displaced X s b j) else X.2 j d

lemma face_range {t : ℝ} (q : 0 < t ∧ t < 1/2) (r : Bool) :
    0 < face r t ∧ face r t < 1 := by
  cases r <;> simp only [face,Bool.false_eq_true,if_false,if_true] <;>
    constructor <;> linarith

lemma unequal_mod {x y : ℝ} (a : 0 < x ∧ x < 1) (b : 0 < y ∧ y < 1) (p : x ≠ y) :
    ∀ z : ℤ, x-y ≠ (z:ℝ) := by
  intro z h
  have l : (-1:ℝ) < z := by linarith
  have r : (z:ℝ) < 1 := by linarith
  have k : (-1:ℤ) < z := by exact_mod_cast l
  have q : z < 1 := by exact_mod_cast r
  rw [show z = 0 by omega,Int.cast_zero] at h
  exact p (sub_eq_zero.mp h)

lemma Arm.stays (A : Arm X s l) (h : X ∈ separated n) (v : available X s ρ)
    (y : |b| ≤ 10*ρ) (r : Bool) {i j : Fin l} (w : i ≠ j) :
    ∃ d : Axis, ∀ z : ℤ,
      imageAt X s b r (A.pick i) d - imageAt X s b r (A.pick j) d ≠ (z:ℝ) := by
  obtain ⟨d,k⟩ := h.2 _ _ (A.pick.injective.ne w)
  refine ⟨d,?_⟩
  by_cases g : d = 2
  · subst d
    simp only [imageAt,if_true]
    apply unequal_mod (face_range (displaced_inside h v y _) r)
      (face_range (displaced_inside h v y _) r)
    intro e
    apply A.phase_inj k
    cases r <;> simp only [face,displaced,Bool.false_eq_true,if_false,if_true] at e <;> linarith
  simpa only [imageAt,if_neg g] using k

end YMCS.Marked.SplitGeometry
end

end

-- ChartedTogether
section
/-! Mixed pairs and both doubled arms stay separated at every box parameter. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

def together (A : Arm X s l) (D : Arm X s m) (b c : ℝ) : Samples (l+m) :=
  (X.1,Fin.append (imageAt X s b false ∘ A.pick) (imageAt X s c true ∘ D.pick))

lemma separate_images (A : Arm X s l) (D : Arm X s m)
    (h : X ∈ separated n) (v : available X s ρ) (y : |b| ≤ 10*ρ) (z : |c| ≤ 10*ρ) :
    together A D b c ∈ separated (l+m) := by
  refine ⟨h.1,?_⟩
  intro i j
  cases i using Fin.addCases <;> cases j using Fin.addCases <;>
    simp only [together,Fin.append_left,Fin.append_right,Function.comp_apply] <;> intro p
  · exact A.stays h v y false (fun e => p (congrArg _ e))
  · rename_i i j
    exact ⟨2,half_gap (displaced_inside h v y (A.pick i)) (displaced_inside h v z (D.pick j))⟩
  · rename_i i j
    refine ⟨2,fun u q => half_gap (displaced_inside h v y (A.pick j))
      (displaced_inside h v z (D.pick i)) (-u) ?_⟩
    rw [Int.cast_neg,← q,neg_sub]
    rfl
  exact D.stays h v z true (fun e => p (congrArg _ e))

end YMCS.Marked.SplitGeometry
end

end

-- ChartedTranslate
section
/-! Time fractions converge under moving physical displacements, and spatial nodes stay fixed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v : ι → ℤ}

def moved (X : Samples n) (s : ℝ) (o : Observation 1 n) (u : ℤ) (rear : Bool) (j : Fin n) :=
  let z := folded X s o j + clockStep o.grid.sides u
  if rear then reflectSite z else z

def turnsFor (o : Observation 1 n) (j : Fin n) (d : Axis) :=
  if d = 2 then (0:ℤ) else o.turns j d

lemma moving_space (X : Samples n) (s : ℝ) (o : Observation 1 n) (u : ℤ)
    (r : Bool) (j : Fin n) {d : Axis} (q : d ≠ 2) :
    moved X s o u r j d = o.node j d := by
  have g (z : Site o.grid.sides) (t : ℤ) :
      (z + clockStep o.grid.sides t) d = z d := by simp [clockStep,q]
  have p : folded X s o j d = o.node j d := by
    unfold folded shiftedNode Shell.later
    split
    · exact g _ _
    rw [reflected_space _ q,g]
  unfold moved
  split
  · rw [reflected_space _ q,g,p]
  rw [g,p]

lemma fraction_limit (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (a : Clear (times X) s) (g : available X s ρ) (y : |b| ≤ 10*ρ)
    (p : Tendsto (fun i => (u i:ℝ)*(U i).grid.a) H (𝓝 b)) (j : Fin n) :
    Tendsto (fun i => fraction (folded X s (U i) j + clockStep (U i).grid.sides (u i))) H
      (𝓝 (displaced X s b j)) := by
  have f : Tendsto (fun i => fieldNode (U i)) H (𝓝 (0,X)) := tendsto_comap_iff.mp t
  have w : Tendsto (fun i => lengths (U i).grid 2) H (𝓝 (X.1 2)) :=
    tendsto_pi_nhds.mp f.snd_nhds.fst_nhds 2
  have z := p.div w (h.1 2).ne'
  have v : Tendsto (fun i => (u i:ℝ)/((U i).grid.sides 2).val) H (𝓝 (b/X.1 2)) := by
    apply z.congr
    intro i
    rw [Pi.div_apply]
    unfold lengths
    have := (U i).grid.pos
    field_simp
  have c : Tendsto _ H (𝓝 (displaced X s b j)) := (folded_tends h t a j).add v
  obtain ⟨l,r⟩ := displaced_inside h g y j
  have d : displaced X s b j < 1 := by linarith
  have m := Int.floor_eq_zero_iff.mpr ⟨l.le,d⟩
  have e : displaced X s b j ≠ (⌊displaced X s b j⌋:ℝ) := by rw [m,Int.cast_zero]; exact l.ne'
  have q := (continuousAt_fract e).tendsto.comp c
  rw [Int.fract_eq_iff.mpr (show 0 ≤ displaced X s b j ∧ displaced X s b j < 1 ∧
    ∃ z : ℤ, displaced X s b j - displaced X s b j = z from ⟨l.le,d,0,by simp⟩)] at q
  simp_rw [translate_fraction]
  exact q

end YMCS.Marked.SplitGeometry
end

end

-- ChartedLifts
section
/-! Moving arms produce a genuine approach in the original lifted observation space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v : ι → ℤ}

lemma image_tends (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (a : Clear (times X) s) (g : available X s ρ) (y : |b| ≤ 10*ρ)
    (p : Tendsto (fun i => (u i:ℝ)*(U i).grid.a) H (𝓝 b)) (j : Fin n) (r : Bool) :
    Tendsto (fun i => lifted (moved X s (U i) (u i) r j) (turnsFor (U i) j)) H
      (𝓝 (imageAt X s b r j)) := by
  apply tendsto_pi_nhds.mpr
  intro d
  by_cases e : d = 2
  · subst d
    have z := fraction_limit h t a g y p j
    simp only [lifted,turnsFor,if_true,Int.cast_zero,add_zero,imageAt]
    cases r
    · exact z
    have m := ((tendsto_const_nhds (x:=(1:ℝ))).sub z).sub (inverse_tends h.1 ((grid_tends X).comp t))
    rw [sub_zero] at m
    apply m.congr
    intro i
    exact (reflected_time _).symm
  have f : Tendsto (fun i => fieldNode (U i)) H (𝓝 (0,X)) := tendsto_comap_iff.mp t
  simp only [lifted,turnsFor,if_neg e,moving_space _ _ _ _ _ _ e,imageAt]
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp f.snd_nhds.snd_nhds j) d

def combinedObs (A : Arm X s l) (D : Arm X s m) (o : Observation 1 n)
    (u v : ℤ) : Observation 1 (l+m) :=
  ⟨o.grid,Fin.append (moved X s o u false ∘ A.pick) (moved X s o v true ∘ D.pick),
    Fin.append (turnsFor o ∘ A.pick) (turnsFor o ∘ D.pick)⟩

theorem combined_tends (A : Arm X s l) (D : Arm X s m)
    (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (a : Clear (times X) s) (g : available X s ρ) (y : |b| ≤ 10*ρ) (z : |c| ≤ 10*ρ)
    (p : Tendsto (fun i => (u i:ℝ)*(U i).grid.a) H (𝓝 b))
    (r : Tendsto (fun i => (v i:ℝ)*(U i).grid.a) H (𝓝 c)) :
    Tendsto (fun i => combinedObs A D (U i) (u i) (v i)) H
      (approach fieldNode (together A D b c)) := by
  have f : Tendsto (fun i => fieldNode (U i)) H (𝓝 (0,X)) := tendsto_comap_iff.mp t
  refine tendsto_comap_iff.mpr (f.fst_nhds.prodMk_nhds
    (f.snd_nhds.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr ?_)))
  intro j
  cases j using Fin.addCases <;>
    simp only [Function.comp_apply,combinedObs,Fin.append_left,Fin.append_right]
  · rename_i j
    exact image_tends h t a g y p (A.pick j) false
  rename_i j
  exact image_tends h t a g z r (D.pick j) true

end YMCS.Marked.SplitGeometry
end

end

-- ChartedJoint
section
/-! Every separated product limit gives joint convergence of the normalized box integrands. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v : ι → ℤ}

def twinAt (A : Arm X s l) (D : Arm X s m) (k : ℤ) (p : Fin n → Label)
    (o : Observation 1 n) : Twin l m :=
  ⟨o.grid,k,p ∘ A.pick,folded X s o ∘ A.pick,p ∘ D.pick,folded X s o ∘ D.pick⟩

lemma value_at (A : Arm X s l) (D : Arm X s m) (k : ℤ) (p : Fin n → Label)
    (o : Observation 1 n) (u v : ℤ) :
    (twinAt A D k p o).corr u v = signs (p ∘ D.pick) *
      localRead k (Fin.append (p ∘ A.pick) (p ∘ D.pick)) (combinedObs A D o u v) := by
  unfold Twin.corr
  rw [crossed_array]
  rfl

theorem moving_corr (A : Arm X s l) (D : Arm X s m) (p : Fin n → Label)
    (w : SeparatedProducts k) (h : X ∈ separated n) (t : Tendsto U H (approach fieldNode X))
    (a : Clear (times X) s) (g : available X s ρ) (y : |b| ≤ 10*ρ) (z : |c| ≤ 10*ρ)
    (p₁ : Tendsto (fun i => (u i:ℝ)*(U i).grid.a) H (𝓝 b))
    (p₂ : Tendsto (fun i => (v i:ℝ)*(U i).grid.a) H (𝓝 c)) :
    ∃ d, Tendsto (fun i => (twinAt A D k p (U i)).corr (u i) (v i)) H (𝓝 d) := by
  have r : 2 ≤ l+m := by have := A.pos; have := D.pos; omega
  obtain ⟨d,e⟩ := w (l+m) r (Fin.append (p ∘ A.pick) (p ∘ D.pick)) _
    (separate_images A D h g y z)
  refine ⟨_,((tendsto_const_nhds (x:=signs (p ∘ D.pick))).mul
    (e.comp (combined_tends A D h t a g y z p₁ p₂))).congr ?_⟩
  exact fun _ => (value_at _ _ _ _ _ _ _).symm

theorem joint_corr (A : Arm X s l) (D : Arm X s m) (p : Fin n → Label)
    (w : SeparatedProducts k) (h : X ∈ separated n)
    (a : Clear (times X) s) (g : available X s ρ)
    {B : Observation 1 n → ℤ} {M : Observation 1 n → ℕ}
    (f : Motion (evens X) Observation.grid B M b c ρ) :
    Joint (evens X) (probeAt (twinAt A D k p) B M) := by
  intro y
  have d : Tendsto Prod.fst (evens X ×ˢ 𝓝 y) (evens X) := tendsto_fst
  have z : Tendsto Prod.snd (evens X ×ˢ 𝓝 y) (𝓝 y) := tendsto_snd
  exact moving_corr A D p w h ((even_tends X).comp d) a g (f.stay y.1) (f.stay y.2)
    (f.track (mesh_shrinks X) d z.fst_nhds) (f.track (mesh_shrinks X) d z.snd_nhds)

end YMCS.Marked.SplitGeometry
end

end

-- ChartedNecessary
section
/-! The broad sum and the mixed limits follow from the original separated-product target. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

lemma sector_mixed (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (v : 0 < ρ) :
    boxLimits (evens X) (S.twin k p) ρ := by
  intro j
  have z := narrow_motion (V:=Observation.grid) (mesh_shrinks X) v j
  exact probe_limit (joint_corr S.leftArm S.rightArm p w h a g z)

lemma diagonal_limit (A : Arm X s l) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (v : 0 < ρ) :
    ∃ z : ℂ, Tendsto (fun o => (twinAt A A k p o).test (broad (breadth o.grid ρ))
      (broad (breadth o.grid ρ))) (evens X) (𝓝 z) :=
  probe_limit (joint_corr A A p w h a g (wide_motion (V:=Observation.grid) (mesh_shrinks X) v))

theorem sector_broad (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (v : 0 < ρ) :
    ∃ z : ℝ, Tendsto (fun o => (S.twin k p o).broadSum ρ) (evens X) (𝓝 z) := by
  obtain ⟨u,f⟩ := diagonal_limit S.leftArm p w h a g v
  obtain ⟨d,b⟩ := diagonal_limit S.rightArm p w h a g v
  exact ⟨u.re+d.re,((Complex.continuous_re.tendsto u).comp f).add ((Complex.continuous_re.tendsto d).comp b)⟩

theorem tests_necessary (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (v : 0 < ρ) :
    S.tests k p ρ := by
  obtain ⟨_,t⟩ := sector_broad S p w h a g v
  exact ⟨broad_of_limit t,sector_mixed S p w h a g v⟩

theorem all_cuts_necessary (w : SeparatedProducts k) : AllCuts k := by
  intro n _ X h s a S p
  have b : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  filter_upwards [available_small h a,b] with ρ g v
  exact tests_necessary S p w h a g v

end YMCS.Marked.SplitGeometry
end

end

-- ChartedEquivalent
section
/-! Exact replacement of the separated-products requirement by signed physical time averages. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SplitGeometry
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

theorem separated_tests (l : ℕ) : SeparatedProducts (l:ℤ) ↔ SectorTests (l:ℤ) :=
  ⟨fun t => (all_cuts_necessary t).select,products_of_boxes⟩

theorem separated_cuts (l : ℕ) : SeparatedProducts (l:ℤ) ↔ AllCuts (l:ℤ) :=
  ⟨all_cuts_necessary,fun t => products_of_boxes t.select⟩

theorem fixed_tests (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ SectorTests (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,separated_tests]

theorem fixed_every_cut (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ AllCuts (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,separated_cuts]

end YMCS.Marked.SplitGeometry
end

end

-- SymmetricSequence
section
/-! A single prescribed sequence of symmetric box widths supplies arbitrarily narrow probes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

def scaleAt (j : ℕ) : ℝ := 1/((j:ℝ)+1)
lemma scale_positive (j : ℕ) : 0 < scaleAt j := by unfold scaleAt; positivity

lemma scale_small : Tendsto scaleAt atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall scale_positive⟩

def window (q : Mesh 1) (j : ℕ) := broad (breadth q (scaleAt j))

lemma window_radius (q : Mesh 1) (j : ℕ) : (window q j).radius q.a (10*scaleAt j) := by
  let M := breadth q (scaleAt j)
  intro i
  have z := box_fits (-2*(M:ℤ)) (4*M) i
  have y : -2*(M:ℤ) ≤ (window q j).time i ∧ (window q j).time i ≤ 2*(M:ℤ) := by
    change -2*(M:ℤ) ≤ (box (-2*(M:ℤ)) (4*M)).time i ∧
      (box (-2*(M:ℤ)) (4*M)).time i ≤ 2*(M:ℤ)
    constructor <;> omega
  have c : |((window q j).time i:ℝ)| ≤ 2*(M:ℝ) := by
    rw [abs_le]
    exact_mod_cast y
  refine (mul_le_mul_of_nonneg_right c q.pos.le).trans ?_
  have a := scale_positive j
  have f : (M:ℝ)*q.a ≤ 5*scaleAt j := length_max q (by positivity)
  linarith

def samplePair (T : Twin n m) (j : ℕ) := T.test (window T.q j) (window T.q j)

def Converges (H : Filter ι) (Y : ι → Twin n m) : Prop :=
  ∀ᶠ j in atTop, ∃ z, Tendsto (fun i => samplePair (Y i) j) H (𝓝 z)

theorem narrow_probes (w : Converges H Y) : timeTests H Y := by
  intro η h
  have t := (show Tendsto scaleAt atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).eventually
    (gt_mem_nhds (by positivity : 0 < η/20))
  obtain ⟨j,⟨z,p⟩,y⟩ := (w.and t).exists
  let P := fun i => window (Y i).q j
  have k (i) : (P i).radius (Y i).q.a (η/2) := by
    have b : scaleAt j < η/20 := y
    exact fun r => (window_radius _ j r).trans (by linarith)
  exact ⟨P,P,z,p,Eventually.of_forall fun i => ⟨k i,k i⟩⟩

end YMCS.Marked.BoxSquare
end

end

-- SymmetricPair
section
/-! The same test on both self-pairs supplies all broad bounds needed for point recovery. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

def Pairs (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, ∀ s : ℝ, Clear (times X) s →
    ∀ (l m : ℕ) (A : Arm X s l) (D : Arm X s m) (p : Fin n → Label),
      Converges (evens X) (twinAt A D k p)

lemma necessary_pairs (w : SeparatedProducts k) : Pairs k := by
  intro n _ X h s a l m A D p
  filter_upwards [scale_small.eventually (available_small h a)] with j g
  exact probe_limit (joint_corr A D p w h a g
    (wide_motion (V:=Observation.grid) (mesh_shrinks X) (scale_positive j)))

lemma self_bounds (S : Sectors X s) (p : Fin n → Label)
    (b : Converges (evens X) (twinAt S.leftArm S.leftArm k p))
    (c : Converges (evens X) (twinAt S.rightArm S.rightArm k p)) :
    ∀ᶠ j in atTop, boundedBroad (evens X) (S.twin k p) (scaleAt j) := by
  filter_upwards [b,c] with j x y
  obtain ⟨z,f⟩ := x
  obtain ⟨u,t⟩ := y
  apply broad_of_limit (v:=z.re+u.re)
  exact ((Complex.continuous_re.tendsto z).comp f).add ((Complex.continuous_re.tendsto u).comp t)

theorem guarded_eventually (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s)
    (b : Converges (evens X) (twinAt S.leftArm S.leftArm k p))
    (c : Converges (evens X) (twinAt S.rightArm S.rightArm k p)) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ o in evens X, (S.twin k p o).guarded ρ C := by
  obtain ⟨j,g,K,w⟩ := ((scale_small.eventually (available_small h a)).and (self_bounds S p b c)).exists
  have v := scale_positive j
  refine ⟨_,16*max K 0,v,by positivity,?_⟩
  filter_upwards [S.fits k p h a v g,w,(mesh_shrinks X).eventually (gt_mem_nhds v)] with o d t y
  exact Twin.guard (le_of_lt y) d (Twin.reduce d (t.trans (le_max_left _ _)))

end YMCS.Marked.BoxSquare
end

end

-- SymmetricRecover
section
/-! One sequence of symmetric box tests is equivalent to the entire separated sector. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

lemma paired_good (w : Pairs k) (y : 2 ≤ n) (h : X ∈ separated n) (z : splittable X) :
    Good k X := by
  obtain ⟨s,a,⟨S⟩⟩ := position z
  intro p
  by_cases d : (evens X).NeBot
  · haveI := d
    have f := w n y X h s a
    obtain ⟨ρ,C,g,v,b⟩ := guarded_eventually S p h a
      (f _ _ S.leftArm S.leftArm p) (f _ _ S.rightArm S.rightArm p)
    have m : timeTests (evens X) (S.twin k p) := narrow_probes (f _ _ S.leftArm S.rightArm p)
    obtain ⟨u,t⟩ := point_of_time_tests g v b m
    let r := signs (p ∘ S.rightArm.pick)
    refine ⟨_,((tendsto_const_nhds (x:=r⁻¹)).mul t).congr ?_⟩
    intro o
    rw [S.regroup k p o]
    exact (S.twin k p o).read_eq.symm
  exact ⟨0,by rw [not_neBot.mp d]; exact tendsto_bot⟩

theorem pair_iff (l : ℕ) : SeparatedProducts (l:ℤ) ↔ Pairs (l:ℤ) := by
  refine ⟨necessary_pairs,fun w => (stride_all l covers_two).mpr ?_⟩
  intro n a p X h
  exact all_directions h a (fun _ x => paired_good w a x) p

theorem fixed_pairs (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ Pairs (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,pair_iff]

end YMCS.Marked.BoxSquare
end

end

-- SymmetricWeights
section
/-! Two-weight reflection forms reproduce the normalized double averages exactly. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def gram (β : ℝ) (k : ℤ) (P : Blend) (L₁ L₂ : Line N) : ℂ :=
  P.avg fun i => P.avg fun j => bil β k (L₁.front i) (L₂.back j)

def form (β : ℝ) (k : ℤ) (P : Blend) (L₁ L₂ : Line N) (z : ℂ) : ℂ :=
  gram β k P L₁ L₁ + conj z * gram β k P L₁ L₂ +
  (z * gram β k P L₂ L₁ + z*conj z * gram β k P L₂ L₂)

lemma contract (β : ℝ) (k : ℤ) (P : Blend) (L₁ L₂ : Line N) (a b : ℂ) :
    (∑ i, ∑ j, a*(P.w i:ℂ)*conj (b*(P.w j:ℂ)) *
      bil β k (L₁.front (P.time i)) (L₂.back (P.time j))) =
      a*conj b * gram β k P L₁ L₂ := by
  simp only [gram,Blend.avg,map_mul,Complex.conj_ofReal,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def Supports (e : (N 2).val = r+1+r+1) (P : Blend) (L₁ : Line N) : Prop :=
  ∀ i, MirrorPair e (L₁.front (P.time i)) (L₁.back (P.time i))

def blocks2 (P : Blend) (L₁ L₂ : Line N) (i : Fin P.count ⊕ Fin P.count) : Line N × ℤ :=
  Sum.elim (fun j => (L₁,P.time j)) (fun j => (L₂,P.time j)) i

lemma blocks_support {P : Blend} (l : Supports e P L₁) (w : Supports e P L₂)
    (i : Fin P.count ⊕ Fin P.count) :
    MirrorPair e ((blocks2 P L₁ L₂ i).1.front (blocks2 P L₁ L₂ i).2)
      ((blocks2 P L₁ L₂ i).1.back (blocks2 P L₁ L₂ i).2) := by
  cases i with
  | inl j => exact l j
  | inr j => exact w j

end YMCS.Marked.BoxSquare
end

end

-- SymmetricPositive
section
/-! Positivity of signed two-word squares, even when their arities differ. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

theorem form_nonneg {P : Blend} (l : Supports e P L₁) (w : Supports e P L₂)
    (g : 0 ≤ β) (k : ℤ) (z : ℂ) :
    0 ≤ form β k P L₁ L₂ z := by
  let K := blocks2 P L₁ L₂
  let F := fun i => (K i).1.front (K i).2
  let G := fun i => (K i).1.back (K i).2
  have t := link_form e g k F G
    (fun i => (blocks_support l w i).left) (fun i => (blocks_support l w i).right)
    (fun i => (blocks_support l w i).early) (fun i => (blocks_support l w i).image)
  let c : Fin P.count ⊕ Fin P.count → ℂ :=
    Sum.elim (fun i => 1*(P.w i:ℂ)) (fun i => z*(P.w i:ℂ))
  have u : 0 ≤ ∑ i, ∑ j, c i * conj (c j) * bil β k (F i) (G j) := t c
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib,c,F,G,K,blocks2,Sum.elim_inl,
    Sum.elim_inr,contract] at u
  simpa only [form,map_one,one_mul,mul_one,add_left_comm,add_assoc,add_comm] using u

lemma supports_window (e : (q.sides 2).val = Plane.gap r 0)
    {j : ℕ} {z : Fin n → Site q.sides} (p : Fin n → Label)
    (a : roomFor r z 0 (2*(breadth q (scaleAt j):ℤ)+1)) :
    Supports (r:=r+1) e (window q j) (trajectory q.a (beta 1 q.a) k p z) := by
  let M := breadth q (scaleAt j)
  intro i
  have y := box_fits (-2*(M:ℤ)) (4*M) i
  let t := (box (-2*(M:ℤ)) (4*M)).time i
  have h := a t (by unfold t; omega) (by unfold t; omega)
  exact word_pair (r:=r+1) e _ _ _ _ (within h)

end YMCS.Marked.BoxSquare
end

end

-- SymmetricPolar
section
/-! Exact complex polarization from four nonnegative real reflected squares. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def quadratic (T : Twin n m) (j : ℕ) (z : ℂ) :=
  form (beta 1 T.q.a) T.k (window T.q j) T.first T.second z

def realSquare (T : Twin n m) (j : ℕ) (z : ℂ) := (quadratic T j z).re

theorem square_positive {j : ℕ} (h : T.sidesFit (scaleAt j)) (z : ℂ) :
    0 ≤ quadratic T j z := by
  obtain ⟨r,e,a,b⟩ := h
  exact form_nonneg (supports_window e T.p a) (supports_window e T.s b) (beta_pos T.q).le T.k z

lemma square_real {j : ℕ} (h : T.sidesFit (scaleAt j)) (z : ℂ) :
    (realSquare T j z:ℂ) = quadratic T j z := by
  obtain ⟨_,a⟩ := Complex.nonneg_iff.mp (square_positive h z)
  apply Complex.ext
  · rfl
  exact a

def reconstruct (F : ℂ → ℂ) :=
  ((F 1 - F (-1)) + Complex.I*(F Complex.I - F (-Complex.I)))/4

lemma reconstruct_form (β : ℝ) (k : ℤ) (P : Blend) (L₁ L₂ : Line N) :
    reconstruct (form β k P L₁ L₂) = gram β k P L₁ L₂ := by
  simp only [reconstruct,form,map_neg,map_one,Complex.conj_I]
  linear_combination (-(gram β k P L₁ L₂)/2 + gram β k P L₂ L₁/2) * Complex.I_sq

theorem square_polarization {j : ℕ} (h : T.sidesFit (scaleAt j)) :
    reconstruct (fun z => (realSquare T j z:ℂ)) = samplePair T j := by
  simp_rw [square_real h]
  exact reconstruct_form _ _ _ _ _

end YMCS.Marked.BoxSquare
end

end

-- SymmetricFour
section
/-! Transfer four ordinary real limits to a complex mixed limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def HasSquareLimit (H : Filter ι) (Y : ι → Twin n m) (j : ℕ) (z : ℂ) :=
  ∃ r : ℝ, Tendsto (fun i => realSquare (Y i) j z) H (𝓝 r)

lemma HasSquareLimit.complex {j : ℕ} {z : ℂ} (a : HasSquareLimit H Y j z) :
    ∃ r : ℂ, Tendsto (fun i => (realSquare (Y i) j z:ℂ)) H (𝓝 r) := by
  obtain ⟨r,t⟩ := a
  exact ⟨r,((Complex.continuous_ofReal.tendsto r).comp t)⟩

def Four (H : Filter ι) (Y : ι → Twin n m) (j : ℕ) :=
  HasSquareLimit H Y j 1 ∧ HasSquareLimit H Y j (-1) ∧
  HasSquareLimit H Y j Complex.I ∧ HasSquareLimit H Y j (-Complex.I)

theorem four_recovers {j : ℕ} (q : ∀ᶠ i in H, (Y i).sidesFit (scaleAt j))
    (w : Four H Y j) : ∃ z, Tendsto (fun i => samplePair (Y i) j) H (𝓝 z) := by
  obtain ⟨a,b,c,d⟩ := w
  obtain ⟨_,p⟩ := a.complex
  obtain ⟨_,r⟩ := b.complex
  obtain ⟨_,s⟩ := c.complex
  obtain ⟨_,t⟩ := d.complex
  refine ⟨_,(((p.sub r).add ((s.sub t).const_mul Complex.I)).div_const 4).congr' ?_⟩
  filter_upwards [q] with i h
  exact square_polarization h

lemma hold_fit (A : Arm X s l) (D : Arm X s m) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (v : Clear (times X) s) (c : 0 < ρ) (b : available X s ρ) :
    ∀ᶠ o in evens X, (twinAt A D k p o).sidesFit ρ := by
  filter_upwards [even_panel h,(mesh_shrinks X).eventually (gt_mem_nhds c),
    all_slack h (even_tends X) v b] with o e y z
  obtain ⟨r,e⟩ := e
  exact ⟨r,e,folded_room e c (le_of_lt y) (fun i => z (A.pick i)),
    folded_room e c (le_of_lt y) (fun j => z (D.pick j))⟩

def SquareTests (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, ∀ s : ℝ, Clear (times X) s →
    ∀ (l m : ℕ) (A : Arm X s l) (D : Arm X s m) (p : Fin n → Label),
      ∀ᶠ j in atTop, Four (evens X) (twinAt A D k p) j

theorem pairs_of_squares (w : SquareTests k) : Pairs k := by
  intro n e X h s v l m A D p
  filter_upwards [w n e X h s v l m A D p,scale_small.eventually (available_small h v)]
    with j q b
  exact four_recovers (hold_fit A D k p h v (scale_positive j) b) q

end YMCS.Marked.BoxSquare
end

end

-- SymmetricExact
section
/-! One-point convergence and four nonnegative real averaged squares characterize the full target. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

lemma squares_of_pairs (w : Pairs k) : SquareTests k := by
  intro n e X h s a l m A D p
  have f := w n e X h s a
  filter_upwards [f l l A A p,f l m A D p,f m l D A p,f m m D D p] with j r₁ r₂ r₃ r₄
  obtain ⟨u,t⟩ := r₁
  obtain ⟨v,q⟩ := r₂
  obtain ⟨x,b⟩ := r₃
  obtain ⟨y,c⟩ := r₄
  have every (z : ℂ) : HasSquareLimit (evens X) (twinAt A D k p) j z := by
    have g := (t.add (q.const_mul (conj z))).add
      ((b.const_mul z).add (c.const_mul (z * conj z)))
    exact ⟨_,(Complex.continuous_re.tendsto _).comp g⟩
  exact ⟨every _,every _,every _,every _⟩

theorem square_iff (l : ℕ) : SeparatedProducts (l:ℤ) ↔ SquareTests (l:ℤ) :=
  (pair_iff l).trans ⟨squares_of_pairs,pairs_of_squares⟩

theorem fixed_squares (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ SquareTests (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,square_iff]

theorem eventual_positive (A : Arm X s l) (D : Arm X s m) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (v : Clear (times X) s) :
    ∀ᶠ j in atTop, ∀ᶠ o in evens X, ∀ z : ℂ, 0 ≤ quadratic (twinAt A D k p o) j z := by
  filter_upwards [scale_small.eventually (available_small h v)] with j b
  filter_upwards [hold_fit A D k p h v (scale_positive j) b] with o c
  exact square_positive c

end YMCS.Marked.BoxSquare
end

end

-- SymmetricOrigin
section
/-! One mark at the origin, shifted a quarter period into the reflection panel. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def zeroData (L : Period) : Samples 1 := (L,0)

lemma zero_sep (u : L ∈ sizes) : zeroData L ∈ separated 1 :=
  ⟨u,fun i j p => (p (Subsingleton.elim i j)).elim⟩

lemma quarter_clear (L : Period) : Clear (times (zeroData L)) (1/4) := by
  have g : Int.fract (1/4:ℝ) = 1/4 :=
    Int.fract_eq_iff.mpr ⟨by norm_num,by norm_num,0,by simp⟩
  intro j
  change 0 < Int.fract (0+1/4:ℝ) ∧ Int.fract (0+1/4:ℝ) ≠ 1/2
  rw [zero_add,g]
  norm_num

def quarterArm (L : Period) : SplitGeometry.Arm (zeroData L) (1/4) 1 where
  pick := Function.Embedding.refl _
  pos := one_pos
  same := by
    left
    intro j
    change Int.fract (0+1/4:ℝ) < 1/2
    rw [zero_add,Int.fract_eq_iff.mpr
      (show 0 ≤ (1/4:ℝ) ∧ (1/4:ℝ) < 1 ∧ ∃ z : ℤ, 1/4-(1/4:ℝ) = z from
        ⟨by norm_num,by norm_num,0,by simp⟩)]
    norm_num

def atZero (q : Mesh 1) : Observation 1 1 := ⟨q,0,0⟩

lemma grid_origin (h : Tendsto V H (approach thermalNode L)) :
    Tendsto (fun i => atZero (V i)) H (approach fieldNode (zeroData L)) := by
  have f : Tendsto (fun i => thermalNode (V i)) H (𝓝 (0,L)) := tendsto_comap_iff.mp h
  refine tendsto_comap_iff.mpr (f.fst_nhds.prodMk_nhds
    (f.snd_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun d => ?_)))
  simpa [atZero] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=H))

lemma even_origin (h : Tendsto V H (approach thermalNode L))
    (v : ∀ i d, 2 ∣ ((V i).sides d).val) :
    Tendsto (fun i => atZero (V i)) H (evens (zeroData L)) := by
  refine tendsto_inf.mpr ⟨grid_origin h,tendsto_principal.mpr ?_⟩
  exact Eventually.of_forall fun i d _ => v i d

end YMCS.Marked.BoxSquare
end

end

-- SymmetricSparse
section
/-! Even-sided one-point tests recover the full reference subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def EvenFirst (k : ℤ) := ∀ L ∈ sizes, ∃ z : ℝ,
  Tendsto (fun o => firstReal k o.grid) (evens (zeroData L)) (𝓝 z)

lemma even_first (w : FirstEstimate k) : EvenFirst k := by
  intro L h
  obtain ⟨z,t⟩ := w L h
  exact ⟨z,t.comp ((grid_tends (zeroData L)).comp (even_tends _))⟩

variable (J U₁ U₂ : Unpaired.Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

lemma rectangle_two (u : MultipleCounts J U₁ U₂ (bySpacing pairStep)) :
    ∀ q d, 2 ∣ ((rectangle J U₁ U₂ q).sides d).val := by
  intro q d
  have e (Q : Unpaired.Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L)) :
      max 1 (Q.len q) = Q.len q := max_eq_right (by have := Q.big q; omega)
  fin_cases d <;> simp only [rectangle,dim,Torus.Bridge.Chart.length,e]
  · exact u.2.1 q
  · exact u.2.2 q
  exact u.1 q

theorem first_of_even (w : EvenFirst (l:ℤ)) : FirstEstimate (l:ℤ) := by
  obtain ⟨j,v⟩ := covers_two 3
  apply (sparse_iff l (j:=j) (M:=bySpacing pairStep) (fun L _ => v L)).mpr
  intro L h
  obtain ⟨z,f⟩ := w L h
  obtain ⟨y,t⟩ := w (fun _ => 1) (fun _ => one_pos)
  refine ⟨z-y,?_⟩
  intro S A E U V W a c d b
  have r := rect_limit S A E (spacing L)
  have m := rect_limit U V W (spacing L)
  rw [a] at r
  rw [c] at m
  rw [pair_eq,Complex.ofReal_sub]
  exact ((f.ofReal.comp (even_origin r (rectangle_two S A E d))).congr
    (f₂:=armResponse S A E l (diag 0)) (fun q => first_real l (rectangle S A E q))).sub
    ((t.ofReal.comp (even_origin m (rectangle_two U V W b))).congr
      (fun q => first_real l (rectangle U V W q)))

end YMCS.Marked.BoxSquare
end

end

-- SymmetricPhysical
section
/-! Exact one-clover identity with the original reference cube subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def singleLabel : Fin 1 → Label := fun _ => diag 0

def centered (q : Mesh 1) (k : ℤ) (x : Site q.sides) :=
  localQ q.a (beta 1 q.a) k (diag 0) x

def calibrated (q : Mesh 1) (k : ℤ) (x : Site q.sides) (d : ℝ) (U : Field q.sides) :=
  Q q.a (beta 1 q.a) k q.ref (diag 0) x U + d

lemma at_site (q : Mesh 1) (k : ℤ) (x : Site q.sides) :
    (firstReal k q:ℂ) = single q.a (beta 1 q.a) k q.ref (diag 0) x := by
  rw [first_real,oneDiag,single,single,target_const _ _ _ x 0]

lemma calibrated_split (q : Mesh 1) (k : ℤ) (x : Site q.sides) (d : ℝ) :
    calibrated q k x d = fun U => centered q k x U - (-(↑(firstReal k q + d):ℂ)) := by
  funext U
  rw [Complex.ofReal_add,at_site q k x]
  unfold calibrated centered localQ Q single
  ring

lemma centered_cont (q : Mesh 1) (k : ℤ) (x : Site q.sides) : Continuous (centered q k x) :=
  ((Y_continuous _ _ _).sub continuous_const).div_const _

lemma calibrated_pair (q : Mesh 1) (k : ℤ) (x y : Site q.sides) (d : ℝ) :
    bil (beta 1 q.a) k (calibrated q k x d) (calibrated q k y d) =
    bil (beta 1 q.a) k (centered q k x) (centered q k y) + (↑((firstReal k q+d)^2):ℂ) := by
  rw [calibrated_split,calibrated_split]
  let c : Field q.sides → ℂ := fun _ => -(↑(firstReal k q+d):ℂ)
  have p : Continuous c := continuous_const
  have a := centered_cont q k x
  have b := centered_cont q k y
  have cc : Continuous (fun U => centered q k y U - c U) := b.sub p
  rw [bil_sub_left _ _ a p cc,bil_sub_right _ _ a b p,bil_sub_right _ _ p b p]
  unfold bil centered c
  rw [avg_right,avg_left,avg_const (grid_nz k q),localQ_zero _ _ _ (grid_nz k q),
    localQ_zero _ _ _ (grid_nz k q),Complex.ofReal_pow]
  ring

end YMCS.Marked.BoxSquare
end

end

-- SymmetricShifted
section
/-! The two shifted reference-clover squares have an identical intrinsic covariance term. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def seed (L : Period) (k : ℤ) := twinAt (quarterArm L) (quarterArm L) k singleLabel

def slotAt (L : Period) (o : Observation 1 1) (i : ℤ) :=
  folded (zeroData L) (1/4) o 0 + clockStep o.grid.sides i

lemma seed_corr (L : Period) (k : ℤ) (o : Observation 1 1) (i j : ℤ) :
    (seed L k o).corr i j = bil (beta 1 o.grid.a) k (centered o.grid k (slotAt L o i))
      (centered o.grid k (reflectSite (slotAt L o j))) := by
  have s : signs singleLabel = 1 := by
    simp [signs,singleLabel,parity,Cyclic.diag]
  change crossed o.grid.a (beta 1 o.grid.a) k singleLabel
    (Shell.later (folded (zeroData L) (1/4) o) i) singleLabel
    (Shell.later (folded (zeroData L) (1/4) o) j) = _
  simp only [crossed,s,one_mul,LinkRP.word,Fintype.prod_unique]
  rfl

def referenceForm (L : Period) (k : ℤ) (o : Observation 1 1) (j : ℕ) (d : ℝ) : ℂ :=
  let P := window o.grid j
  P.avg fun i => P.avg fun t =>
    bil (beta 1 o.grid.a) k (calibrated o.grid k (slotAt L o i) d)
      (calibrated o.grid k (reflectSite (slotAt L o t)) d)

lemma avg_shift (P : Blend) (f : ℤ → ℂ) (z : ℂ) :
    P.avg (fun i => f i + z) = P.avg f + z := by
  have t := P.avg_sub f (fun _ => -z)
  rw [P.avg_const] at t
  simpa only [sub_neg_eq_add] using t.symm

lemma reference_eq (L : Period) (k : ℤ) (o : Observation 1 1) (j : ℕ) (d : ℝ) :
    referenceForm L k o j d =
      samplePair (seed L k o) j + (↑((firstReal k o.grid + d)^2):ℂ) := by
  simp only [referenceForm,calibrated_pair,avg_shift,samplePair,Twin.test,seed_corr]
  rfl

def refSquare (L : Period) (k : ℤ) (o : Observation 1 1) (j : ℕ) (d : ℝ) :=
  (referenceForm L k o j d).re

lemma ref_difference (L : Period) (k : ℤ) (o : Observation 1 1) (j : ℕ) :
    firstReal k o.grid = (refSquare L k o j 1 - refSquare L k o j (-1))/4 := by
  simp only [refSquare,reference_eq,Complex.add_re,Complex.ofReal_re]
  ring

end YMCS.Marked.BoxSquare
end

end

-- SymmetricAnchor
section
/-! Reference-square limits are necessary and determine the entire one-point subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

lemma seed_positive {o : Observation 1 1} {j : ℕ}
    (h : (seed L k o).sidesFit (scaleAt j)) : 0 ≤ samplePair (seed L k o) j := by
  have p := square_positive h 0
  simp only [quadratic,form,map_zero,zero_mul,add_zero] at p
  exact p

theorem reference_positive (k : ℤ) (u : L ∈ sizes) :
    ∀ᶠ j in atTop, ∀ᶠ o in evens (zeroData L), ∀ d : ℝ, 0 ≤ referenceForm L k o j d := by
  have a := quarter_clear L
  have h := zero_sep u
  filter_upwards [scale_small.eventually (available_small h a)] with j b
  filter_upwards [hold_fit (quarterArm L) (quarterArm L) k singleLabel h a
    (scale_positive j) b] with o p d
  rw [reference_eq]
  exact add_nonneg (seed_positive p) (Complex.nonneg_iff.mpr ⟨sq_nonneg (firstReal k o.grid+d),rfl⟩)

def RefLimit (L : Period) (k : ℤ) (j : ℕ) (d : ℝ) :=
  ∃ z, Tendsto (fun o => refSquare L k o j d) (evens (zeroData L)) (𝓝 z)

def ReferenceTests (k : ℤ) :=
  ∀ L ∈ sizes, ∀ᶠ j in atTop, RefLimit L k j 1 ∧ RefLimit L k j (-1)

theorem first_of_reference (w : ReferenceTests (l:ℤ)) : FirstEstimate (l:ℤ) := by
  apply first_of_even
  intro L u
  obtain ⟨j,⟨x,f⟩,⟨y,z⟩⟩ := (w L u).exists
  exact ⟨(x-y)/4,((f.sub z).div_const 4).congr fun o => (ref_difference L _ o j).symm⟩

theorem reference_of_both (h : FirstEstimate k) (w : SeparatedProducts k) :
    ReferenceTests k := by
  intro L u
  have a := quarter_clear L
  have g := zero_sep u
  obtain ⟨z,t⟩ := even_first h L u
  filter_upwards [scale_small.eventually (available_small g a)] with j b
  obtain ⟨x,p⟩ := diagonal_limit (quarterArm L) singleLabel w g a b (scale_positive j)
  have d (c : ℝ) : RefLimit L k j c := by
    refine ⟨x.re + (z+c)^2,?_⟩
    simp only [refSquare,reference_eq,Complex.add_re,Complex.ofReal_re]
    exact ((Complex.continuous_re.tendsto _).comp p).add ((t.add_const c).pow 2)
  exact ⟨d _,d _⟩

end YMCS.Marked.BoxSquare
end

end

-- SymmetricCriterion
section
/-! All field-construction tests can be taken to be limits of nonnegative real reflected squares. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.BoxSquare
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

open scoped ComplexOrder
variable {B C : ℝ} {T : Twin n m} {Y : ι → Twin n m}

def PositiveTests (k : ℤ) := ReferenceTests k ∧ SquareTests k

theorem positive_criterion (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ PositiveTests (k.natAbs:ℤ) := by
  rw [reduced_abs k a b]
  constructor
  · rintro ⟨x,y⟩
    exact ⟨reference_of_both x y,(square_iff _).mp y⟩
  rintro ⟨x,y⟩
  exact ⟨first_of_reference x,(square_iff _).mpr y⟩

theorem reference_iff_given_products (f : SeparatedProducts (l:ℤ)) :
    FirstEstimate (l:ℤ) ↔ ReferenceTests (l:ℤ) :=
  ⟨fun h => reference_of_both h f,first_of_reference⟩

end YMCS.Marked.BoxSquare
end

end

-- WindowRatio
section
/-! Two fixed widths suffice for a recursively decreasing sequence of interval lengths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

def ratio : ℝ := (Real.sqrt 5-1)/2

lemma ratio_range : 3/5 ≤ ratio ∧ ratio < 1 := by
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have y := Real.sqrt_nonneg 5
  unfold ratio
  constructor <;> nlinarith

lemma ratio_pos : 0 < ratio := by linarith [ratio_range.1]

lemma ratio_identity : ratio^2 = 1-ratio := by
  have z := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold ratio
  nlinarith

def spanAt (ρ : ℝ) (j : ℕ) := 2*ρ * ratio^j

lemma span_pos (h : 0 < ρ) (j : ℕ) : 0 < spanAt ρ j :=
  mul_pos (by positivity) (pow_pos ratio_pos j)

lemma span_step (ρ : ℝ) (j : ℕ) : spanAt ρ (j+1) = spanAt ρ j * ratio := by
  simp only [spanAt,pow_succ,mul_assoc]

lemma span_split (ρ : ℝ) (j : ℕ) :
    spanAt ρ (j+2) + spanAt ρ (j+1) = spanAt ρ j := by
  unfold spanAt
  rw [pow_add,ratio_identity,pow_succ]
  ring

lemma span_clear (h : 0 < ρ) (j : ℕ) :
    3 * spanAt ρ (j+2) ≤ 2 * spanAt ρ (j+1) := by
  rw [← sub_eq_of_eq_add (span_split ρ j).symm,span_step]
  nlinarith [ratio_range.1,span_pos h j]

lemma span_limit (ρ : ℝ) : Tendsto (spanAt ρ) atTop (𝓝 0) := by
  unfold spanAt
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_pos.le ratio_range.2).const_mul (2*ρ)

end YMCS.Marked.TwoWidths
end

end

-- WindowSegments
section
/-! Exact additivity of the mesh-weighted rectangular sum, separately in each interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

structure Segment where
  first : ℤ
  len : ℕ

def Segment.append (I : Segment) (m : ℕ) : Segment := ⟨I.first,I.len+m⟩
def Segment.tail (I : Segment) (m : ℕ) : Segment := ⟨I.first+I.len,m⟩

def Segment.total (I : Segment) (F : ℤ → ℂ) :=
  ∑ i ∈ range I.len, F (I.first + i)

lemma Segment.split (I : Segment) (m : ℕ) (F : ℤ → ℂ) :
    (I.append m).total F = I.total F + (I.tail m).total F := by
  simp only [append,tail,total,sum_range_add,Nat.cast_add,add_assoc]

def rectangleSum (T : Twin n m) (I J : Segment) :=
  (T.q.a:ℂ)^2 * I.total (fun i => J.total (T.corr i))

lemma extend_left (T : Twin n m) (I J : Segment) (h : ℕ) :
    rectangleSum T (I.append h) J = rectangleSum T I J + rectangleSum T (I.tail h) J := by
  simp only [rectangleSum,Segment.split,mul_add]

lemma extend_right (T : Twin n m) (I J : Segment) (h : ℕ) :
    rectangleSum T I (J.append h) = rectangleSum T I J + rectangleSum T I (J.tail h) := by
  simp only [rectangleSum,Segment.split]
  simp only [Segment.total,sum_add_distrib,mul_add]

def Observed (H : Filter ι) (T : ι → Twin n m) (I J : ι → Segment) :=
  ∃ z, Tendsto (fun i => rectangleSum (T i) (I i) (J i)) H (𝓝 z)

lemma observed_left {I J : ι → Segment} {h : ι → ℕ}
    (f : Observed H T (fun i => (I i).append (h i)) J)
    (g : Observed H T (fun i => (I i).tail (h i)) J) : Observed H T I J := by
  obtain ⟨u,x⟩ := f
  obtain ⟨v,y⟩ := g
  exact ⟨u-v,(x.sub y).congr fun i => by simp only [extend_left,add_sub_cancel_right]⟩

lemma observed_right {I J : ι → Segment} {h : ι → ℕ}
    (f : Observed H T I (fun i => (J i).append (h i)))
    (g : Observed H T I (fun i => (J i).tail (h i))) : Observed H T I J := by
  obtain ⟨u,x⟩ := f
  obtain ⟨v,y⟩ := g
  exact ⟨u-v,(x.sub y).congr fun i => by simp only [extend_right,add_sub_cancel_right]⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowLengths
section
/-! Track limiting physical endpoints during exact interval subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def Ranges (H : Filter ι) (V : ι → Mesh 1) (I : ι → Segment) (ρ w : ℝ) : Prop :=
  (∃ d : ℝ, |d| ≤ ρ+2*w ∧ Tendsto (fun i => ((I i).first:ℝ)*(V i).a) H (𝓝 d)) ∧
  Tendsto (fun i => ((I i).len:ℝ)*(V i).a) H (𝓝 w)

lemma Ranges.widen (p : Ranges H V I ρ u) (y : 0 < v)
    (a : Tendsto (fun i => (h i:ℝ)*(V i).a) H (𝓝 v)) :
    Ranges H V (fun i => (I i).append (h i)) ρ (u+v) := by
  obtain ⟨⟨d,l,g⟩,e⟩ := p
  refine ⟨⟨d,by linarith,g⟩,?_⟩
  simpa only [Segment.append,Nat.cast_add,add_mul] using e.add a

lemma Ranges.remainder (p : Ranges H V I ρ u) (y : 0 < u) (b : 3*u ≤ 2*v)
    (a : Tendsto (fun i => (h i:ℝ)*(V i).a) H (𝓝 v)) :
    Ranges H V (fun i => (I i).tail (h i)) ρ v := by
  obtain ⟨⟨d,l,g⟩,e⟩ := p
  refine ⟨⟨d+u,?_,?_⟩,a⟩
  · rw [abs_le] at l ⊢
    constructor <;> linarith
  simpa only [Segment.tail,Int.cast_add,Int.cast_natCast,add_mul] using g.add e

end YMCS.Marked.TwoWidths
end

end

-- WindowExtend
section
/-! An additive test at two macroscopic widths determines arbitrarily small widths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def Subtracts (P : (ι → Segment) → Prop) :=
  ∀ (I : ι → Segment) (h : ι → ℕ), P (fun i => (I i).append (h i)) →
    P (fun i => (I i).tail (h i)) → P I

def atWidth (H : Filter ι) (V : ι → Mesh 1) (ρ : ℝ) (P : (ι → Segment) → Prop) (j : ℕ) :=
  ∀ I, Ranges H V I ρ (spanAt ρ j) → P I

theorem widths_extend (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    {P : (ι → Segment) → Prop} (b : Subtracts P)
    (f : atWidth H V ρ P 0) (g : atWidth H V ρ P 1) (j : ℕ) :
    atWidth H V ρ P j := by
  suffices v : ∀ l, atWidth H V ρ P l ∧ atWidth H V ρ P (l+1) from (v j).1
  intro l
  induction l with
  | zero => exact ⟨f,g⟩
  | succ l ih =>
    refine ⟨ih.2,?_⟩
    intro I z
    let h (i : ι) := lengthAt (V i) (spanAt ρ (l+1))
    have t : Tendsto (fun i => (h i:ℝ)*(V i).a) H (𝓝 (spanAt ρ (l+1))) :=
      length_tracks a (span_pos p _).le
    apply b I h
    · have q := z.widen (span_pos p _) t
      rw [show l.succ+1=l+2 from rfl,span_split] at q
      exact ih.1 _ q
    exact ih.2 _ (z.remainder (span_pos p _) (span_clear p l) t)

end YMCS.Marked.TwoWidths
end

end

-- WindowGrid
section
/-! Extend the four width combinations to all pairs of recursively obtained widths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def Probes (H : Filter ι) (T : ι → Twin n m) (ρ : ℝ) (j k : ℕ) :=
  ∀ I J, Ranges H (fun i => (T i).q) I ρ (spanAt ρ j) →
    Ranges H (fun i => (T i).q) J ρ (spanAt ρ k) → Observed H T I J

def FourWidths (H : Filter ι) (T : ι → Twin n m) (ρ : ℝ) :=
  ∀ j ≤ 1, ∀ k ≤ 1, Probes H T ρ j k

theorem all_widths (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : FourWidths H T ρ) (j k : ℕ) : Probes H T ρ j k := by
  intro I J y z
  have h (d : ℕ) (w : d ≤ 1) (K : ι → Segment)
      (c : Ranges H (fun i => (T i).q) K ρ (spanAt ρ d)) : Observed H T I K := by
    apply widths_extend (P:=fun Q => Observed H T Q K) p a _ _ _ j I y
    · exact fun _ _ f g => observed_left f g
    · exact fun _ t => b 0 (by decide) d w _ _ t c
    · exact fun _ t => b 1 le_rfl d w _ _ t c
  apply widths_extend (P:=fun Q => Observed H T I Q) p a _ _ _ k J z
  · exact fun _ _ f g => observed_right f g
  · exact h 0 (by decide)
  · exact h 1 le_rfl

end YMCS.Marked.TwoWidths
end

end

-- WindowNormalize
section
/-! A positive limiting length permits exact conversion between the weighted integral and the mean. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def full (u : ℤ) (m : ℕ) : Segment := ⟨u,m+1⟩

lemma full_avg (u : ℤ) (m : ℕ) (F : ℤ → ℂ) :
    ((m:ℂ)+1)*(box u m).avg F = (full u m).total F := by
  rw [box_sum,plain,Nat.cast_succ,mul_inv_cancel_left₀ (by
    exact_mod_cast (show m+1 ≠ 0 by omega))]
  rw [full,Segment.total,← Fin.sum_univ_eq_sum_range]

lemma total_scale (I : Segment) (f : ℤ → ℂ) (z : ℂ) :
    I.total (fun i => z*f i) = z*I.total f := by
  simp only [Segment.total,Finset.mul_sum]

theorem box_identity (T : Twin n m) (u v : ℤ) (d e : ℕ) :
    rectangleSum T (full u d) (full v e) =
      (((d:ℂ)+1)*T.q.a) * (((e:ℂ)+1)*T.q.a) * T.test (box u d) (box v e) := by
  unfold rectangleSum Twin.test
  simp_rw [← full_avg v,total_scale,← full_avg u]
  ring

def normal (I : Segment) := box I.first (I.len-1)
def measureLen (q : Mesh 1) (I : Segment) : ℂ := I.len*(q.a:ℂ)

theorem rectangle_id (T : Twin n m) (I J : Segment) (p : 0 < I.len) (q : 0 < J.len) :
    rectangleSum T I J = measureLen T.q I * measureLen T.q J * T.test (normal I) (normal J) := by
  have e (S : Segment) (y : 0 < S.len) : full S.first (S.len-1) = S := by
    simp [full,Nat.sub_add_cancel y]
  have z := box_identity T I.first J.first (I.len-1) (J.len-1)
  rw [e I p,e J q,Nat.cast_sub p,Nat.cast_sub q,Nat.cast_one,sub_add_cancel,sub_add_cancel] at z
  exact z

end YMCS.Marked.TwoWidths
end

end

-- WindowAverage
section
/-! Convergence of the normalized average is equivalent for nondegenerate windows. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

lemma Ranges.positive (e : Ranges H V I ρ u) (p : 0 < u) :
    ∀ᶠ i in H, 0 < (I i).len := by
  filter_upwards [e.2.eventually (lt_mem_nhds p)] with i y
  by_contra q
  simp [Nat.eq_zero_of_not_pos q] at y

lemma Ranges.scale (e : Ranges H V I ρ u) :
    Tendsto (fun i => measureLen (V i) (I i)) H (𝓝 (u:ℂ)) := by
  simpa only [measureLen,Complex.ofReal_mul,Complex.ofReal_natCast,Function.comp_def] using
    (Complex.continuous_ofReal.tendsto _).comp e.2

def AverageLimit (H : Filter ι) (T : ι → Twin n m) (I J : ι → Segment) :=
  ∃ z, Tendsto (fun i => (T i).test (normal (I i)) (normal (J i))) H (𝓝 z)

theorem average_iff (e : Ranges H (fun i => (T i).q) I ρ u)
    (f : Ranges H (fun i => (T i).q) J ρ v) (p : 0 < u) (b : 0 < v) :
    AverageLimit H T I J ↔ Observed H T I J := by
  have g := e.scale.mul f.scale
  have d : (u:ℂ)*(v:ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast p.ne') (by exact_mod_cast b.ne')
  constructor
  · rintro ⟨z,t⟩
    refine ⟨_,(g.mul t).congr' ?_⟩
    filter_upwards [e.positive p,f.positive b] with i a c
    exact (rectangle_id _ _ _ a c).symm
  rintro ⟨z,t⟩
  refine ⟨_,(t.div g d).congr' ?_⟩
  filter_upwards [e.positive p,f.positive b,g.eventually_ne d] with i a c l
  change rectangleSum (T i) (I i) (J i) / (measureLen (T i).q (I i) * measureLen (T i).q (J i)) = _
  rw [rectangle_id _ _ _ a c,mul_div_cancel_left₀ _ l]

end YMCS.Marked.TwoWidths
end

end

-- WindowBand
section
/-! Convert shrinking rectangular sums into the symmetric time probes of the reflection estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def band (q : Mesh 1) (w : ℝ) := full (-2*(breadth q (w/20):ℤ)) (4*breadth q (w/20))

lemma band_range (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (p : 0 < w) (r : 0 < ρ) :
    Ranges H V (fun i => band (V i) w) ρ w := by
  have z := wide_motion a (by positivity : 0 < w/20)
  refine ⟨⟨-10*(w/20),?_,z.start⟩,?_⟩
  · rw [abs_le]
    constructor <;> linarith
  have h := z.size.add a
  rw [show 20*(w/20)+0 = w by ring] at h
  simpa only [band,full,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using h

lemma band_normal (q : Mesh 1) (w : ℝ) :
    normal (band q w) = broad (breadth q (w/20)) := rfl

def bandLimit (H : Filter ι) (T : ι → Twin n m) (w : ℝ) :=
  ∃ z, Tendsto (fun i => (T i).test (normal (band (T i).q w)) (normal (band (T i).q w))) H (𝓝 z)

theorem bands (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : FourWidths H T ρ) (j : ℕ) : bandLimit H T (spanAt ρ j) := by
  have t := span_pos p j
  have y := band_range (V:=fun i => (T i).q) a t p
  exact (average_iff y y t t).mpr (all_widths p a b j j _ _ y y)

lemma band_radius (q : Mesh 1) (p : 0 < w) :
    (normal (band q w)).radius q.a (w/2) := by
  let M := breadth q (w/20)
  intro i
  have z := box_fits (-2*(M:ℤ)) (4*M) i
  have y : -2*(M:ℤ) ≤ (normal (band q w)).time i ∧ (normal (band q w)).time i ≤ 2*(M:ℤ) := by
    change -2*(M:ℤ) ≤ (box (-2*(M:ℤ)) (4*M)).time i ∧
      (box (-2*(M:ℤ)) (4*M)).time i ≤ 2*(M:ℤ)
    constructor <;> omega
  have c : |((normal (band q w)).time i:ℝ)| ≤ 2*(M:ℝ) := by
    rw [abs_le]
    exact_mod_cast y
  refine (mul_le_mul_of_nonneg_right c q.pos.le).trans ?_
  have f : (M:ℝ)*q.a ≤ 5*(w/20) := length_max q (by positivity)
  linarith

theorem band_probes (p : 0 < ρ) (b : ∀ j, bandLimit H T (spanAt ρ j)) : timeTests H T := by
  intro η h
  obtain ⟨j,v⟩ := ((span_limit ρ).eventually (gt_mem_nhds h)).exists
  obtain ⟨z,f⟩ := b j
  let P (i : ι) := normal (band (T i).q (spanAt ρ j))
  have g (i) : (P i).radius (T i).q.a (η/2) :=
    fun r => (band_radius _ (span_pos p j) r).trans (div_le_div_of_nonneg_right (le_of_lt v) (by norm_num))
  exact ⟨P,P,z,f,Eventually.of_forall fun i => ⟨g i,g i⟩⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowLocal
section
/-! Use one broad scale for the two diagonals and arbitrarily narrow mixed probes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

lemma broad_bound (S : Sectors X s) (p : Fin n → Label)
    (x : bandLimit (evens X) (twinAt S.leftArm S.leftArm k p) w)
    (y : bandLimit (evens X) (twinAt S.rightArm S.rightArm k p) w) :
    boundedBroad (evens X) (S.twin k p) (w/20) := by
  obtain ⟨z,f⟩ := x
  obtain ⟨t,r⟩ := y
  apply broad_of_limit (v:=z.re+t.re)
  exact ((Complex.continuous_re.tendsto z).comp f).add ((Complex.continuous_re.tendsto t).comp r)

theorem sector_recover (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (u : 0 < ρ)
    (x : ∀ j, bandLimit (evens X) (twinAt S.leftArm S.leftArm k p) (spanAt ρ j))
    (y : ∀ j, bandLimit (evens X) (twinAt S.rightArm S.rightArm k p) (spanAt ρ j))
    (z : timeTests (evens X) (S.twin k p)) :
    ∃ t, Tendsto (localRead k p) (evens X) (𝓝 t) := by
  have l : Tendsto (fun j => spanAt ρ j/20) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (span_limit ρ).div_const 20,
      Eventually.of_forall fun _ => div_pos (span_pos u _) (by norm_num)⟩

  obtain ⟨j,b⟩ := (l.eventually (available_small h a)).exists
  have g : 0 < spanAt ρ j/20 := div_pos (span_pos u _) (by norm_num)
  obtain ⟨C,r⟩ := broad_bound S p (x j) (y j)
  have m : ∀ᶠ o in evens X, (S.twin k p o).guarded (spanAt ρ j/20) (16*max C 0) := by
    filter_upwards [S.fits k p h a g b,r,(mesh_shrinks X).eventually (gt_mem_nhds g)] with o d t y
    exact Twin.guard (le_of_lt y) d (Twin.reduce d (t.trans (le_max_left _ _)))
  by_cases d : (evens X).NeBot
  · haveI := d
    obtain ⟨u,t⟩ := point_of_time_tests g (by positivity : 0 ≤ 16*max C 0) m z
    let v := signs (p ∘ S.rightArm.pick)
    refine ⟨_,((tendsto_const_nhds (x:=v⁻¹)).mul t).congr ?_⟩
    intro o
    rw [S.regroup k p o]
    exact (S.twin k p o).read_eq.symm
  exact ⟨0,by rw [not_neBot.mp d]; exact tendsto_bot⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowCriterion
section
/-! Sufficient averaged tests using only two positive physical time widths at each geometry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def Macroscopic (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ, 0 < ρ ∧
      FourWidths (evens X) (twinAt S.leftArm S.leftArm k p) ρ ∧
      FourWidths (evens X) (twinAt S.rightArm S.rightArm k p) ρ ∧
      FourWidths (evens X) (S.twin k p) ρ

theorem macro_products (w : Macroscopic (l:ℤ)) : SeparatedProducts (l:ℤ) := by
  apply (stride_all l covers_two).mpr
  intro n a p X h
  refine all_directions h a ?_ p
  intro Y y q b
  obtain ⟨s,v,S,ρ,g,r,m,c⟩ := w n a Y y q b
  have f := mesh_shrinks Y
  exact sector_recover S b y v g (bands g f r) (bands g f m) (band_probes g (bands g f c))

theorem macro_torus (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R)
    (x : FirstEstimate (k.natAbs:ℤ)) (w : Macroscopic (k.natAbs:ℤ)) :
    FixedTorusLimit g k R :=
  (reduced_abs k a b).mpr ⟨x,macro_products w⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowRectangles
section
/-! Couple independent rectangular grids with unequal counts in the two arms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def doubleMean (n m : ℕ) (F : SquareTime → ℂ) :=
  uniform n fun t => uniform m fun u => F (t,u)

def indexed (n m : ℕ) (F : ℕ → ℕ → ℂ) (p : SquareTime) :=
  F (quant n p.1) (quant m p.2)

def doubleSum (n m : ℕ) (F : ℕ → ℕ → ℂ) :=
  plain n fun i => plain m (F i)

lemma refine_rect (m n u v : ℕ) (b : 0 < u) (d : 0 < v) (F : ℕ → ℕ → ℂ) :
    doubleMean (m*u) (n*v) (indexed m n F) = doubleSum m n F := by
  unfold doubleMean indexed doubleSum
  simp only [refine_uniform n v d]
  exact refine_uniform m u b (fun i => plain n (F i))

theorem rect_coupled {u v : ℕ} {F G : ℕ → ℕ → ℂ}
    (a : 0 < m) (b : 0 < n) (c : 0 < u) (d : 0 < v)
    (z : ∀ p, ‖indexed m n F p - indexed u v G p‖ ≤ ρ) :
    ‖doubleSum m n F - doubleSum u v G‖ ≤ ρ := by
  rw [← refine_rect m n u v c d,← refine_rect u v m n a b,mul_comm u m,mul_comm v n]
  unfold doubleMean
  rw [unit_sub]
  apply unit_bound (Nat.mul_pos a c)
  intro t
  rw [unit_sub]
  exact unit_bound (Nat.mul_pos b d) fun s => z (t,s)

theorem rect_limit_joint {M N : ι → ℕ} {F : ι → ℕ → ℕ → ℂ}
    (p : ∀ i, 0 < M i) (r : ∀ i, 0 < N i)
    (h : Joint H fun i => indexed (M i) (N i) (F i)) :
    ∃ z, Tendsto (fun i => doubleSum (M i) (N i) (F i)) H (𝓝 z) := by
  by_cases n : H.NeBot
  · haveI := n
    apply from_balls
    intro ε e
    obtain ⟨P,a,Q,b,c⟩ := eventually_prod_iff.mp (h.cauchy (half_pos e))
    obtain ⟨i,v⟩ := b.exists
    refine ⟨doubleSum (M i) (N i) (F i),?_⟩
    filter_upwards [a] with j w
    exact (rect_coupled (F:=F j) (G:=F i) (ρ:=ε/2) (p j) (r j) (p i) (r i)
      (fun x => (c w v x).le)).trans_lt (half_lt_self e)
  exact ⟨0,by rw [not_neBot.mp n]; exact tendsto_bot⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowPaths
section
/-! The selected macroscopic rectangles remain inside the allowed region under moving quantiles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

lemma span_le (r : 0 < ρ) (j : ℕ) : spanAt ρ j ≤ 2*ρ :=
  mul_le_of_le_one_right (by positivity) (pow_le_one₀ ratio_pos.le ratio_range.2.le)

def offset (I : ι → Segment) (i : ι) := (I i).first
def lastAt (I : ι → Segment) (i : ι) := (I i).len-1

lemma Ranges.moves (p : Ranges H V I ρ w) (g : 0 < w) (l : w ≤ 2*ρ)
    (a : Tendsto (fun i => (V i).a) H (𝓝 0)) : ∃ d, Motion H V (offset I) (lastAt I) d w ρ := by
  obtain ⟨d,b,t⟩ := p.1
  refine ⟨d,t,?_,?_⟩
  · have e := p.2.sub a
    rw [sub_zero] at e
    apply e.congr'
    filter_upwards [p.positive g] with i k
    simp only [lastAt,Nat.cast_sub k,Nat.cast_one,sub_mul,one_mul]
  intro z
  rw [abs_le] at b ⊢
  constructor <;> nlinarith [z.2.1,z.2.2]

def movingRect (T : ι → Twin n m) (I J : ι → Segment) (i : ι) (z : SquareTime) :=
  (T i).corr (motion (offset I) (lastAt I) i z.1) (motion (offset J) (lastAt J) i z.2)

theorem rect_joint (e : Joint H (movingRect T I J)) : AverageLimit H T I J := by
  unfold AverageLimit
  simp only [Twin.test,normal,box_sum]
  exact rect_limit_joint (M:=fun i => (I i).len-1+1) (N:=fun i => (J i).len-1+1)
    (F:=fun i x y => (T i).corr ((I i).first+x) ((J i).first+y))
    (fun _ => Nat.succ_pos _) (fun _ => Nat.succ_pos _) e

end YMCS.Marked.TwoWidths
end

end

-- WindowReverse
section
/-! Necessity of both physical widths for every split, including the two doubled arms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

lemma averages_necessary (A : SplitGeometry.Arm X s l) (D : SplitGeometry.Arm X s m)
    (p : Fin n → Label) (f : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ)
    {I J : Observation 1 n → Segment} (y : Ranges (evens X) Observation.grid I ρ u)
    (z : Ranges (evens X) Observation.grid J ρ v)
    (x₁ : 0 < u) (x₂ : u ≤ 2*ρ) (y₁ : 0 < v) (y₂ : v ≤ 2*ρ) :
    AverageLimit (evens X) (twinAt A D k p) I J := by
  obtain ⟨_,b⟩ := y.moves x₁ x₂ (mesh_shrinks X)
  obtain ⟨_,c⟩ := z.moves y₁ y₂ (mesh_shrinks X)
  apply rect_joint
  intro t
  have d : Tendsto Prod.fst (evens X ×ˢ 𝓝 t) (evens X) := tendsto_fst
  have r : Tendsto Prod.snd (evens X ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  exact moving_corr A D p f h ((even_tends X).comp d) a g (b.stay t.1) (c.stay t.2)
    (b.track (mesh_shrinks X) d r.fst_nhds) (c.track (mesh_shrinks X) d r.snd_nhds)

lemma widths_necessary (A : SplitGeometry.Arm X s l) (D : SplitGeometry.Arm X s m)
    (p : Fin n → Label) (f : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (r : 0 < ρ) :
    FourWidths (evens X) (twinAt A D k p) ρ := by
  intro i _ j _ I J y z
  apply (average_iff (T:=twinAt A D k p) y z (span_pos r i) (span_pos r j)).mp
  exact averages_necessary A D p f h a g y z (span_pos r i) (span_le r i) (span_pos r j) (span_le r j)

theorem macro_necessary (f : SeparatedProducts k) : Macroscopic k := by
  intro n _ X h z p
  obtain ⟨s,a,⟨S⟩⟩ := position z
  have w : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,b,y⟩ := ((available_small h a).and w).exists
  exact ⟨s,a,S,ρ,y,widths_necessary S.leftArm S.leftArm p f h a b y,
    widths_necessary S.rightArm S.rightArm p f h a b y,
    widths_necessary S.leftArm S.rightArm p f h a b y⟩

theorem two_widths (l : ℕ) : SeparatedProducts (l:ℤ) ↔ Macroscopic (l:ℤ) :=
  ⟨macro_necessary,macro_products⟩

theorem torus_two_widths (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ Macroscopic (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,two_widths]

end YMCS.Marked.TwoWidths
end

end

-- WindowCounts
section
/-! Two deterministic starting counts generate every finer interval by natural subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def ticks (ρ : ℝ) (q : Mesh 1) : ℕ → ℕ
  | 0 => 4*breadth q (ρ/10)+1
  | 1 => lengthAt q (spanAt ρ 1)+1
  | j+2 => ticks ρ q j - ticks ρ q (j+1)

def tracksCount (H : Filter ι) (V : ι → Mesh 1) (ρ : ℝ) (j : ℕ) :=
  Tendsto (fun i => (ticks ρ (V i) j:ℝ)*(V i).a) H (𝓝 (spanAt ρ j))

lemma span_zero (ρ : ℝ) : spanAt ρ 0 = 2*ρ := by simp [spanAt]

lemma count_zero (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0)) :
    tracksCount H V ρ 0 := by
  have z := (band_range a (show 0 < 2*ρ by positivity) p).2
  unfold tracksCount
  rw [span_zero]
  have h : 2*ρ/20 = ρ/10 := by ring
  unfold band at z
  rw [h] at z
  exact z

lemma count_one (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0)) :
    tracksCount H V ρ 1 := by
  have g := (length_tracks a (span_pos p 1).le).add a
  rw [add_zero] at g
  unfold tracksCount
  simpa only [ticks,Nat.cast_succ,add_mul,one_mul] using g

lemma count_order {j : ℕ} (p : 0 < ρ)
    (a : tracksCount H V ρ j) (b : tracksCount H V ρ (j+1)) :
    ∀ᶠ i in H, ticks ρ (V i) (j+1) < ticks ρ (V i) j := by
  have w : spanAt ρ (j+1) < spanAt ρ j := by
    linarith [span_split ρ j,span_pos p (j+2)]
  unfold tracksCount at a b
  filter_upwards [b.eventually_lt a w] with i z
  exact_mod_cast (lt_of_mul_lt_mul_right z (V i).pos.le)

theorem all_counts (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (j : ℕ) :
    tracksCount H V ρ j := by
  suffices t : ∀ d, tracksCount H V ρ d ∧ tracksCount H V ρ (d+1) from (t j).1
  intro d
  induction d with
  | zero => exact ⟨count_zero p a,count_one p a⟩
  | succ d h =>
    refine ⟨h.2,?_⟩
    have q := count_order p h.1 h.2
    unfold tracksCount at *
    have z := h.1.sub h.2
    rw [sub_eq_of_eq_add (span_split ρ d).symm] at z
    apply z.congr'
    filter_upwards [q] with i b
    rw [ticks,Nat.cast_sub b.le,sub_mul]

end YMCS.Marked.TwoWidths
end

end

-- WindowAddresses
section
/-! Finite lists of integer shifts give a countable family of exact sample locations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

structure Address where
  left : Bool
  steps : List ℕ

instance : Countable Address :=
  Function.Injective.countable (f:=fun E : Address => (E.left,E.steps)) (by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h)

def startZ (ρ : ℝ) (q : Mesh 1) (E : Address) : ℤ :=
  (if E.left then -2*(breadth q (ρ/10):ℤ) else 0) +
    ((E.steps.map (ticks ρ q)).sum:ℕ)

def startR (ρ : ℝ) (E : Address) : ℝ :=
  (if E.left then -ρ else 0) + (E.steps.map (spanAt ρ)).sum

def Address.move (E : Address) (j : ℕ) : Address := ⟨E.left,j::E.steps⟩

def routeBox (ρ : ℝ) (q : Mesh 1) (E : Address) (j : ℕ) : Segment :=
  ⟨startZ ρ q E,ticks ρ q j⟩

def Fits (ρ : ℝ) (E : Address) (j : ℕ) := |startR ρ E| ≤ ρ + 2*spanAt ρ j

lemma start_move (E : Address) (ρ : ℝ) (q : Mesh 1) (j : ℕ) :
    startZ ρ q (E.move j) = startZ ρ q E + ticks ρ q j := by
  simp only [startZ,Address.move,List.map_cons,List.sum_cons,Nat.cast_add]
  abel

lemma start_limit (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (E : Address) :
    Tendsto (fun i => (startZ ρ (V i) E:ℝ)*(V i).a) H (𝓝 (startR ρ E)) := by
  rcases E with ⟨l,t⟩
  induction t with
  | nil =>
    cases l
    · simp [startZ,startR,tendsto_const_nhds]
    have g := (wide_motion a (by positivity : 0 < ρ/10)).start
    rw [show -10*(ρ/10) = -ρ by ring] at g
    simpa only [startZ,startR,if_true,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero] using g
  | cons j t h =>
    have r : startR ρ ⟨l,j::t⟩ = startR ρ ⟨l,t⟩ + spanAt ρ j := by
      simp only [startR,List.map_cons,List.sum_cons]
      abel
    rw [r]
    have y := all_counts p a j
    unfold tracksCount at y
    apply (h.add y).congr
    intro i
    change _ = (startZ ρ (V i) ((Address.mk l t).move j) : ℝ)*(V i).a
    rw [start_move,Int.cast_add,Int.cast_natCast,add_mul]

lemma route_range (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    {E : Address} {j : ℕ} (g : Fits ρ E j) :
    Ranges H V (fun i => routeBox ρ (V i) E j) ρ (spanAt ρ j) :=
  ⟨⟨_,g,start_limit p a E⟩,all_counts p a j⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowRouting
section
/-! The two children of each requested difference have explicitly indexed legal addresses. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

variable {E F : Address} {j : ℕ}
lemma Fits.bigger (a : Fits ρ E (j+2)) (p : 0 < ρ) : Fits ρ E j := by
  unfold Fits at *
  linarith [span_split ρ j,span_pos p (j+1)]

lemma Fits.next (a : Fits ρ E (j+2)) (p : 0 < ρ) : Fits ρ (E.move (j+2)) (j+1) := by
  have g : startR ρ (E.move (j+2)) = startR ρ E + spanAt ρ (j+2) := by
    simp only [startR,Address.move,List.map_cons,List.sum_cons]
    abel
  unfold Fits at *
  rw [g]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (span_pos p _)]
  linarith [span_clear p j]

def boxesAt (V : ι → Mesh 1) (ρ : ℝ) (E : Address) (j : ℕ) :=
  fun i => routeBox ρ (V i) E j

lemma split_counts (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    (E : Address) (j : ℕ) : ∀ᶠ i in H,
    (routeBox ρ (V i) E (j+2)).append (ticks ρ (V i) (j+1)) = routeBox ρ (V i) E j := by
  filter_upwards [count_order p (all_counts p a j) (all_counts p a (j+1))] with i e
  simp only [routeBox,Segment.append,ticks,Nat.sub_add_cancel e.le]

lemma tail_counts (ρ : ℝ) (q : Mesh 1) (E : Address) (j : ℕ) :
    (routeBox ρ q E (j+2)).tail (ticks ρ q (j+1)) = routeBox ρ q (E.move (j+2)) (j+1) := by
  simp only [routeBox,Segment.tail,start_move]

end YMCS.Marked.TwoWidths
end

end

-- WindowPathsOnly
section
/-! Induction on explicit addresses using only two prescribed counts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def Follows (H : Filter ι) (P : (ι → Segment) → Prop) :=
  ∀ I J, I =ᶠ[H] J → P J → P I

def pathTest (V : ι → Mesh 1) (ρ : ℝ) (P : (ι → Segment) → Prop) (j : ℕ) :=
  ∀ E, Fits ρ E j → P (boxesAt V ρ E j)

theorem path_extend (p : 0 < ρ) (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    {P : (ι → Segment) → Prop} (b : Subtracts P) (w : Follows H P)
    (f : pathTest V ρ P 0) (g : pathTest V ρ P 1) (j : ℕ) :
    pathTest V ρ P j := by
  suffices v : ∀ l, pathTest V ρ P l ∧ pathTest V ρ P (l+1) from (v j).1
  intro l
  induction l with
  | zero => exact ⟨f,g⟩
  | succ l ih =>
    refine ⟨ih.2,?_⟩
    intro E z
    apply b _ (fun i => ticks ρ (V i) (l+1))
    · exact w _ _ (split_counts p a E l) (ih.1 E (z.bigger p))
    exact w _ _ (Eventually.of_forall fun i => tail_counts ρ (V i) E l)
      (ih.2 _ (z.next p))

lemma left_follows (H : Filter ι) (T : ι → Twin n m) (K : ι → Segment) :
    Follows H (fun I => Observed H T I K) := by
  rintro I J y ⟨z,p⟩
  refine ⟨z,p.congr' ?_⟩
  filter_upwards [y] with i h
  rw [h]

lemma right_follows (H : Filter ι) (T : ι → Twin n m) (K : ι → Segment) :
    Follows H (fun I => Observed H T K I) := by
  rintro I J y ⟨z,p⟩
  refine ⟨z,p.congr' ?_⟩
  filter_upwards [y] with i h
  rw [h]

end YMCS.Marked.TwoWidths
end

end

-- WindowTable
section
/-! The countable table of measurements determines all smaller rectangles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def slots (T : ι → Twin n m) (ρ : ℝ) := boxesAt (fun i => (T i).q) ρ

def Entry (H : Filter ι) (T : ι → Twin n m) (ρ : ℝ) (j k : ℕ) :=
  ∀ E F, Fits ρ E j → Fits ρ F k →
    Observed H T (slots T ρ E j) (slots T ρ F k)

def Table (H : Filter ι) (T : ι → Twin n m) (ρ : ℝ) :=
  ∀ j ≤ 1, ∀ k ≤ 1, Entry H T ρ j k

theorem table_of_widths (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : FourWidths H T ρ) : Table H T ρ := by
  intro j y k z E F l r
  exact b j y k z _ _ (route_range p a l) (route_range p a r)

theorem table_all (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : Table H T ρ) (j k : ℕ) : Entry H T ρ j k := by
  intro E F y z
  have h (d : ℕ) (w : d ≤ 1) (K : Address) (c : Fits ρ K d) :
      Observed H T (slots T ρ E j) (slots T ρ K d) := by
    apply path_extend p a _ (left_follows H T (slots T ρ K d)) _ _ j E y
    · exact fun _ _ f g => observed_left f g
    · exact fun _ t => b 0 (by decide) d w _ _ t c
    · exact fun _ t => b 1 le_rfl d w _ _ t c
  apply path_extend p a _ (right_follows H T (slots T ρ E j)) _ _ k F z
  · exact fun _ _ f g => observed_right f g
  · exact h 0 (by decide)
  · exact h 1 le_rfl

lemma entry_avg (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : Table H T ρ) (j k : ℕ) (E F : Address) (y : Fits ρ E j) (z : Fits ρ F k) :
    AverageLimit H T (slots T ρ E j) (slots T ρ F k) :=
  (average_iff (route_range p a y) (route_range p a z) (span_pos p j) (span_pos p k)).mpr
    (table_all p a b j k E F y z)

end YMCS.Marked.TwoWidths
end

end

-- WindowSample
section
/-! The central entry supplies the coarse bound and origin entries give arbitrarily narrow probes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

def originKey : Address := ⟨false,[]⟩
def centerKey : Address := ⟨true,[]⟩

lemma fits_origin (p : 0 < ρ) (j : ℕ) : Fits ρ originKey j := by
  simp only [Fits,startR,originKey,Bool.false_eq_true,if_false,List.map_nil,List.sum_nil,
    add_zero,abs_zero]
  linarith [span_pos p j]

lemma fits_center (p : 0 < ρ) : Fits ρ centerKey 0 := by
  simp only [Fits,startR,centerKey,if_true,List.map_nil,List.sum_nil,add_zero,abs_neg,
    abs_of_pos p,span_zero]
  linarith

lemma center_eq (ρ : ℝ) (q : Mesh 1) :
    routeBox ρ q centerKey 0 = band q (spanAt ρ 0) := by
  simp only [routeBox,centerKey,startZ,if_true,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero,
    ticks,band,full,span_zero,show 2*ρ/20=ρ/10 by ring]

lemma origin_radius {j : ℕ} (q : Mesh 1)
    (v : (ticks ρ q j:ℝ)*q.a ≤ w) :
    (normal (routeBox ρ q originKey j)).radius q.a w := by
  intro i
  let d := ticks ρ q j
  have g : i.val < d-1+1 := i.isLt
  have h : i.val ≤ d := by omega
  have z : ((normal (routeBox ρ q originKey j)).time i:ℝ) = (i.val:ℝ) := by
    simp only [normal,routeBox,startZ,originKey,Bool.false_eq_true,if_false,List.map_nil,
      List.sum_nil,Nat.cast_zero,add_zero,box,zero_add,Int.cast_natCast]
  rw [z,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h : (i.val:ℝ) ≤ d) q.pos.le).trans v

theorem table_band (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : Table H T ρ) : bandLimit H T (spanAt ρ 0) := by
  have g := entry_avg p a b 0 0 _ _ (fits_center p) (fits_center p)
  simpa only [AverageLimit,slots,boxesAt,center_eq,bandLimit] using g

theorem table_probes (p : 0 < ρ) (a : Tendsto (fun i => (T i).q.a) H (𝓝 0))
    (b : Table H T ρ) : timeTests H T := by
  intro η h
  obtain ⟨j,v⟩ := ((span_limit ρ).eventually (gt_mem_nhds (half_pos h))).exists
  obtain ⟨z,f⟩ := entry_avg p a b j j _ _ (fits_origin p j) (fits_origin p j)
  let P (i : ι) := normal (slots T ρ originKey j i)
  refine ⟨P,P,z,f,?_⟩
  have z := all_counts (V:=fun i => (T i).q) p a j
  unfold tracksCount at z
  filter_upwards [z.eventually (gt_mem_nhds v)] with i y
  exact ⟨origin_radius _ (le_of_lt y),origin_radius _ (le_of_lt y)⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowFiniteWidths
section
/-! Only one broad bound for the diagonal arms is needed alongside the countably indexed mixed table. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

theorem table_recovery (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (u : 0 < ρ)
    (y : available X s (ρ/10)) (c : boundedBroad (evens X) (S.twin k p) (ρ/10))
    (t : Table (evens X) (S.twin k p) ρ) :
    ∃ z, Tendsto (localRead k p) (evens X) (𝓝 z) := by
  have g : 0 < ρ/10 := by positivity
  obtain ⟨C,r⟩ := c
  have b : ∀ᶠ o in evens X, (S.twin k p o).guarded (ρ/10) (16*max C 0) := by
    filter_upwards [S.fits k p h a g y,r,(mesh_shrinks X).eventually (gt_mem_nhds g)] with o d f w
    exact Twin.guard (le_of_lt w) d (Twin.reduce d (f.trans (le_max_left _ _)))
  by_cases d : (evens X).NeBot
  · haveI := d
    obtain ⟨z,v⟩ := point_of_time_tests g (by positivity : 0 ≤ 16*max C 0) b
      (table_probes u (mesh_shrinks X) t)
    let e := signs (p ∘ S.rightArm.pick)
    refine ⟨_,((tendsto_const_nhds (x:=e⁻¹)).mul v).congr ?_⟩
    intro o
    rw [S.regroup k p o]
    exact (S.twin k p o).read_eq.symm
  exact ⟨0,by rw [not_neBot.mp d]; exact tendsto_bot⟩

def TwoCounts (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ, 0 < ρ ∧
      available X s (ρ/10) ∧ boundedBroad (evens X) (S.twin k p) (ρ/10) ∧
      Table (evens X) (S.twin k p) ρ

theorem products_of_table (w : TwoCounts (l:ℤ)) : SeparatedProducts (l:ℤ) := by
  apply (stride_all l covers_two).mpr
  intro n a p X h
  refine all_directions h a ?_ p
  intro Y y q b
  obtain ⟨s,v,S,ρ,g,r,m,c⟩ := w n a Y y q b
  exact table_recovery S b y v g r m c

end YMCS.Marked.TwoWidths
end

end

-- WindowComplete
section
/-! Equivalence of the countable two-count table, with one real bound, and the separated product condition. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

lemma smaller (u : 0 < ρ) (y : available X s ρ) : available X s (ρ/10) := by
  intro i
  linarith [y i]

theorem table_necessary (f : SeparatedProducts k) : TwoCounts k := by
  intro n _ X h z p
  obtain ⟨s,a,⟨S⟩⟩ := position z
  have w : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  obtain ⟨ρ,b,y⟩ := ((available_small h a).and w).exists
  have v := smaller y b
  obtain ⟨_,t⟩ := sector_broad S p f h a v (by positivity)
  refine ⟨s,a,S,ρ,y,v,broad_of_limit t,?_⟩
  exact table_of_widths y (mesh_shrinks X)
    (widths_necessary S.leftArm S.rightArm p f h a b y)

theorem table_iff (l : ℕ) : SeparatedProducts (l:ℤ) ↔ TwoCounts (l:ℤ) :=
  ⟨table_necessary,products_of_table⟩

theorem fixed_table (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ FirstEstimate (k.natAbs:ℤ) ∧ TwoCounts (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,table_iff]

end YMCS.Marked.TwoWidths
end

end

-- WindowForms
section
/-! Reflection positivity for two arbitrary time blends with unrelated widths and origins. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def dual_gram (β : ℝ) (k : ℤ) (P Q : Blend) (L₁ L₂ : Line N) : ℂ :=
  P.avg fun i => Q.avg fun j => bil β k (L₁.front i) (L₂.back j)

def dual_form (β : ℝ) (k : ℤ) (P Q : Blend) (L₁ L₂ : Line N) (z : ℂ) : ℂ :=
  dual_gram β k P P L₁ L₁ + conj z * dual_gram β k P Q L₁ L₂ +
  (z * dual_gram β k Q P L₂ L₁ + z*conj z * dual_gram β k Q Q L₂ L₂)

lemma dual_contract (β : ℝ) (k : ℤ) (P Q : Blend) (L₁ L₂ : Line N) (a b : ℂ) :
    (∑ i, ∑ j, a*(P.w i:ℂ)*conj (b*(Q.w j:ℂ)) *
      bil β k (L₁.front (P.time i)) (L₂.back (Q.time j))) =
      a*conj b * dual_gram β k P Q L₁ L₂ := by
  simp only [dual_gram,Blend.avg,map_mul,Complex.conj_ofReal,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

def dual_blocks2 (P Q : Blend) (L₁ L₂ : Line N) (i : Fin P.count ⊕ Fin Q.count) : Line N × ℤ :=
  Sum.elim (fun j => (L₁,P.time j)) (fun j => (L₂,Q.time j)) i

lemma dual_blocks_support {P Q : Blend} (l : Supports e P L₁) (w : Supports e Q L₂)
    (i : Fin P.count ⊕ Fin Q.count) :
    MirrorPair e ((dual_blocks2 P Q L₁ L₂ i).1.front (dual_blocks2 P Q L₁ L₂ i).2)
      ((dual_blocks2 P Q L₁ L₂ i).1.back (dual_blocks2 P Q L₁ L₂ i).2) := by
  cases i with
  | inl j => exact l j
  | inr j => exact w j


theorem dual_form_nonneg {P Q : Blend} (l : Supports e P L₁) (w : Supports e Q L₂)
    (g : 0 ≤ β) (k : ℤ) (z : ℂ) :
    0 ≤ dual_form β k P Q L₁ L₂ z := by
  let K := dual_blocks2 P Q L₁ L₂
  let F := fun i => (K i).1.front (K i).2
  let G := fun i => (K i).1.back (K i).2
  have t := link_form e g k F G
    (fun i => (dual_blocks_support l w i).left) (fun i => (dual_blocks_support l w i).right)
    (fun i => (dual_blocks_support l w i).early) (fun i => (dual_blocks_support l w i).image)
  let c : Fin P.count ⊕ Fin Q.count → ℂ :=
    Sum.elim (fun i => 1*(P.w i:ℂ)) (fun i => z*(Q.w i:ℂ))
  have u : 0 ≤ ∑ i, ∑ j, c i * conj (c j) * bil β k (F i) (G j) := t c
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib,c,F,G,K,dual_blocks2,Sum.elim_inl,
    Sum.elim_inr,dual_contract] at u
  simpa only [dual_form,map_one,one_mul,mul_one,add_left_comm,add_assoc,add_comm] using u

end YMCS.Marked.TwoWidths
end

end

-- WindowSupport
section
/-! Every tested address eventually lies within the signed reflection panel. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

lemma normal_radius (q : Mesh 1) (I : Segment)
    (a : |(I.first:ℝ)| * q.a ≤ 6*ρ) (b : (I.len:ℝ)*q.a ≤ 3*ρ) :
    (normal I).radius q.a (9*ρ) := by
  intro i
  have y : i.val < I.len-1+1 := i.isLt
  have z : (i.val:ℝ) ≤ I.len := by exact_mod_cast (show i.val ≤ I.len by omega)
  change |(↑(I.first+(i.val:ℤ)):ℝ)| *q.a ≤ _
  rw [Int.cast_add,Int.cast_natCast]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) q.pos.le).trans ?_
  rw [add_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ i.val)]
  linarith [mul_le_mul_of_nonneg_right z q.pos.le]

lemma Ranges.inside (g : Ranges H V I ρ w) (p : 0 < ρ) (y : w ≤ 2*ρ) :
    ∀ᶠ i in H, (normal (I i)).radius (V i).a (9*ρ) := by
  obtain ⟨⟨d,b,t⟩,f⟩ := g
  filter_upwards [t.abs.eventually (gt_mem_nhds (by linarith : |d| < 6*ρ)),
    f.eventually (gt_mem_nhds (by linarith : w < 3*ρ))] with i h z
  apply normal_radius _ _ _ (le_of_lt z)
  simpa only [abs_mul,abs_of_pos (V i).pos] using (le_of_lt h)

lemma fits_slot {P : Blend} (c : P.radius q.a (9*ρ)) (i : Fin P.count) (l : q.a ≤ ρ) :
    0-(2*(breadth q ρ:ℤ)+1) ≤ P.time i ∧ P.time i ≤ 0+(2*(breadth q ρ:ℤ)+1) := by
  have v := length_min q (5*ρ)
  have y : |(P.time i:ℝ)| ≤ 2*breadth q ρ + (1:ℝ) := by
    apply le_of_mul_le_mul_right _ q.pos
    unfold breadth
    linarith [c i]
  rw [abs_le] at y
  rw [zero_sub,zero_add]
  exact_mod_cast y

lemma fits_form {P : Blend} {j : ℕ} {x : Fin j → Site q.sides}
    (e : (q.sides 2).val = Plane.gap r 0) (v : P.radius q.a (9*ρ)) (l : q.a ≤ ρ)
    (p : Fin j → Label) (a : roomFor r x 0 (2*(breadth q ρ:ℤ)+1)) :
    Supports (r:=r+1) e P (trajectory q.a (beta 1 q.a) k p x) :=
  fun i => word_pair (r:=r+1) e _ _ _ _ (within (a _ (fits_slot v i l).1 (fits_slot v i l).2))

end YMCS.Marked.TwoWidths
end

end

-- WindowCross
section
/-! Four genuinely nonnegative real square probes recover every complex rectangular entry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def spin (T : Twin n m) (I J : Segment) (z : ℂ) :=
  dual_form (beta 1 T.q.a) T.k (normal I) (normal J) T.first T.second z

lemma spin_nonneg {T : Twin n m} {I J : Segment}
    (g : T.sidesFit ρ) (a : T.q.a ≤ ρ)
    (b : (normal I).radius T.q.a (9*ρ)) (c : (normal J).radius T.q.a (9*ρ))
    (z : ℂ) : 0 ≤ spin T I J z := by
  obtain ⟨r,e,x,y⟩ := g
  exact dual_form_nonneg (fits_form e b a T.p x) (fits_form e c a T.s y) (beta_pos T.q).le T.k z

lemma spin_at (A : SplitGeometry.Arm X s l) (D : SplitGeometry.Arm X s m) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (r : 0 < ρ)
    {I J : Observation 1 n → Segment} (y : Ranges (evens X) Observation.grid I ρ u)
    (z : Ranges (evens X) Observation.grid J ρ v) (b : u ≤ 2*ρ) (c : v ≤ 2*ρ) :
    ∀ᶠ o in evens X, ∀ t, 0 ≤ spin (twinAt A D k p o) (I o) (J o) t := by
  filter_upwards [hold_fit A D k p h a r g,(mesh_shrinks X).eventually (gt_mem_nhds r),
    y.inside r b,z.inside r c] with o e f i j
  exact spin_nonneg e (le_of_lt f) i j

lemma dual_identity (β : ℝ) (k : ℤ) (P Q : Blend) (L₁ L₂ : Line N) :
    reconstruct (dual_form β k P Q L₁ L₂) = dual_gram β k P Q L₁ L₂ := by
  simp only [reconstruct,dual_form,map_neg,map_one,Complex.conj_I]
  linear_combination (-dual_gram β k P Q L₁ L₂/2 + dual_gram β k Q P L₂ L₁/2) * Complex.I_sq

lemma spin_polarization {T : Twin n m} {I J : Segment} (h : ∀ t, 0 ≤ spin T I J t) :
    reconstruct (fun t => ((spin T I J t).re:ℂ)) = T.test (normal I) (normal J) := by
  have p (t) : ((spin T I J t).re:ℂ) = spin T I J t :=
    Complex.ext rfl (Complex.nonneg_iff.mp (h t)).2
  simp_rw [p]
  exact dual_identity _ _ _ _ _ _

end YMCS.Marked.TwoWidths
end

end

-- WindowBounds
section
/-! Two of the real table entries also determine the broad square bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def Measured (H : Filter ι) (T : ι → Twin n m) (I J : ι → Segment) (z : ℂ) :=
  ∃ d : ℝ, Tendsto (fun i => (spin (T i) (I i) (J i) z).re) H (𝓝 d)

def Phases (H : Filter ι) (T : ι → Twin n m) (I J : ι → Segment) :=
  Measured H T I J 1 ∧ Measured H T I J (-1) ∧
  Measured H T I J Complex.I ∧ Measured H T I J (-Complex.I)

lemma phase_recovery (w : Phases H T I J)
    (f : ∀ᶠ i in H, ∀ t, 0 ≤ spin (T i) (I i) (J i) t) : AverageLimit H T I J := by
  obtain ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩,⟨_,d⟩⟩ := w
  refine ⟨_,(((a.ofReal.sub b.ofReal).add
    ((c.ofReal.sub d.ofReal).const_mul Complex.I)).div_const 4).congr' ?_⟩
  filter_upwards [f] with i g
  exact spin_polarization g

def PhaseTable (H : Filter ι) (T : ι → Twin n m) (ρ : ℝ) :=
  ∀ j ≤ 1, ∀ k ≤ 1, ∀ E F, Fits ρ E j → Fits ρ F k →
    Phases H T (slots T ρ E j) (slots T ρ F k)

lemma center_sum (T : Twin n m) (ρ : ℝ) :
    let J := routeBox ρ T.q centerKey 0
    ((spin T J J 1).re + (spin T J J (-1)).re)/2 = T.broadSum (ρ/10) := by
  dsimp only
  unfold spin
  rw [center_eq,band_normal,span_zero,show 2*ρ/20=ρ/10 by ring]
  simp only [dual_form,map_one,map_neg,mul_one,one_mul,neg_mul,mul_neg,
    neg_neg,Complex.add_re,Complex.neg_re]
  unfold dual_gram Twin.broadSum smear Line.entry
  ring

theorem bound_of_table (p : 0 < ρ) (w : PhaseTable H T ρ) : boundedBroad H T (ρ/10) := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩,_⟩ :=
    w 0 (by decide) 0 (by decide) _ _ (fits_center p) (fits_center p)
  apply broad_of_limit (v:=(x+y)/2)
  exact ((a.add b).div_const 2).congr fun i => center_sum _ _

end YMCS.Marked.TwoWidths
end

end

-- WindowTest
section
/-! Convergence of the positive four-phase table follows from the separated-product limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

theorem phases_necessary (A : SplitGeometry.Arm X s l) (D : SplitGeometry.Arm X s m)
    (p : Fin n → Label) (f : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ)
    {I J : Observation 1 n → Segment} (y : Ranges (evens X) Observation.grid I ρ u)
    (z : Ranges (evens X) Observation.grid J ρ v)
    (x₁ : 0 < u) (x₂ : u ≤ 2*ρ) (y₁ : 0 < v) (y₂ : v ≤ 2*ρ) :
    Phases (evens X) (twinAt A D k p) I J := by
  obtain ⟨_,e₁⟩ := averages_necessary A A p f h a g y y x₁ x₂ x₁ x₂
  obtain ⟨_,e₂⟩ := averages_necessary A D p f h a g y z x₁ x₂ y₁ y₂
  obtain ⟨_,e₃⟩ := averages_necessary D A p f h a g z y y₁ y₂ x₁ x₂
  obtain ⟨_,e₄⟩ := averages_necessary D D p f h a g z z y₁ y₂ y₁ y₂
  have r (t : ℂ) : Measured (evens X) (twinAt A D k p) I J t := by
    have e := (e₁.add (e₂.const_mul (conj t))).add
      ((e₃.const_mul t).add (e₄.const_mul (t*conj t)))
    exact ⟨_,(Complex.continuous_re.tendsto _).comp e⟩
  exact ⟨r _,r _,r _,r _⟩

theorem phase_table_necessary (S : Sectors X s) (p : Fin n → Label) (f : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (b : 0 < ρ) :
    PhaseTable (evens X) (S.twin k p) ρ := by
  intro j _ t _ E F y z
  exact phases_necessary S.leftArm S.rightArm p f h a g (route_range b (mesh_shrinks X) y)
    (route_range b (mesh_shrinks X) z) (span_pos b j) (span_le b j) (span_pos b t) (span_le b t)

end YMCS.Marked.TwoWidths
end

end

-- WindowPositive
section
/-! The positive real measurements supply every complex coefficient required by the table theorem. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

theorem entry_positive (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (b : 0 < ρ)
    {j t : ℕ} {E F : Address} (y : Fits ρ E j) (z : Fits ρ F t) :
    ∀ᶠ o in evens X, ∀ x, 0 ≤ spin (S.twin k p o)
      (routeBox ρ o.grid E j) (routeBox ρ o.grid F t) x :=
  spin_at S.leftArm S.rightArm p h a g b (route_range b (mesh_shrinks X) y)
    (route_range b (mesh_shrinks X) z) (span_le b j) (span_le b t)

theorem table_from_phases (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (b : 0 < ρ)
    (f : PhaseTable (evens X) (S.twin k p) ρ) : Table (evens X) (S.twin k p) ρ := by
  intro j r t u E F y z
  have l := phase_recovery (f j r t u E F y z) (entry_positive S k p h a g b y z)
  exact (average_iff (T:=S.twin k p) (route_range b (mesh_shrinks X) y)
    (route_range b (mesh_shrinks X) z) (span_pos b j) (span_pos b t)).mp l

def PositiveTable (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ, 0 < ρ ∧
      available X s ρ ∧ PhaseTable (evens X) (S.twin k p) ρ

theorem positive_table_iff (l : ℕ) : SeparatedProducts (l:ℤ) ↔ PositiveTable (l:ℤ) := by
  constructor
  · intro f n _ X h z p
    obtain ⟨s,a,⟨S⟩⟩ := position z
    have w : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
    obtain ⟨ρ,b,y⟩ := ((available_small h a).and w).exists
    exact ⟨s,a,S,ρ,y,b,phase_table_necessary S p f h a b y⟩
  intro f
  apply products_of_table
  intro n e X h z p
  obtain ⟨s,a,S,ρ,y,g,c⟩ := f n e X h z p
  exact ⟨s,a,S,ρ,y,smaller y g,bound_of_table y c,table_from_phases S p h a g y c⟩

end YMCS.Marked.TwoWidths
end

end

-- WindowAnswer
section
/-! The full criterion uses one reference width per period and two deterministic widths per separated split. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TwoWidths
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry BoxSquare
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {ι : Type*} {H : Filter ι} {X : Samples n}
variable {x : Fin n → ℝ} {i j : Fin n} {b s ρ : ℝ} {r m : ℕ}
variable {V : ι → Mesh 1} {U : ι → Observation 1 n}

variable {S : Sectors X s} {p : Fin n → Label} {l : ℕ}

variable {A : Arm X s l} {D : Arm X s m} {c : ℝ}

variable {u v w a d : ℝ} {T : ι → Twin n m}

variable {I J : ι → Segment} {h : ι → ℕ}

open scoped ComplexOrder
variable {β : ℝ} {e : (N 2).val = r+1+r+1}
variable {L₁ L₂ : Line N}

def OneReference (k : ℤ) :=
  ∀ L ∈ sizes, ∃ j : ℕ, available (zeroData L) (1/4) (scaleAt j) ∧
    RefLimit L k j 1 ∧ RefLimit L k j (-1)

lemma ref_necessary (x : FirstEstimate k) (y : SeparatedProducts k) :
    OneReference k := by
  intro L v
  have a := scale_small.eventually (available_small (zero_sep v) (quarter_clear L))
  exact (a.and (reference_of_both x y L v)).exists

lemma ref_sufficient (b : OneReference (l:ℤ)) : FirstEstimate (l:ℤ) := by
  apply first_of_even
  intro L v
  obtain ⟨j,_,⟨x,f⟩,⟨y,g⟩⟩ := b L v
  exact ⟨(x-y)/4,((f.sub g).div_const 4).congr fun o => (ref_difference L _ o j).symm⟩

theorem reference_at_width (k : ℤ) (v : L ∈ sizes) {j : ℕ}
    (y : available (zeroData L) (1/4) (scaleAt j)) :
    ∀ᶠ o in evens (zeroData L), ∀ d : ℝ, 0 ≤ referenceForm L k o j d := by
  filter_upwards [hold_fit (quarterArm L) (quarterArm L) k singleLabel (zero_sep v)
    (quarter_clear L) (scale_positive j) y] with o p d
  rw [reference_eq]
  exact add_nonneg (seed_positive p)
    (Complex.nonneg_iff.mpr ⟨sq_nonneg (firstReal k o.grid+d),rfl⟩)

theorem fixed_positive_table (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ OneReference (k.natAbs:ℤ) ∧ PositiveTable (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,← positive_table_iff]
  exact ⟨fun h => ⟨ref_necessary h.1 h.2,h.2⟩,fun h => ⟨ref_sufficient h.1,h.2⟩⟩

end YMCS.Marked.TwoWidths
end

end

-- NewtonPascal
section
/-! Discrete Taylor approximation in the binomial basis with the project's one-link orientation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

def nextDiff (F : ℤ → ℂ) (u : ℤ) := F u - F (u+1)

lemma step_next (F : ℤ → ℂ) (i : ℕ) :
    stepTime (nextDiff F) i = stepTime F (i+1) := by
  induction i with
  | zero => rfl
  | succ i q =>
    funext u
    rw [stepTime,q]
    rfl

def coeffAt (F : ℤ → ℂ) (u : ℤ) (i : ℕ) := (-1:ℂ)^i * stepTime F i u

def approxAt (F : ℤ → ℂ) (u : ℤ) (h m : ℕ) :=
  ∑ i ∈ range h, (m.choose i:ℂ) * coeffAt F u i

lemma coeff_succ (F : ℤ → ℂ) (u : ℤ) (i : ℕ) :
    coeffAt F u (i+1) = -coeffAt (nextDiff F) u i := by
  rw [coeffAt,coeffAt,step_next,pow_succ]
  ring

lemma approx_base (F : ℤ → ℂ) (u : ℤ) (h : ℕ) :
    approxAt F u (h+1) 0 = F u := by
  rw [approxAt,sum_range_succ']
  simp [coeffAt,stepTime,Nat.choose]

lemma pascal (F : ℤ → ℂ) (u : ℤ) (h m : ℕ) :
    approxAt F u (h+1) (m+1) = approxAt F u (h+1) m - approxAt (nextDiff F) u h m := by
  unfold approxAt
  rw [sum_range_succ',sum_range_succ' (fun i => (m.choose i:ℂ)*coeffAt F u i)]
  simp only [Nat.choose_succ_succ,Nat.cast_add,Nat.choose_zero_right,Nat.cast_one,one_mul]
  rw [add_sub_right_comm,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [coeff_succ]
  ring

end YMCS.Marked.Reconstruction
end

end

-- NewtonRemainder
section
/-! A discrete Taylor remainder valid on the lattice, without differentiable interpolation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

lemma local_error (F : ℤ → ℂ) (u : ℤ) (h m : ℕ) :
    F (u+↑(m+1:ℕ)) - approxAt F u (h+1) (m+1) =
    (F (u+m) - approxAt F u (h+1) m) -
    (nextDiff F (u+m) - approxAt (nextDiff F) u h m) := by
  rw [pascal,show nextDiff F (u+m) = F (u+m)-F (u+m+1) from rfl,Nat.cast_succ,← add_assoc]
  abel

theorem remainder_bound (z : ∀ i : ℕ, i ≤ m → ‖stepTime F h (u+i)‖ ≤ K) :
    ‖F (u+m)-approxAt F u h m‖ ≤ (m.choose h:ℝ)*K := by
  induction m generalizing F h with
  | zero =>
    cases h with
    | zero => simpa [approxAt,stepTime] using z 0 le_rfl
    | succ h => simp [approx_base,Nat.choose]
  | succ m ih =>
    cases h with
    | zero => simpa [approxAt,stepTime] using z _ le_rfl
    | succ h =>
      rw [local_error,Nat.choose_succ_succ,Nat.cast_add,add_mul]
      have y := ih (F:=F) (h:=h+1) (fun i q => z i (by omega))
      have a := ih (F:=nextDiff F) (h:=h) (fun i q => by
        rw [step_next]
        exact z i (by omega))
      apply (norm_sub_le _ _).trans
      linarith only [y,a]

end YMCS.Marked.Reconstruction
end

end

-- NewtonGrowth
section
/-! Binomial growth balanced against the exponential series. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

lemma factorial_estimate (h : ℕ) : (h:ℝ)^h / h.factorial ≤ 3^h := by
  apply (Real.pow_div_factorial_le_exp h (Nat.cast_nonneg h) h).trans
  rw [← mul_one (h:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le _ h
  linarith only [Real.exp_one_lt_d9]

lemma choose_estimate {w : ℕ} (b : m ≤ h*w) :
    (m.choose h:ℝ) ≤ (3*w:ℝ)^h := by
  apply (Nat.choose_le_pow_div h m).trans
  calc
    _ ≤ ((h:ℝ)*w)^h / h.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast b) h) (by positivity)
    _ = ((h:ℝ)^h / h.factorial) * w^h := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (factorial_estimate _) (by positivity)

end YMCS.Marked.Reconstruction
end

end

-- NewtonNodes
section
/-! Finite maximum-volume interpolation on integer positions in the binomial basis. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

abbrev Nodes (h M : ℕ) := Fin h → Fin (M+1)

def column (h m : ℕ) (i : Fin h) : ℂ := (m.choose i.val : ℂ)

def basisMatrix (x : Nodes h M) : Matrix (Fin h) (Fin h) ℂ :=
  Matrix.of fun i j => column h (x j).val i

def Optimal (x : Nodes h M) : Prop :=
  ∀ y : Nodes h M, ‖(basisMatrix y).det‖ ≤ ‖(basisMatrix x).det‖

theorem optimal_exists (h M : ℕ) : ∃ x : Nodes h M, Optimal x := by
  obtain ⟨x,_,v⟩ := exists_max_image univ (fun y : Nodes h M => ‖(basisMatrix y).det‖)
    univ_nonempty
  exact ⟨x,fun y => v y (mem_univ _)⟩

def initial (b : h ≤ M+1) : Nodes h M := fun i => ⟨i.val,lt_of_lt_of_le i.isLt b⟩

lemma initial_det (b : h ≤ M+1) : (basisMatrix (initial b)).det = 1 := by
  have p : (basisMatrix (initial b)).BlockTriangular id := by
    intro i j v
    change (j.val.choose i.val:ℂ) = 0
    rw [Nat.choose_eq_zero_of_lt (show j.val < i.val from v),Nat.cast_zero]
  rw [Matrix.det_of_upperTriangular p]
  simp [basisMatrix,column,initial]

theorem optimal_nonsingular {x : Nodes h M} (o : Optimal x) (b : h ≤ M+1) :
    (basisMatrix x).det ≠ 0 := by
  have v := o (initial b)
  rw [initial_det,norm_one] at v
  exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one v)

end YMCS.Marked.Reconstruction
end

end

-- NewtonWeights
section
/-! Column replacement bounds every cardinal weight on the whole discrete interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {x : Nodes h M} {v : Fin (M+1)}

def weight (x : Nodes h M) (v : Fin (M+1)) (i : Fin h) : ℂ :=
  (basisMatrix x).cramer (column h v.val) i / (basisMatrix x).det

lemma replace_column (x : Nodes h M) (v : Fin (M+1)) (i : Fin h) :
    (basisMatrix x).updateCol i (column h v.val) = basisMatrix (Function.update x i v) := by
  ext s t
  rw [Matrix.updateCol_apply]
  by_cases p : t = i <;> simp [p,basisMatrix]

theorem weight_le (o : Optimal x) (b : h ≤ M+1) (v : Fin (M+1)) (i : Fin h) :
    ‖weight x v i‖ ≤ 1 := by
  rw [weight,norm_div,Matrix.cramer_apply,replace_column]
  exact (div_le_one (norm_pos_iff.mpr (optimal_nonsingular o b))).mpr (o _)

theorem reproduces_column (o : Optimal x) (b : h ≤ M+1) (v : Fin (M+1)) (i : Fin h) :
    ∑ j, column h (x j).val i * weight x v j = column h v.val i := by
  have c := congrFun (Matrix.mulVec_cramer (basisMatrix x) (column h v.val)) i
  simp only [Matrix.mulVec,dotProduct,basisMatrix,Matrix.of_apply,Pi.smul_apply,smul_eq_mul] at c
  unfold weight
  simp_rw [← mul_div_assoc,← Finset.sum_div]
  rw [div_eq_iff (optimal_nonsingular o b),mul_comm (column h v.val i)]
  exact c

end YMCS.Marked.Reconstruction
end

end

-- NewtonExact
section
/-! Exact recovery of each binomial polynomial from the chosen values. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {x : Nodes h M} {v : Fin (M+1)}

def readAt (x : Nodes h M) (F : ℤ → ℂ) (u : ℤ) (i : Fin h) := F (u + (x i).val)

def recover (x : Nodes h M) (D : Fin h → ℂ) (v : Fin (M+1)) : ℂ :=
  ∑ j, D j * weight x v j

lemma column_sum (F : ℤ → ℂ) (u : ℤ) (h m : ℕ) :
    approxAt F u h m = ∑ i : Fin h, column h m i * coeffAt F u i.val := by
  rw [approxAt,← Fin.sum_univ_eq_sum_range]
  rfl

theorem polynomial_exact (o : Optimal x) (b : h ≤ M+1) (F : ℤ → ℂ) (u : ℤ)
    (v : Fin (M+1)) :
    recover x (fun j => approxAt F u h (x j).val) v = approxAt F u h v.val := by
  unfold recover
  simp_rw [column_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv => rhs; rw [← reproduces_column o b v i,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

end YMCS.Marked.Reconstruction
end

end

-- NewtonStable
section
/-! Errors in the data and in the discrete Taylor model may be controlled independently. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {x : Nodes h M} {v : Fin (M+1)}

theorem stable (o : Optimal x) (b : h ≤ M+1) (v : Fin (M+1))
    {D E : Fin h → ℂ} (e : ∀ j, ‖D j - E j‖ ≤ ε) :
    ‖recover x D v - recover x E v‖ ≤ h * ε := by
  rw [recover,recover,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin h, ε := by
      apply sum_le_sum
      intro j _
      rw [← sub_mul,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (weight_le o b v j)).trans (e j)
    _ = h * ε := by simp

theorem data_error (o : Optimal x) (b : h ≤ M+1) (v : Fin (M+1))
    {D : Fin h → ℂ} (e : ∀ j, ‖readAt x F u j - D j‖ ≤ ε)
    (a : ∀ i : ℕ, i ≤ M → ‖F (u+i)-approxAt F u h i‖ ≤ K) :
    ‖F (u+v.val) - recover x D v‖ ≤ (h+1:ℝ)*K + h*ε := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (approxAt F u h v.val) _).trans
  rw [← polynomial_exact o b F u v]
  have t := stable o b v (D:=fun j => approxAt F u h (x j).val) (E:=D)
    (ε:=K+ε) (fun j => by
      apply (norm_sub_le_norm_sub_add_norm_sub _ (readAt x F u j) _).trans
      rw [norm_sub_rev _ (readAt x F u j)]
      exact add_le_add (a _ (Nat.le_of_lt_succ (x j).isLt)) (e j))
  rw [polynomial_exact o b F u v] at t ⊢
  linarith only [a v.val (Nat.le_of_lt_succ v.isLt),t]

end YMCS.Marked.Reconstruction
end

end

-- NewtonBalance
section
/-! Optimize the available dyadic step inside fifty interval lengths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

lemma dyadic_room (p : 1 ≤ h) (l : h ≤ M) :
    ∃ j : ℕ, 24*M ≤ h*2^j ∧ reach j h ≤ 49*(M:ℤ) := by
  have z : ∃ j : ℕ, 24*M ≤ h*2^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (24*M) (by decide : (1:ℕ)<2)
    exact ⟨j,hj.le.trans (le_mul_of_one_le_left (by omega) p)⟩
  refine ⟨_,Nat.find_spec z,?_⟩
  have d : h * 2^(Nat.find z) ≤ 48*M := by
    cases w : Nat.find z with
    | zero => rw [pow_zero,mul_one]; omega
    | succ j =>
      have a := Nat.find_min z (show j < Nat.find z by omega)
      rw [pow_succ,← mul_assoc]
      omega
  have g : h*(2^(Nat.find z)+1) ≤ 49*M := by rw [mul_add,mul_one]; omega
  unfold SiteRegularity.reach
  exact_mod_cast g

lemma geometric_choose (e : 24*m ≤ h*2^j) :
    (m.choose h:ℝ) * 2^h ≤ (1/4:ℝ)^h * (2^j)^h := by
  have r : 24*(m:ℝ) ≤ h*2^j := by exact_mod_cast e
  have l : (m:ℝ) ≤ h*((2:ℝ)^j/24) := by linarith
  have a : (m.choose h:ℝ) ≤ (3*(2^j/24):ℝ)^h := by
    apply (Nat.choose_le_pow_div h m).trans
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) l h)
      (Nat.cast_nonneg h.factorial)).trans
    rw [mul_pow,mul_pow,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (factorial_estimate _) (by positivity)
  apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ) ≤ 2^h)).trans
  rw [← mul_pow,← mul_pow]
  exact le_of_eq (congrArg (fun t : ℝ => t^h) (by ring))

end YMCS.Marked.Reconstruction
end

end

-- NewtonScale
section
/-! The absolute approximation cost under the all-orders one-link estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

lemma scaled_remainder (p : 0 < B) (c : 0 ≤ C) (e : 24*M ≤ h*2^j)
    (z : ∀ i : ℕ, i ≤ M → ((2:ℝ)^j)^h * B * ‖stepTime F h (u+i)‖ ≤ 2^h*C)
    (l : m ≤ M) :
    ‖F (u+m)-approxAt F u h m‖ ≤ (1/4:ℝ)^h * C / B := by
  have r : 0 < ((2:ℝ)^j)^h * B := by positivity
  have a := geometric_choose ((Nat.mul_le_mul_left 24 l).trans e)
  apply (remainder_bound (F:=F) (u:=u) (h:=h) (m:=m)
    (fun i v => (le_div_iff₀' r).mpr (z i (v.trans l)))).trans
  rw [← mul_div_assoc,div_le_div_iff₀ r p]
  apply le_trans _ (le_of_eq (show
    ((1/4:ℝ)^h * (2^j)^h) * (C*B) = _ by ring))
  rw [show (m.choose h:ℝ) * (2^h*C) * B = ((m.choose h:ℝ) * 2^h) * (C*B) by ring]
  exact mul_le_mul_of_nonneg_right a (by positivity)

lemma linear_loss (h : ℕ) : (h+1:ℝ) * (1/4:ℝ)^h ≤ (1/2:ℝ)^h := by
  have r : h+1 ≤ 2^h := Nat.lt_two_pow_self
  have s : (h+1:ℝ) ≤ 2^h := by exact_mod_cast r
  apply (mul_le_mul_of_nonneg_right s (by positivity : (0:ℝ) ≤ (1/4:ℝ)^h)).trans
  rw [← mul_pow]
  norm_num

end YMCS.Marked.Reconstruction
end

end

-- NewtonError
section
/-! The data error costs at most h times the per-sample error. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {x : Nodes h M} {v : Fin (M+1)}

theorem recovery_error (o : Optimal x) (l : h ≤ M) (p : 0 < B) (c : 0 ≤ C)
    (a : 24*M ≤ h*2^j)
    (z : ∀ i : ℕ, i ≤ M → ((2:ℝ)^j)^h * B * ‖stepTime F h (u+i)‖ ≤ 2^h*C)
    (v : Fin (M+1)) {D : Fin h → ℂ} (e : ∀ i, ‖readAt x F u i - D i‖ ≤ ε) :
    ‖F (u+v.val) - recover x D v‖ ≤ (1/2:ℝ)^h * C / B + h*ε := by
  apply (data_error o (by omega) v e (fun _ r => scaled_remainder p c a z r)).trans
  apply add_le_add_left
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (linear_loss h) c) p.le

theorem interval_error (o : Optimal x) (hp : 1 ≤ h) (l : h ≤ M) (p : 0 < B) (c : 0 ≤ C)
    (z : ∀ j : ℕ, reach j h ≤ 49*(M:ℤ) →
      ∀ i : ℕ, i ≤ M → ((2:ℝ)^j)^h * B * ‖stepTime F h (u+i)‖ ≤ 2^h*C)
    (v : Fin (M+1)) {D : Fin h → ℂ} (e : ∀ i, ‖readAt x F u i - D i‖ ≤ ε) :
    ‖F (u+v.val) - recover x D v‖ ≤ (1/2:ℝ)^h * C / B + h*ε := by
  obtain ⟨j,a,t⟩ := dyadic_room hp l
  exact recovery_error o l p c a (z j t) v e

end YMCS.Marked.Reconstruction
end

end

-- NewtonSigned
section
/-! Apply discrete maximum-volume interpolation to the signed mixed clover product itself. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {r : ℕ} {p : Fin n → Label} {s : Fin m → Label}
variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {z : Nodes h M}

theorem signed_data (g : stepBound k n m C q) (c : 0 ≤ C)
    (a : (q.sides 2).val = Plane.gap r 0) (p : Fin n → Label) (s : Fin m → Label)
    (i : insideCut r y) (w : roomFor r x u (50*(M:ℤ)))
    (o : Optimal z) (hp : 1 ≤ h) (l : h ≤ M) (v : Fin (M+1))
    {D : Fin h → ℂ} (e : ∀ j, ‖readAt z (response q k p x s y) u j - D j‖ ≤ ε) :
    ‖response q k p x s y (u+v.val) - recover z D v‖ ≤
      (1/2:ℝ)^h * C / q.a^(3*(n+m)) + h*ε := by
  refine interval_error o hp l (pow_pos q.pos _) c ?_ v e
  intro j b t d
  apply g a p x s y i
  intro u' r₁ r₂
  exact w u' (by omega) (by omega)

end YMCS.Marked.Reconstruction
end

end

-- NewtonDepth
section
/-! Use the first dyadic resolution finer than the actual mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {ι : Type*} {H : Filter ι} {V : ι → Mesh 1} {b : ℕ}

lemma depth_exists (q : Mesh 1) : ∃ j : ℕ, (1/2:ℝ)^j ≤ q.a := by
  obtain ⟨j,z⟩ := exists_pow_lt_of_lt_one q.pos (by norm_num : (1/2:ℝ)<1)
  exact ⟨_,z.le⟩

def depth (q : Mesh 1) := Nat.find (depth_exists q)

lemma depth_lower (q : Mesh 1) : (1/2:ℝ)^(depth q) ≤ q.a :=
  Nat.find_spec (depth_exists q)

lemma depth_upper (a : q.a < 1) : q.a < 2*(1/2:ℝ)^(depth q) := by
  cases e : depth q with
  | zero => rw [pow_zero]; linarith
  | succ j =>
    have t : j < Nat.find (depth_exists q) := by change j < depth q; omega
    have d := lt_of_not_ge (Nat.find_min (depth_exists q) t)
    rw [pow_succ]
    linarith

theorem depth_tends (a : Tendsto (fun i => (V i).a) H (𝓝 0)) :
    Tendsto (fun i => depth (V i)) H atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [a.eventually (gt_mem_nhds (by positivity : (0:ℝ)<(1/2:ℝ)^t))] with i u
  by_contra! p
  have y := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) p.le
  exact (not_le_of_gt u) (y.trans (depth_lower (V i)))

end YMCS.Marked.Reconstruction
end

end

-- NewtonCount
section
/-! Logarithmic sample sets occupy vanishing total mesh length. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {ι : Type*} {H : Filter ι} {V : ι → Mesh 1} {b : ℕ}

def countAt (n m b : ℕ) (q : Mesh 1) := depth q * (3*(n+m)+b)

theorem depth_negligible (a : Tendsto (fun i => (V i).a) H (𝓝 0)) :
    Tendsto (fun i => (depth (V i):ℝ)*(V i).a) H (𝓝 0) := by
  have t := (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp (depth_tends a)
  have r := t.mul_const (2:ℝ)
  rw [zero_mul] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
  · exact Eventually.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) (V i).pos.le
  filter_upwards [a.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with i e
  simp only [Function.comp_apply]
  rw [mul_assoc,mul_comm _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (depth_upper e).le (Nat.cast_nonneg _)

theorem count_negligible (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (n m b : ℕ) :
    Tendsto (fun i => (countAt n m b (V i):ℝ)*(V i).a) H (𝓝 0) := by
  have t := (depth_negligible a).mul_const (↑(3*(n+m)+b:ℕ):ℝ)
  rw [zero_mul] at t
  apply t.congr'
  exact Eventually.of_forall fun i => by simp only [countAt,Nat.cast_mul]; ring

end YMCS.Marked.Reconstruction
end

end

-- NewtonBudget
section
/-! Choose the exact count to cancel the short-distance power loss and keep an arbitrary extra power. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {ι : Type*} {H : Filter ι} {V : ι → Mesh 1} {b : ℕ}

theorem enough_sites (a : Tendsto (fun i => (V i).a) H (𝓝 0)) (d : 0 < ρ)
    (n m : ℕ) (r : 1 ≤ b) :
    ∀ᶠ i in H, 1 ≤ countAt n m b (V i) ∧ countAt n m b (V i) ≤ lengthAt (V i) ρ := by
  filter_upwards [(depth_tends a).eventually (eventually_ge_atTop 1),
    (count_negligible a n m b).eventually (gt_mem_nhds d)] with i l v
  constructor
  · exact one_le_mul_of_one_le_of_one_le l (by omega)
  apply Nat.le_floor
  exact (le_div_iff₀ (V i).pos).mpr v.le

theorem budget (q : Mesh 1) (n m b : ℕ) (c : 0 ≤ C) :
    (1/2:ℝ)^(countAt n m b q) * C / q.a^(3*(n+m)) ≤ C * q.a^b := by
  rw [countAt,pow_mul]
  apply (div_le_iff₀ (pow_pos q.pos _)).mpr
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (depth_lower q) (3*(n+m)+b)) c).trans
  rw [pow_add]
  exact le_of_eq (by ring)

end YMCS.Marked.Reconstruction
end

end

-- NewtonUniform
section
/-! Uniform interior estimates with arbitrary power accuracy for simultaneous time translations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {r : ℕ} {p : Fin n → Label} {s : Fin m → Label}
variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {z : Nodes h M}

def Precision (k : ℤ) (n m b h M : ℕ) (C : ℝ) (q : Mesh 1) (z : Nodes h M) : Prop :=
  ∀ {r : ℕ}, (q.sides 2).val = Plane.gap r 0 →
    ∀ (p : Fin n → Label) (x : Fin n → Site q.sides)
      (s : Fin m → Label) (y : Fin m → Site q.sides), insideCut r y →
    ∀ u : ℤ, roomFor r x u (50*(M:ℤ)) →
    ∀ D : Fin h → ℂ, ∀ ε : ℝ, (∀ j, ‖readAt z (response q k p x s y) u j - D j‖ ≤ ε) →
    ∀ v : Fin (M+1), ‖response q k p x s y (u+v.val) - recover z D v‖ ≤ C*q.a^b + h*ε

theorem precision_of_bound {b : ℕ} (g : stepBound k n m C q) (c : 0 ≤ C)
    (l : 1 ≤ countAt n m b q) (d : countAt n m b q ≤ M)
    {z : Nodes (countAt n m b q) M} (o : Optimal z) :
    Precision k n m b (countAt n m b q) M C q z := by
  intro r a p x s y i u w D ε e v
  exact (signed_data g c a p s i w o l d v e).trans (add_le_add_left (budget q n m b c) _)

theorem uniform_recovery (k : ℤ) (hL : L ∈ sizes) (n m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : ℕ, 1 ≤ b → ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ q in approach thermalNode L,
        1 ≤ countAt n m b q ∧ countAt n m b q ≤ lengthAt q ρ ∧
          ∀ z : Nodes (countAt n m b q) (lengthAt q ρ), Optimal z →
            Precision k n m b (countAt n m b q) (lengthAt q ρ) C q z := by
  obtain ⟨C,c,g⟩ := one_link_smoothing k hL n m
  refine ⟨C,c,fun b l ρ d => ?_⟩
  filter_upwards [g,enough_sites (V:=id) (Stress.mesh_axes L).1 d n m l] with q e u
  exact ⟨u.1,u.2,fun _ o => precision_of_bound e c.le u.1 u.2 o⟩

end YMCS.Marked.Reconstruction
end

end

-- NewtonPhysical
section
/-! Replace combinatorial room assumptions by one fixed physical separation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {r : ℕ} {p : Fin n → Label} {s : Fin m → Label}
variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {z : Nodes h M}

open SplitGeometry

lemma span_room (q : Mesh 1) (a : 0 < ρ) :
    50*(lengthAt q ρ:ℤ) ≤ 2*(breadth q (5*ρ):ℤ)+1 := by
  have l := length_max q a.le
  have t : 25*lengthAt q ρ ≤ breadth q (5*ρ) := by
    apply Nat.le_floor
    apply (le_div_iff₀ q.pos).mpr
    push_cast
    linarith
  omega

lemma fixed_room (a : (q.sides 2).val = Plane.gap r 0)
    (d : 0 < ρ) (l : q.a ≤ ρ) (w : ∀ i, 90*ρ < slack q (x i)) :
    roomFor r x 0 (50*(lengthAt q ρ:ℤ)) := by
  refine (folded_room a (ρ:=5*ρ) (by positivity) (by linarith) ?_).weaken (span_room q d)
  intro i
  linarith only [w i]

lemma fixed_inside (a : (q.sides 2).val = Plane.gap r 0)
    (d : 0 < ρ) (l : q.a ≤ ρ) (w : ∀ i, 90*ρ < slack q (x i)) :
    insideCut r x := by
  intro i
  have t := physical_margin a d l (z:=x i) (by linarith only [w i,d])
  unfold LinkRP.margin at *
  constructor <;> omega

end YMCS.Marked.Reconstruction
end

end

-- NewtonPair
section
/-! An explicit seven readings per dyadic level for two-point functions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Reconstruction
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {u t : ℤ} {F G : ℤ → ℂ} {h j m i d M : ℕ} {K B C ρ ε : ℝ}

variable {r : ℕ} {p : Fin n → Label} {s : Fin m → Label}
variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {z : Nodes h M}

open SplitGeometry

def plan (h M : ℕ) : Nodes h M := Classical.choose (optimal_exists h M)

theorem plan_optimal (h M : ℕ) : Optimal (plan h M) :=
  Classical.choose_spec (optimal_exists h M)

def reconstruct (h M : ℕ) (F : ℤ → ℂ) (v : Fin (M+1)) : ℂ :=
  recover (plan h M) (readAt (plan h M) F 0) v

theorem pair_reconstruction (k : ℤ) (hL : L ∈ sizes) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ →
      ∀ᶠ q in approach thermalNode L, ∀ {r : ℕ}, (q.sides 2).val = Plane.gap r 0 →
        ∀ (p : Fin 1 → Label) (x : Fin 1 → Site q.sides)
          (s : Fin 1 → Label) (y : Fin 1 → Site q.sides),
          (∀ i, 90*ρ < slack q (x i)) → (∀ i, 90*ρ < slack q (y i)) →
          ∀ v : Fin (lengthAt q ρ+1),
            ‖response q k p x s y v.val -
              reconstruct (depth q * 7) (lengthAt q ρ) (response q k p x s y) v‖ ≤ C*q.a := by
  obtain ⟨C,c,t⟩ := uniform_recovery k hL 1 1
  refine ⟨C,c,fun ρ d => ?_⟩
  filter_upwards [t 1 le_rfl ρ d, (Stress.mesh_axes L).1.eventually
    (gt_mem_nhds d)] with q e l
  intro r a p x s y w i v
  have z := e.2.2 _ (plan_optimal _ _) a p x s y (fixed_inside a d l.le i) 0
    (fixed_room a d l.le w) (readAt (plan _ (lengthAt q ρ)) (response q k p x s y) 0) 0 (fun _ => by simp) v
  simpa only [pow_one,zero_add,mul_zero,add_zero,reconstruct,countAt] using z

end YMCS.Marked.Reconstruction
end

end

-- CutMomentGram
section
/-! Real Gram realizations for reflection forms, including a singular matrix. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

open scoped MatrixOrder

theorem gram_vectors (M : Matrix ι ι ℝ) (g : M.PosSemidef) :
    ∃ v : ι → EuclideanSpace ℝ ι, ∀ i j, ⟪v i,v j⟫ = M i j := by
  let A := CFC.sqrt M
  have a : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have s : A.conjTranspose * A = M := by
    rw [a.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self M g.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun j => A j i),fun i j => ?_⟩
  have e := congrArg (fun B : Matrix ι ι ℝ => B i j) s
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,star_trivial] at e
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  simpa only [mul_comm] using e

end YMCS.Marked.CutSpectra
end

end

-- CutMomentCompression
section
/-! Compress a symmetric shift relation without inverting its possibly singular Gram matrix. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {F : Type} [AddCommGroup F] [Module ℝ F]

theorem compression (V W : F →ₗ[ℝ] E)
    (sym : ∀ x y, ⟪W x,V y⟫ = ⟪V x,W y⟫)
    (pos : ∀ x, 0 ≤ ⟪W x,V x⟫) :
    ∃ T : V.range →ₗ[ℝ] V.range, T.IsSymmetric ∧ (∀ x, 0 ≤ ⟪T x,x⟫) ∧
      ∀ x y, W x = V y → T (V.rangeRestrict x) = V.rangeRestrict y := by
  obtain ⟨S,e⟩ := LinearMap.exists_rightInverse_of_surjective V.rangeRestrict
    V.range_rangeRestrict
  have s (x : V.range) : V (S x) = x.val :=
    congrArg Subtype.val (LinearMap.congr_fun e x)
  let T : V.range →ₗ[ℝ] V.range :=
    V.range.orthogonalProjectionOnto.toLinearMap.comp (W.comp S)
  have a (x y : V.range) : ⟪T x,y⟫ = ⟪W (S x),y.val⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K:=V.range) y (W (S x))
  have b (x y : V.range) : ⟪x,T y⟫ = ⟪x.val,W (S y)⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (K:=V.range) x (W (S y))
  refine ⟨T,?_,?_,?_⟩
  · intro x y
    rw [a,b,← s y,← s x,sym]
  · intro x
    rw [a,← s x]
    exact pos _
  intro x y p
  apply ext_inner_right ℝ
  intro z
  rw [a]
  change _ = ⟪V y,z.val⟫
  rw [← s z,sym,s,← p,sym]
  rfl

end YMCS.Marked.CutSpectra
end

end

-- CutMomentModes
section
/-! The compressed time translation has only nonnegative modes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {T : E →ₗ[ℝ] E}

lemma modes {d : ℕ} (a : T.IsSymmetric) (p : ∀ x, 0 ≤ ⟪T x,x⟫)
    (l : Module.finrank ℝ E = d) (i : Fin d) : 0 ≤ a.eigenvalues l i := by
  have h := p (a.eigenvectorBasis l i)
  rw [a.apply_eigenvectorBasis, real_inner_smul_left,real_inner_self_eq_norm_sq,
    (a.eigenvectorBasis l).orthonormal.1 i] at h
  simpa using h

omit [FiniteDimensional ℝ E] in
lemma mode_power (a : T.IsSymmetric) (x v : E) (t : ℝ) (e : T v = t • v) (m : ℕ) :
    ⟪(T^m) x,v⟫ = t^m * ⟪x,v⟫ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Module.End.mul_apply,a _ _,e,real_inner_smul_right,ih,pow_succ']
    ring

end YMCS.Marked.CutSpectra
end

end

-- CutMomentExpansion
section
/-! Diagonalize the orbit without presuming distinct eigenvalues or full rank. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {T : E →ₗ[ℝ] E}

theorem orbit_spectrum (a : T.IsSymmetric) (p : ∀ x, 0 ≤ ⟪T x,x⟫) (x : E) :
    ∃ d : ℕ, ∃ w t : Fin d → ℝ, (∀ l, 0 ≤ w l) ∧ (∀ l, 0 ≤ t l) ∧
      ∀ i j : ℕ, ⟪(T^i) x,(T^j) x⟫ = ∑ l, w l * t l^(i+j) := by
  let d := Module.finrank ℝ E
  let b := a.eigenvectorBasis (rfl : Module.finrank ℝ E = d)
  let t := a.eigenvalues (rfl : Module.finrank ℝ E = d)
  refine ⟨d,fun l => ⟪x,b l⟫^2,t,fun l => sq_nonneg _,modes a p rfl,?_⟩
  intro i j
  rw [← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro l _
  have e : T (b l) = t l • b l := a.apply_eigenvectorBasis rfl l
  rw [real_inner_comm _ (b l),mode_power a x _ _ e,mode_power a x _ _ e,pow_add]
  ring

end YMCS.Marked.CutSpectra
end

end

-- CutMomentColumns
section
/-! Translate symmetry and positivity of a finite array to its column maps. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spanMap (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' r x := by simp [smul_sum,mul_smul]

lemma on_column (v : ι → E) (i : ι) : spanMap v (Pi.single i 1) = v i := by
  change ∑ j, (Pi.single i (1:ℝ) : ι → ℝ) j • v j = v i
  simp [Pi.single_apply,ite_smul]

lemma span_product (v w : ι → E) (x y : ι → ℝ) :
    ⟪spanMap v x,spanMap w y⟫ = ∑ i, ∑ j, x i * y j * ⟪v i,w j⟫ := by
  change ⟪∑ i, x i • v i, ∑ j, y j • w j⟫ = _
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

end YMCS.Marked.CutSpectra
end

end

-- CutMomentShift
section
/-! A positive Hankel matrix and its positive first shift produce a compressed shift. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {f : ℕ → ℝ} {v : Fin (n+2) → E}

def moments (f : ℕ → ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => f (i.val+j.val)

def Shifted (f : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ x : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, x i*x j*f (i.val+j.val+1)

def before (v : Fin (n+2) → E) := spanMap fun i : Fin (n+1) => v i.castSucc

def after (v : Fin (n+2) → E) := spanMap fun i : Fin (n+1) => v i.succ

lemma shift_symmetric (g : ∀ i j, ⟪v i,v j⟫ = f (i.val+j.val))
    (x y : Fin (n+1) → ℝ) :
    ⟪after v x,before v y⟫ = ⟪before v x,after v y⟫ := by
  simp only [after,before,span_product,g,Fin.val_succ,Fin.val_castSucc]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show i.val+1+j.val=i.val+(j.val+1) by omega]

lemma shift_positive (g : ∀ i j, ⟪v i,v j⟫ = f (i.val+j.val))
    (a : Shifted f (n+1)) (x : Fin (n+1) → ℝ) :
    0 ≤ ⟪after v x,before v x⟫ := by
  simp only [after,before,span_product,g,Fin.val_succ,Fin.val_castSucc]
  apply (a x).trans_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show i.val+1+j.val=i.val+j.val+1 by omega]

end YMCS.Marked.CutSpectra
end

end

-- CutMomentOrbit
section
/-! The span construction reproduces every prescribed column up to the last retained shift. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {f : ℕ → ℝ} {v : Fin (n+2) → E}

lemma single_time (w : Fin (n+1) → E) (i : Fin (n+1)) :
    spanMap w (Pi.single i 1) = w i := by
  change ∑ j, (Pi.single i (1:ℝ) : Fin (n+1) → ℝ) j • w j = w i
  simp [Pi.single_apply,ite_smul]

def anchor (v : Fin (n+2) → E) (i : Fin (n+1)) : (before v).range :=
  (before v).rangeRestrict (Pi.single i 1)

lemma anchor_coe (v : Fin (n+2) → E) (i : Fin (n+1)) :
    (anchor v i).val = v i.castSucc :=
  single_time (fun j : Fin (n+1) => v j.castSucc) i

lemma follows {T : (before v).range →ₗ[ℝ] (before v).range}
    (e : ∀ x y, after v x = before v y →
      T ((before v).rangeRestrict x) = (before v).rangeRestrict y)
    (i : Fin (n+1)) : (T^i.val) (anchor v 0) = anchor v i := by
  induction i using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [Fin.val_succ,pow_succ',Module.End.mul_apply,← Fin.val_castSucc j,ih]
    apply e
    rw [after,before,single_time,single_time]
    rfl

end YMCS.Marked.CutSpectra
end

end

-- CutMomentFinite
section
/-! Finite Stieltjes representation through order twice the retained span. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped RealInnerProductSpace
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {f : ℕ → ℝ} {v : Fin (n+2) → E}

structure ListSpectrum where
  size : ℕ
  weight : Fin size → ℝ
  mode : Fin size → ℝ
  charge : ∀ i, 0 ≤ weight i
  positive : ∀ i, 0 ≤ mode i

def moment (s : ListSpectrum) (m : ℕ) := ∑ i, s.weight i * s.mode i ^ m

lemma matched_columns [FiniteDimensional ℝ E]
    (g : ∀ i j, ⟪v i,v j⟫ = f (i.val+j.val)) (a : Shifted f (n+1)) :
    ∃ s : ListSpectrum, ∀ i j : Fin (n+1), f (i.val+j.val) = moment s (i.val+j.val) := by
  obtain ⟨T,b,c,e⟩ := compression (before v) (after v) (shift_symmetric g) (shift_positive g a)
  obtain ⟨d,w,t,p,q,h⟩ := orbit_spectrum b c (anchor v 0)
  refine ⟨⟨d,w,t,p,q⟩,fun i j => ?_⟩
  have l := h i.val j.val
  rw [follows e,follows e] at l
  change ⟪(anchor v i).val,(anchor v j).val⟫ = _ at l
  rw [anchor_coe,anchor_coe,g] at l
  exact l

theorem finite_stieltjes (p : (moments f (n+2)).PosSemidef) (a : Shifted f (n+1)) :
    ∃ s : ListSpectrum, ∀ m : ℕ, m ≤ 2*n → f m = moment s m := by
  obtain ⟨v,g⟩ := gram_vectors _ p
  obtain ⟨s,h⟩ := matched_columns (v:=v) g a
  refine ⟨s,fun m r => ?_⟩
  let i : Fin (n+1) := ⟨min m n,by omega⟩
  let j : Fin (n+1) := ⟨m-n,by omega⟩
  have e : i.val+j.val = m := by simp only [i,j]; omega
  exact e ▸ h i j

end YMCS.Marked.CutSpectra
end

end

-- CutMomentReal
section
/-! Real parts of complex positive forms, with the same order of coefficient indices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

lemma positive_real {F : ι → ι → ℂ} (p : formPositive F) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * (F i j).re := by
  have h := (Complex.nonneg_iff.mp (p (fun i => x i))).1
  simpa only [Complex.re_sum,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] using h

lemma matrix_positive {F : ι → ι → ℂ} (p : formPositive F) :
    (Matrix.of fun i j => (F i j).re).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.ext
    intro i j
    simp [Matrix.conjTranspose_apply,adjoint_entry p i j]
  intro x
  apply (positive_real p x).trans_eq
  simp only [dotProduct,Pi.star_apply,star_trivial,Matrix.mulVec,Matrix.of_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

end YMCS.Marked.CutSpectra
end

end

-- CutMomentPanel
section
/-! Site reflection for simultaneous finite linear combinations of insertions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

theorem panel_form (e : (N 2).val = Plane.gap r 0) (h : 0 ≤ β) (k : ℤ) (F G : ι → Field N → ℂ)
    (w : ∀ i, Continuous (F i)) (v : ∀ j, Continuous (G j))
    (q : ∀ i U, F i (fill ((panel e).near U)) = F i U)
    (s : ∀ j U, conj (F j (slide (clockStep N 1) (reflectField U))) = G j U) :
    formPositive (fun i j => expectation β k (fun U => F i U * G j U)) := by
  intro c
  let H (i j : ι) (U : Field N) := c i * conj (c j) * (F i U * G j U)
  have hc (i j) : Continuous (H i j) := continuous_const.mul ((w i).mul (v j))
  have rw₁ (i j) : c i * conj (c j) * expectation β k (fun U => F i U * G j U) =
      expectation β k (H i j) := (factor_out _ _ _ _).symm
  have rw₂ (i) := sum_mean β k (H i) (hc i)
  simp only [rw₁,rw₂]
  rw [sum_mean β k _ (fun i => continuous_finsetSum _ (fun j _ => hc i j))]
  let K := fun U => ∑ i, c i * F i U
  have a : Continuous K := continuous_finsetSum _ fun i _ => continuous_const.mul (w i)
  have b (U) : K (fill ((panel e).near U)) = K U := by simp only [K,q]
  refine (panel_positive e h k a b).trans_eq (congrArg (expectation β k) (funext fun U => ?_))
  unfold K
  rw [Finset.sum_mul]
  simp only [map_sum,map_mul,s,Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold H
  ring

end YMCS.Marked.CutSpectra
end

end

-- CutMomentForms
section
/-! The two cut positions give the unshifted and one-link-shifted positive arrays. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

theorem walk_gram (p : 0 ≤ β) (k : ℤ) (h : Walk e A u w)
    (t : ι → ℤ) (l : ∀ i, u-w ≤ t i) (b : ∀ i, t i ≤ u+w) :
    formPositive (fun i j => A.entry β k (t i) (t j)) :=
  link_form (r:=r+1) e p k (fun i => A.front (t i)) (fun i => A.back (t i))
    (fun _ => A.cf _) (fun _ => A.cb _) (fun i => (h.link _ (l i) (b i)).early)
      (fun i => (h.link _ (l i) (b i)).image)

theorem walk_shift (p : 0 ≤ β) (k : ℤ) (h : Walk e A u w)
    (t : ι → ℤ) (l : ∀ i, u-w ≤ t i) (b : ∀ i, t i+1 ≤ u+w) :
    formPositive (fun i j => A.entry β k (t i) (t j+1)) := by
  refine panel_form e p k (fun i => A.front (t i)) (fun i => A.back (t i+1))
    (fun _ => A.cf _) (fun _ => A.cb _)
      (fun i => h.site _ (l i) (by have := b i; omega)) ?_
  intro i U
  rw [h.shift]
  exact (h.link _ (by have := l i; omega) (b i)).image U

end YMCS.Marked.CutSpectra
end

end

-- CutMomentStrip
section
/-! A Hankel strip on either side of a common starting time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

def lineValue (A : Line N) (β : ℝ) (k : ℤ) (l : ℤ) (m : ℕ) :=
  A.entry β k (l+m) l

lemma sum_index (a : Hankel A β k) (l : ℤ) (i j : ℕ) :
    A.entry β k (l+i) (l+j) = lineValue A β k l (i+j) := by
  rw [a _ _ (j:ℤ),lineValue,Nat.cast_add,add_sub_cancel_right,add_assoc]

theorem strip_gram (p : 0 ≤ β) (a : Hankel A β k) (h : Walk e A u w)
    (b : u-w ≤ l) (c : l+n+1 ≤ u+w) :
    formPositive (fun i j : Fin (n+2) => lineValue A β k l (i.val+j.val)) := by
  simp_rw [← sum_index a l]
  exact walk_gram p k h (fun i : Fin (n+2) => l+i.val) (by intro i; omega) (by intro i; omega)

theorem strip_shifted (p : 0 ≤ β) (a : Hankel A β k) (h : Walk e A u w)
    (b : u-w ≤ l) (c : l+n+1 ≤ u+w) :
    Shifted (fun m => (lineValue A β k l m).re) (n+1) := by
  have f := walk_shift p k h (fun i : Fin (n+1) => l+i.val)
    (by intro i; omega) (by intro i; omega)
  intro x
  apply (positive_real f x).trans_eq
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [show l+j.val+1=l+↑(j.val+1:ℕ) by omega,sum_index a,← add_assoc]

end YMCS.Marked.CutSpectra
end

end

-- CutMomentRepresentation
section
/-! A common nonnegative spectral list reproduces the full complex diagonal strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

theorem strip_real (p : 0 ≤ β) (a : Hankel A β k) (h : Walk e A u w)
    (b : u-w ≤ l) (c : l+n+1 ≤ u+w) (y : m ≤ 2*n) :
    ((lineValue A β k l m).re : ℂ) = lineValue A β k l m := by
  let i : Fin (n+2) := ⟨min m n,by omega⟩
  let j : Fin (n+2) := ⟨m-n,by omega⟩
  have t := adjoint_entry (strip_gram p a h b c) i j
  have s : i.val+j.val=m := by simp only [i,j]; omega
  apply Complex.conj_eq_iff_re.mp
  rw [add_comm j.val i.val,s] at t
  exact t.symm

theorem strip_spectrum (p : 0 ≤ β) (a : Hankel A β k) (h : Walk e A u w)
    (b : u-w ≤ l) (c : l+n+1 ≤ u+w) :
    ∃ s : ListSpectrum, ∀ m : ℕ, m ≤ 2*n → lineValue A β k l m = (moment s m:ℂ) := by
  have t := matrix_positive (strip_gram p a h b c)
  obtain ⟨s,g⟩ := finite_stieltjes (f:=fun m => (lineValue A β k l m).re) (n:=n)
    t (strip_shifted p a h b c)
  refine ⟨s,fun m d => ?_⟩
  rw [← g m d]
  exact (strip_real p a h b c d).symm

end YMCS.Marked.CutSpectra
end

end

-- CutMomentClover
section
/-! Exact positive moments of the signed reflected clover word at every arity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

lemma to_response (k : ℤ) (p : Fin n → Label) (x : Fin n → Site q.sides)
    (s : Fin m → Label) (y : Fin m → Site q.sides) (l t : ℤ) :
    bil (beta 1 q.a) k ((trajectory q.a (beta 1 q.a) k p x).front (l+t))
      ((trajectory q.a (beta 1 q.a) k s y).back l) = response q k p x s y (2*l+t) := by
  change crossed q.a (beta 1 q.a) k p (later x (l+t)) s (later y l) = _
  have v : later y 0 = y := by funext i; simp [Shell.later,clock_zero]
  rw [cross_move _ _ _ _ _ _ _ _ _ l,sub_self,v,show l+t+l=2*l+t by omega]
  rfl

theorem clover_spectrum (k : ℤ) (p : Fin n → Label)
    (e : (q.sides 2).val = Plane.gap r 0) (h : roomFor r x u w)
    (b : u-w ≤ l) (c : l+d+1 ≤ u+w) :
    ∃ s : ListSpectrum, ∀ j : ℕ, j ≤ 2*d → response q k p x p x (2*l+j) = (moment s j:ℂ) := by
  obtain ⟨s,g⟩ := strip_spectrum (beta_pos q).le
    (trajectory_hankel q.a (beta 1 q.a) k p x) (walking e _ _ _ _ h) b c
  refine ⟨s,fun j y => ?_⟩
  rw [← to_response]
  exact g j y

end YMCS.Marked.CutSpectra
end

end

-- CutMomentMix
section
/-! Preservation of both cut supports under complex superposition. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

def combine (A B : Line N) (z : ℂ) : Line N where
  front i U := A.front i U - z * B.front i U
  back i U := A.back i U - conj z * B.back i U
  cf i := (A.cf i).sub (continuous_const.mul (B.cf i))
  cb i := (A.cb i).sub (continuous_const.mul (B.cb i))

lemma walking_mix (h : Walk e A u w) (g : Walk e B u w) (z : ℂ) :
    Walk e (combine A B z) u w := by
  constructor
  · intro i a b
    refine ⟨(combine A B z).cf i,(combine A B z).cb i,?_,?_⟩
    · intro U
      simp only [combine,(h.link _ a b).early,(g.link _ a b).early]
    · intro U
      simp only [combine,map_sub,map_mul,(h.link _ a b).image,(g.link _ a b).image]
  · intro i a b U
    simp only [combine,h.site _ a b,g.site _ a b]
  · intro i U
    simp only [combine,h.shift,g.shift]

lemma bil_scale_left (β : ℝ) (k : ℤ) (z : ℂ) (F G : Field N → ℂ) :
    bil β k (fun U => z*F U) G = z * bil β k F G := by
  simp only [bil,mul_assoc,factor_out]

lemma bil_scale_right (β : ℝ) (k : ℤ) (z : ℂ) (F G : Field N → ℂ) :
    bil β k F (fun U => z*G U) = z * bil β k F G := by
  unfold bil
  simp_rw [mul_left_comm (F _) z,factor_out]

end YMCS.Marked.CutSpectra
end

end

-- CutMomentExpansionMix
section
/-! Track both complex phases under reflection and retain the mixed terms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

def between (A B : Line N) (β : ℝ) (k : ℤ) (i j : ℤ) :=
  bil β k (A.front i) (B.back j)

def combinedEntry (D X Y E z : ℂ) := D - conj z * X - z * (Y - conj z * E)

lemma expanded (A B : Line N) (β : ℝ) (k : ℤ) (i j : ℤ) (z : ℂ) :
    (combine A B z).entry β k i j =
      combinedEntry (A.entry β k i j) (between A B β k i j)
        (between B A β k i j) (B.entry β k i j) z := by
  have f : Continuous (fun U => z*B.front i U) := continuous_const.mul (B.cf _)
  have g : Continuous (fun U => conj z*B.back j U) := continuous_const.mul (B.cb _)
  have t : Continuous (fun U => A.back j U - conj z * B.back j U) := (A.cb j).sub g
  unfold Line.entry between combinedEntry
  simp only [combine]
  rw [bil_sub_left β k (A.cf i) f t,bil_scale_left,
    bil_sub_right β k (A.cf _) (A.cb _) g,bil_sub_right β k (B.cf _) (A.cb _) g,
    bil_scale_right,bil_scale_right]

def aligned (A B : Line N) (β : ℝ) (k : ℤ) :=
  ∀ i j l : ℤ, between A B β k i j = between A B β k (i+l) (j-l)

lemma hankel_mix (a : Hankel A β k) (b : Hankel B β k)
    (c : aligned A B β k) (d : aligned B A β k) (z : ℂ) : Hankel (combine A B z) β k := by
  intro i j l
  rw [expanded,expanded,a i j l,b i j l,c i j l,d i j l]

end YMCS.Marked.CutSpectra
end

end

-- CutMomentPolar
section
/-! The real positive lists give both components of a complex mixed moment. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

def readSpectrum (s : ℂ → ListSpectrum) (m : ℕ) :=
  BoxSquare.reconstruct (fun z => (moment (s (-z)) m:ℂ))

lemma polar_entry (D X Y E : ℂ) :
    BoxSquare.reconstruct (fun z => combinedEntry D X Y E (-z)) = X := by
  simp only [BoxSquare.reconstruct,combinedEntry,map_neg,map_one,Complex.conj_I]
  linear_combination (-X/2+Y/2)*Complex.I_sq

lemma pair_totals (D X Y E : ℂ) :
    (combinedEntry D X Y E 1 + combinedEntry D X Y E (-1)) +
      (combinedEntry D X Y E Complex.I + combinedEntry D X Y E (-Complex.I)) = 4*(D+E) := by
  simp only [combinedEntry,map_neg,map_one,Complex.conj_I]
  linear_combination -2*E*Complex.I_sq

def totalAt (s : ℂ → ListSpectrum) (m : ℕ) : ℝ :=
  ((moment (s 1) m + moment (s (-1)) m) +
    (moment (s Complex.I) m + moment (s (-Complex.I)) m))/4

end YMCS.Marked.CutSpectra
end

end

-- CutMomentTotals
section
/-! A majorant for the four positive lists is the sum of two diagonal entries. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

def Decomposes (s : ℂ → ListSpectrum) (m : ℕ) (D X Y E : ℂ) :=
  ∀ z : ℂ, combinedEntry D X Y E z = (moment (s z) m:ℂ)

lemma polar_recovers {s : ℂ → ListSpectrum} {D X Y E : ℂ}
    (h : Decomposes s m D X Y E) : readSpectrum s m = X := by
  unfold readSpectrum
  unfold Decomposes at h
  simp_rw [← h]
  exact polar_entry _ _ _ _

lemma total_recovers {s : ℂ → ListSpectrum} {D X Y E : ℂ}
    (h : Decomposes s m D X Y E) : totalAt s m = D.re + E.re := by
  have v := pair_totals D X Y E
  unfold Decomposes at h
  simp_rw [h] at v
  have a := congrArg Complex.re v
  simp [Complex.mul_re] at a
  unfold totalAt
  linarith

end YMCS.Marked.CutSpectra
end

end

-- CutMomentCross
section
/-! Simultaneous positive representations for all polarized clover trajectories. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

lemma paths_aligned (a β : ℝ) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site N)
    (s : Fin m → Label) (y : Fin m → Site N) :
    aligned (trajectory a β k p x) (trajectory a β k s y) β k :=
  fun i j l => cross_move a β k p x s y i j l

lemma mixed_at (k : ℤ) (p : Fin n → Label) (x : Fin n → Site q.sides)
    (s : Fin m → Label) (y : Fin m → Site q.sides) (l : ℤ) (j : ℕ) (z : ℂ) :
    lineValue (combine (trajectory q.a (beta 1 q.a) k p x)
      (trajectory q.a (beta 1 q.a) k s y) z) (beta 1 q.a) k l j =
      combinedEntry (response q k p x p x (2*l+j)) (response q k p x s y (2*l+j))
        (response q k s y p x (2*l+j)) (response q k s y s y (2*l+j)) z := by
  unfold lineValue
  rw [expanded]
  unfold between Line.entry
  simp only [to_response]

theorem simultaneous (k : ℤ) (p : Fin n → Label) (s : Fin m → Label)
    (e : (q.sides 2).val = Plane.gap r 0) (h : roomFor r x u w) (g : roomFor r y u w)
    (b : u-w ≤ l) (c : l+d+1 ≤ u+w) :
    ∃ f : ℂ → ListSpectrum, ∀ j : ℕ, j ≤ 2*d →
      Decomposes f j (response q k p x p x (2*l+j)) (response q k p x s y (2*l+j))
        (response q k s y p x (2*l+j)) (response q k s y s y (2*l+j)) := by
  have v (z : ℂ) := strip_spectrum (beta_pos q).le
    (hankel_mix (trajectory_hankel q.a (beta 1 q.a) k p x)
      (trajectory_hankel q.a (beta 1 q.a) k s y)
      (paths_aligned _ _ _ _ _ _ _) (paths_aligned _ _ _ _ _ _ _) z)
    (walking_mix (walking e _ _ _ _ h) (walking e _ _ _ _ g) z) b c
  choose f t using v
  refine ⟨f,fun j a z => ?_⟩
  rw [← mixed_at]
  exact t z j a

end YMCS.Marked.CutSpectra
end

end

-- CutMomentResult
section
/-! The same four lists simultaneously control all mixed entries and the sum of diagonal entries. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CutSpectra
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


open scoped ComplexOrder
variable {r d m : ℕ} {e : (N 2).val = Plane.gap r 0} {a β : ℝ}
variable {u l w : ℤ} {A : Line N} {ι : Type} [Fintype ι]

variable {x : Fin n → Site q.sides} {y : Fin m → Site q.sides}
variable {B : Line N} {z : ℂ}

lemma moment_nonneg (s : ListSpectrum) (j : ℕ) : 0 ≤ moment s j :=
  sum_nonneg fun i _ => mul_nonneg (s.charge i) (pow_nonneg (s.positive i) _)

theorem mixed_spectrum (k : ℤ) (p : Fin n → Label) (s : Fin m → Label)
    (e : (q.sides 2).val = Plane.gap r 0) (h : roomFor r x u w) (g : roomFor r y u w)
    (b : u-w ≤ l) (c : l+d+1 ≤ u+w) :
    ∃ f : ℂ → ListSpectrum, ∀ j : ℕ, j ≤ 2*d →
      readSpectrum f j = response q k p x s y (2*l+j) ∧
      totalAt f j = (response q k p x p x (2*l+j)).re + (response q k s y s y (2*l+j)).re := by
  obtain ⟨f,t⟩ := simultaneous k p s e h g b c
  exact ⟨f,fun j v => ⟨polar_recovers (t j v),total_recovers (t j v)⟩⟩

end YMCS.Marked.CutSpectra
end

end

-- HolomorphicAtom
section
/-! Remove a possible zero node and extend each remaining power to an entire exponential. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

def atom (x : ℝ) (z : ℂ) : ℂ :=
  if 0 < x then Complex.exp (z * (Real.log x:ℂ)) else 0

lemma atom_holomorphic (x : ℝ) : Differentiable ℂ (atom x) := by
  unfold atom
  by_cases p : 0 < x
  · simp only [if_pos p]
    exact (differentiable_id.mul_const _).cexp
  simp only [if_neg p]
  exact differentiable_const _

lemma exp_nat (p : 0 < x) (m : ℕ) :
    Complex.exp ((m:ℂ) * (Real.log x:ℂ)) = (x:ℂ)^m := by
  rw [Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log p]

lemma atom_nat (p : 0 ≤ x) (v : 0 < m) : atom x m = (x:ℂ)^m := by
  rcases p.eq_or_lt with q|q
  · subst x
    simp [atom,zero_pow v.ne']
  rw [atom,if_pos q,exp_nat q]

lemma atom_norm (p : 0 < x) (z : ℂ) : ‖atom x z‖ = Real.exp (z.re * Real.log x) := by
  simp [atom,p,Complex.norm_exp]

end YMCS.Marked.Strip
end

end

-- HolomorphicBound
section
/-! On a vertical strip each atom is controlled by its two endpoint values. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

lemma atom_bound (p : 0 ≤ x) (l : 0 ≤ z.re) (r : z.re ≤ m) :
    ‖atom x z‖ ≤ 1 + x^m := by
  rcases p.eq_or_lt with q|q
  · subst x
    simp only [atom,lt_self_iff_false,if_false,norm_zero]
    positivity
  rw [atom_norm q]
  by_cases y : 0 ≤ Real.log x
  · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right r y)).trans
    rw [Real.exp_nat_mul,Real.exp_log q]
  apply le_trans _ (le_add_of_nonneg_right (pow_nonneg q.le _))
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos l (le_of_not_ge y))

def series (s : ListSpectrum) (z : ℂ) := ∑ i, (s.weight i:ℂ) * atom (s.mode i) z

theorem series_bound (s : ListSpectrum) (l : 0 ≤ z.re) (r : z.re ≤ m) :
    ‖series s z‖ ≤ moment s 0 + moment s m := by
  unfold series CutSpectra.moment
  rw [← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (s.charge _),← mul_add,pow_zero]
  exact mul_le_mul_of_nonneg_left (atom_bound (s.positive _) l r) (s.charge _)

end YMCS.Marked.Strip
end

end

-- HolomorphicEntire
section
/-! Entire functions agreeing at every strictly positive integer time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

theorem series_entire (s : ListSpectrum) : Differentiable ℂ (series s) := by
  unfold series
  exact Differentiable.fun_sum fun i _ => (atom_holomorphic _).const_mul _

lemma series_nat (s : ListSpectrum) (p : 0 < m) : series s m = (moment s m:ℂ) := by
  unfold series CutSpectra.moment
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [atom_nat (s.positive _) p,Complex.ofReal_mul,Complex.ofReal_pow]

def polarized (f : ℂ → ListSpectrum) (z : ℂ) :=
  BoxSquare.reconstruct (fun t => series (f (-t)) z)

theorem polarized_entire (f : ℂ → ListSpectrum) : Differentiable ℂ (polarized f) := by
  unfold polarized BoxSquare.reconstruct
  exact (((series_entire _).sub (series_entire _)).add
    (((series_entire _).sub (series_entire _)).const_mul _)).div_const _

lemma polarized_nat (f : ℂ → ListSpectrum) (p : 0 < m) :
    polarized f m = readSpectrum f m := by
  simp only [polarized,readSpectrum,series_nat _ p]

end YMCS.Marked.Strip
end

end

-- HolomorphicStrip
section
/-! The mixed extension is bounded on the full unbounded strip by two diagonal endpoint totals. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

lemma norm_polarization (g : ℂ → ℂ) :
    ‖BoxSquare.reconstruct g‖ ≤
      ((‖g 1‖ + ‖g (-1)‖) + (‖g Complex.I‖ + ‖g (-Complex.I)‖))/4 := by
  rw [BoxSquare.reconstruct,norm_div,show ‖(4:ℂ)‖=4 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)

theorem strip_bound (f : ℂ → ListSpectrum) (l : 0 ≤ z.re) (r : z.re ≤ m) :
    ‖polarized f z‖ ≤ totalAt f 0 + totalAt f m := by
  unfold polarized totalAt
  apply (norm_polarization _).trans
  simp only [neg_neg]
  linarith only [series_bound (f 1) l r, series_bound (f (-1)) l r,
    series_bound (f Complex.I) l r, series_bound (f (-Complex.I)) l r]

end YMCS.Marked.Strip
end

end

-- HolomorphicEdges
section
/-! Identify signed diagonal responses with the endpoint reflection norms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

lemma center_norm (q : Mesh 1) (k : ℤ) (p : Fin n → Label) (x : Fin n → Site q.sides)
    (i : ℤ) :
    (response q k p x p x (2*i)).re =
      (trajectory q.a (beta 1 q.a) k p x).sq (beta 1 q.a) k i := by
  have s := to_response k p x p x i 0
  rw [add_zero,add_zero] at s
  exact congrArg Complex.re s.symm

def diagAt (T : Twin n m) (i : ℤ) :=
  (T.first.sq (beta 1 T.q.a) T.k i) + (T.second.sq (beta 1 T.q.a) T.k i)

lemma diag_limit (h : T.sidesFit ρ) (g : T.four ρ C)
    (l : -(breadth T.q ρ:ℤ) ≤ i) (r : i ≤ (breadth T.q ρ:ℤ)) :
    diagAt T i ≤ 2*C := by
  obtain ⟨r',e,v,w⟩ := h
  have a := (controlled_boxes (walking e _ _ _ T.p v) g.1 le_rfl).ceiling
    (trajectory_hankel _ _ _ T.p T.x) (beta_pos T.q).le i (by omega) (by omega)
  have b := (controlled_boxes (walking e _ _ _ T.s w) g.2 le_rfl).ceiling
    (trajectory_hankel _ _ _ T.s T.y) (beta_pos T.q).le i (by omega) (by omega)
  rw [diagAt,two_mul]
  exact add_le_add a b

lemma translate (T : Twin n m) (i : ℤ) :
    response T.q T.k T.p T.x T.s T.y i = T.corr i 0 := by
  have v : Shell.later T.y 0 = T.y := by funext j; simp [Shell.later,clock_zero]
  rw [Twin.corr,v]
  rfl

end YMCS.Marked.Strip
end

end

-- HolomorphicFrame
section
/-! A centered lattice interval with endpoint costs from the two side boxes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

theorem frame (h : T.sidesFit ρ) (g : T.four ρ C) (e : d = breadth T.q ρ) :
    ∃ f : ℂ → ListSpectrum, totalAt f 0 + totalAt f (4*d) ≤ 4*C ∧
      ∀ j : ℕ, j ≤ 4*d → readSpectrum f j = T.corr (-2*(d:ℤ)+j) 0 := by
  have l := diag_limit h g (i:=-(d:ℤ)) (by omega) (by omega)
  have r := diag_limit h g (i:=(d:ℤ)) (by omega) (by omega)
  obtain ⟨r',a,u,v⟩ := h
  obtain ⟨f,t⟩ := mixed_spectrum (l:=-(d:ℤ)) (d:=2*d)
    T.k T.p T.s a u v (by omega) (by omega)
  refine ⟨f,?_,?_⟩
  · have p := (t 0 (by omega)).2
    have q := (t (4*d) (by omega)).2
    rw [Nat.cast_zero,add_zero,center_norm,center_norm] at p
    rw [show 2*(-(d:ℤ))+↑(4*d:ℕ)=2*d by omega,center_norm,center_norm] at q
    change totalAt f 0 = diagAt T (-(d:ℤ)) at p
    change totalAt f (4*d) = diagAt T d at q
    linarith
  intro j b
  rw [(t j (by omega)).1,translate,neg_mul,mul_neg]

end YMCS.Marked.Strip
end

end

-- HolomorphicRescale
section
/-! Convert physical complex time to a centered lattice time coordinate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

def index (a : ℝ) (d : ℕ) (z : ℂ) := z/(a:ℂ)+2*(d:ℂ)

lemma index_real (a : ℝ) (d : ℕ) (z : ℂ) :
    (index a d z).re = z.re/a + 2*(d:ℝ) := by
  rw [index,Complex.add_re,Complex.div_ofReal_re]
  simp

lemma index_range (p : 0 < a) (b : 4*ρ ≤ d*a) (v : |z.re| ≤ 8*ρ) :
    0 ≤ (index a d z).re ∧ (index a d z).re ≤ ↑(4*d:ℕ) := by
  rw [index_real]
  push_cast
  obtain ⟨l,r⟩ := abs_le.mp v
  constructor
  · have g : -(2*(d:ℝ)) ≤ z.re/a := (le_div_iff₀ p).mpr (by linarith)
    linarith
  have g : z.re/a ≤ 2*(d:ℝ) := (div_le_iff₀ p).mpr (by linarith)
  linarith

lemma tick_range (p : 0 < a) (b : 4*ρ ≤ d*a) (v : |(i:ℝ)*a| < 8*ρ) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 4*d ∧ -2*(d:ℤ)+j=i ∧ index a d (↑((i:ℝ)*a)) = j := by
  obtain ⟨l,r⟩ := abs_lt.mp v
  have x : -(2*(d:ℝ)) < (i:ℝ) := lt_of_mul_lt_mul_right (by linarith : -(2*(d:ℝ))*a < i*a) p.le
  have y : (i:ℝ) < 2*(d:ℝ) := lt_of_mul_lt_mul_right (by linarith : (i:ℝ)*a < 2*d*a) p.le
  have l' : -(2*(d:ℤ)) < i := by exact_mod_cast x
  have r' : i < 2*(d:ℤ) := by exact_mod_cast y
  let j := (i+2*(d:ℤ)).toNat
  refine ⟨j,by omega,by omega,by omega,?_⟩
  rw [index,Complex.ofReal_mul,Complex.ofReal_intCast,mul_div_cancel_right₀ _ (by exact_mod_cast p.ne')]
  exact_mod_cast (show i+2*(d:ℤ)=j by omega)

end YMCS.Marked.Strip
end

end

-- HolomorphicExtension
section
/-! An entire interpolation of the actual signed correlations on an open physical time strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

def band (ρ : ℝ) : Set ℂ := {z | |z.re| < 8*ρ}

lemma band_open (ρ : ℝ) : IsOpen (band ρ) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

structure Extension (T : Twin n m) (ρ C : ℝ) (G : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ G
  bounded : ∀ z ∈ band ρ, ‖G z‖ ≤ C
  sample : ∀ i : ℤ, |(i:ℝ)*T.q.a| < 8*ρ → G (↑((i:ℝ)*T.q.a)) = T.corr i 0

theorem extends_four (h : T.sidesFit ρ) (g : T.four ρ C) (a : T.q.a ≤ ρ) :
    ∃ G, Extension T ρ (4*C) G := by
  let d := breadth T.q ρ
  obtain ⟨f,b,r⟩ := frame h g (rfl : d = _)
  refine ⟨fun z => polarized f (index T.q.a d z),?_,?_,?_⟩
  · exact (polarized_entire f).comp (show Differentiable ℂ (index T.q.a d) from
      (differentiable_id.div_const _).add_const _)
  · intro z s
    obtain ⟨l,u⟩ := index_range T.q.pos (breadth_min a)
      (show |z.re| < 8*ρ from s).le
    exact (strip_bound f l u).trans b
  intro i y
  obtain ⟨j,l,u,e,t⟩ := tick_range T.q.pos (breadth_min a) y
  rw [t,polarized_nat f l,r _ u,e]

theorem extends_broad (h : T.sidesFit ρ) (g : T.broadSum ρ ≤ C) (a : T.q.a ≤ ρ) :
    ∃ G, Extension T ρ (64*C) G := by
  rw [show 64*C=4*(16*C) by ring]
  exact extends_four h (Twin.reduce h g) a

end YMCS.Marked.Strip
end

end

-- HolomorphicSchwarz
section
/-! Uniform Lipschitz control from the Schwarz lemma on every interior ball. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

structure BoundedOn (U : Set ℂ) (C : ℝ) (g : ℂ → ℂ) : Prop where
  regular : DifferentiableOn ℂ g U
  bound : ∀ z ∈ U, ‖g z‖ ≤ C

lemma local_bound (a : BoundedOn U C G) (p : 0 < r) (h : ball z r ⊆ U)
    (y : w ∈ ball z r) : dist (G w) (G z) ≤ 2*C/r * dist w z := by
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (a.regular.mono h) _ y
  intro t v
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a.bound t (h v))
    (a.bound z (h (mem_ball_self p))))

lemma ultralimit {W : Ultrafilter ι} {v : ι → ℂ} (b : ∀ᶠ i in (W:Filter ι), ‖v i‖ ≤ C) :
    ∃ x : ℂ, ‖x‖ ≤ C ∧ Tendsto v (W:Filter ι) (𝓝 x) := by
  have t : closedBall (0:ℂ) C ∈ W.map v := by
    change ∀ᶠ i in (W:Filter ι), v i ∈ closedBall (0:ℂ) C
    simpa only [mem_closedBall,dist_zero_right] using b
  obtain ⟨x,h,p⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' _ t
  exact ⟨x,by simpa using h,p⟩

end YMCS.Marked.Strip
end

end

-- HolomorphicCompact
section
/-! Local uniform convergence along each pointwise convergent subfilter. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

theorem local_uniform [H.NeBot] (o : IsOpen U)
    (a : ∀ᶠ i in H, BoundedOn U C (F i))
    (t : ∀ z ∈ U, Tendsto (fun i => F i z) H (𝓝 (G z))) :
    TendstoLocallyUniformlyOn F G H U := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε p z l
  obtain ⟨r,h,v⟩ := Metric.isOpen_iff.mp o z l
  have c : Tendsto (fun w => 2*C/r * dist w z) (𝓝 z) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun w : ℂ => w) (𝓝 z) (𝓝 z)).dist
      (tendsto_const_nhds (x:=z))).const_mul (2*C/r)
  have d : 0 < ε/3 := by positivity
  refine ⟨ball z r ∩ {w | 2*C/r * dist w z < ε/3},mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds _ h) (c (gt_mem_nhds d))),?_⟩
  filter_upwards [a,Metric.tendsto_nhds.mp (t z l) _ d] with i q g
  intro w y
  have j := (local_bound q h v y.1).trans_lt y.2
  have k := (le_of_tendsto ((t w (v y.1)).dist (t z l))
    (a.mono fun _ b => local_bound b h v y.1)).trans_lt y.2
  have r₁ := dist_triangle (G w) (G z) (F i w)
  have r₂ := dist_triangle (F i w) (F i z) (G z)
  rw [dist_comm (G z) (F i w)] at r₁
  linarith

end YMCS.Marked.Strip
end

end

-- HolomorphicNormal
section
/-! A bounded family on the strip has holomorphic limits along ultrafilters. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

structure Cluster (H : Filter ι) (F : ι → ℂ → ℂ) (U : Set ℂ) (C : ℝ) (G : ℂ → ℂ) : Prop where
  regular : BoundedOn U C G
  uniform : TendstoLocallyUniformlyOn F G H U
  point : ∀ z ∈ U, Tendsto (fun i => F i z) H (𝓝 (G z))

theorem normal_family {W : Ultrafilter ι} (o : IsOpen U)
    (a : ∀ᶠ i in (W:Filter ι), BoundedOn U C (F i)) :
    ∃ G, Cluster (W:Filter ι) F U C G := by
  have e (z : ℂ) : ∃ x : ℂ, z ∈ U → ‖x‖ ≤ C ∧
      Tendsto (fun i => F i z) (W:Filter ι) (𝓝 x) := by
    by_cases h : z ∈ U
    · obtain ⟨x,v⟩ := ultralimit (a.mono fun i l => l.bound z h)
      exact ⟨x,fun _ => v⟩
    exact ⟨0,fun v => False.elim (h v)⟩
  choose G g using e
  have t (z : ℂ) (l : z ∈ U) := (g z l).2
  have h := local_uniform o a t
  exact ⟨G,⟨h.differentiableOn (a.mono fun _ l => l.regular) o,fun z l => (g z l).1⟩,h,t⟩

end YMCS.Marked.Strip
end

end

-- HolomorphicMoving
section
/-! Local uniform convergence also covers moving arguments and derivative readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

theorem moving {v : ι → ℂ} (o : IsOpen U) (a : TendstoLocallyUniformlyOn F G H U)
    (b : ContinuousOn G U) (h : z ∈ U) (w : Tendsto v H (𝓝 z)) :
    Tendsto (fun i => F i (v i)) H (𝓝 (G z)) := by
  have p := (o.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp a) z h
  have t : Tendsto (fun i => (i,v i)) H (H ×ˢ 𝓝 z) := tendsto_id.prodMk w
  exact ((b.continuousAt (o.mem_nhds h)).tendsto.comp w).congr_uniformity (p.comp t)

theorem all_derivatives (o : IsOpen U) (h : Cluster H F U C G)
    (p : ∀ᶠ i in H, DifferentiableOn ℂ (F i) U) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv m (F i)) (iteratedDeriv m G) H U ∧
    DifferentiableOn ℂ (iteratedDeriv m G) U ∧
    ∀ᶠ i in H, DifferentiableOn ℂ (iteratedDeriv m (F i)) U := by
  induction m with
  | zero => simpa using And.intro h.uniform (And.intro h.regular.regular p)
  | succ m ih =>
    simp only [iteratedDeriv_succ]
    exact ⟨ih.1.deriv ih.2.2 o,ih.2.1.deriv o,ih.2.2.mono fun _ a => a.deriv o⟩

end YMCS.Marked.Strip
end

end

-- HolomorphicTranslation
section
/-! Continuous complex-time limits describe the actual lattice observations at arbitrary moving times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

def Tracks (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) (G : ℂ → ℂ) :=
  ∀ (j : ι → ℤ) (x : ℝ), |x| < 8*ρ →
    Tendsto (fun i => (j i:ℝ)*(D i).q.a) H (𝓝 x) →
    Tendsto (fun i => (D i).corr (j i) 0) H (𝓝 (G x))

lemma physical_values (h : Cluster H F (band ρ) C G)
    (e : ∀ᶠ i in H, Extension (D i) ρ C (F i)) :
    Tracks H D ρ G := by
  intro j x p a
  have l : (x:ℂ) ∈ band ρ := by simpa [band] using p
  have b := (Complex.continuous_ofReal.tendsto _).comp a
  have v := moving (band_open ρ) h.uniform h.regular.regular.continuousOn l b
  refine v.congr' ?_
  filter_upwards [e,a.abs.eventually (gt_mem_nhds p)] with i y k
  exact y.sample _ k

lemma center_read (h : Tracks H D ρ G) (p : 0 < ρ) :
    Tendsto (fun i => (D i).value) H (𝓝 (G 0)) := by
  have s := h (fun _ => 0) 0 (by rw [abs_zero]; positivity) (by simp; exact tendsto_const_nhds)
  simpa only [Complex.ofReal_zero,Twin.value] using s

end YMCS.Marked.Strip
end

end

-- HolomorphicLimits
section
/-! The subsequential limit controls moving lattice arguments after any further restriction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

structure Realization (H : Filter ι) (D : ι → Twin n m) (ρ C : ℝ) where
  limit : ℂ → ℂ
  family : ι → ℂ → ℂ
  samples : ∀ᶠ i in H, Extension (D i) ρ C (family i)
  cluster : Cluster H family (band ρ) C limit

lemma realization_limit (M : Realization H D ρ C) :
    Tracks H D ρ M.limit :=
  physical_values M.cluster M.samples

lemma pull_limit {κ : Type*} {J : Filter κ} {g : κ → ι} (M : Realization H D ρ C)
    (h : Tendsto g J H) : Tracks J (fun i => D (g i)) ρ M.limit := by
  intro j x p a
  have l : (x:ℂ) ∈ band ρ := by simpa [band] using p
  have b := (Complex.continuous_ofReal.tendsto _).comp a
  have v := (band_open ρ).tendstoLocallyUniformlyOn_iff_forall_tendsto.mp
    M.cluster.uniform _ l
  have t := ((M.cluster.regular.regular.continuousOn.continuousAt
    ((band_open ρ).mem_nhds l)).tendsto.comp b).congr_uniformity (v.comp (h.prodMk b))
  refine t.congr' ?_
  filter_upwards [h.eventually M.samples,a.abs.eventually (gt_mem_nhds p)] with i y k
  exact y.sample _ k

lemma realization_derivatives (M : Realization H D ρ C) (j : ℕ) :
    TendstoLocallyUniformlyOn (fun i => iteratedDeriv j (M.family i))
      (iteratedDeriv j M.limit) H (band ρ) :=
  (all_derivatives (band_open _) M.cluster
    (M.samples.mono fun _ a => a.entire.differentiableOn) j).1

end YMCS.Marked.Strip
end

end

-- HolomorphicModels
section
/-! Holomorphic realizations exist for every ultrafilter refining the observation process. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

theorem realize {W : Ultrafilter ι}
    (e : ∀ᶠ i in (W:Filter ι), ∃ G, Extension (D i) ρ C G) :
    Nonempty (Realization (W:Filter ι) D ρ C) := by
  have v (i : ι) : ∃ G, (∃ g, Extension (D i) ρ C g) → Extension (D i) ρ C G := by
    by_cases p : ∃ g, Extension (D i) ρ C g
    · obtain ⟨g,t⟩ := p
      exact ⟨g,fun _ => t⟩
    exact ⟨0,fun t => False.elim (p t)⟩
  choose F t using v
  have h := e.mono t
  obtain ⟨G,g⟩ := normal_family (F:=F) (C:=C) (band_open ρ)
    (W:=W) (h.mono fun _ s => ⟨s.entire.differentiableOn,s.bounded⟩)
  exact ⟨⟨G,F,h,g⟩⟩

theorem realize_four (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C)
    (l : (W:Filter ι) ≤ H) : Nonempty (Realization (W:Filter ι) D ρ (4*C)) := by
  apply realize
  apply Eventually.filter_mono l
  filter_upwards [h,b,a.eventually (gt_mem_nhds p)] with i f g v
  exact extends_four f g v.le

end YMCS.Marked.Strip
end

end

-- HolomorphicUnique
section
/-! An accumulating sequence of readings determines the holomorphic limit on the whole strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

lemma band_connected (ρ : ℝ) : IsPreconnected (band ρ) := by
  have v : band ρ = Complex.reLm ⁻¹' Set.Ioo (-(8*ρ)) (8*ρ) := by
    ext z
    change |z.re| < 8*ρ ↔ -(8*ρ) < z.re ∧ z.re < 8*ρ
    exact abs_lt
  rw [v]
  exact ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected

theorem identity {K : ℂ → ℂ} {c : ℝ} {u : ℕ → ℝ}
    (o : IsOpen U) (v : IsPreconnected U) (a : DifferentiableOn ℂ G U)
    (b : DifferentiableOn ℂ K U) (p : (c:ℂ) ∈ U)
    (l : Tendsto u atTop (𝓝 c)) (r : ∀ᶠ i in atTop, u i ≠ c)
    (eq : ∀ᶠ i in atTop, G (u i) = K (u i)) : Set.EqOn G K U := by
  have w : Tendsto (fun i => (u i:ℂ)) atTop (𝓝[≠] (c:ℂ)) := by
    rw [nhdsWithin]
    refine tendsto_inf.2 ⟨(Complex.continuous_ofReal.tendsto _).comp l,tendsto_principal.2 ?_⟩
    exact r.mono fun _ h => by simpa using h
  apply (a.analyticOnNhd o).eqOn_of_preconnected_of_frequently_eq
    (b.analyticOnNhd o) v p
  intro s
  obtain ⟨i,y,t⟩ := (eq.and (w.eventually s)).exists
  exact t y

end YMCS.Marked.Strip
end

end

-- HolomorphicGlue
section
/-! If all holomorphic limits agree then the full observation filter has a single realization. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

def Coherent (H : Filter ι) (D : ι → Twin n m) (ρ C : ℝ) :=
  ∀ {W V : Ultrafilter ι}, (W:Filter ι) ≤ H → (V:Filter ι) ≤ H →
    ∀ (M : Realization (W:Filter ι) D ρ C) (P : Realization (V:Filter ι) D ρ C),
      Set.EqOn M.limit P.limit (band ρ)

theorem glue [H.NeBot] (e : ∀ᶠ i in H, Extension (D i) ρ C (F i))
    (k : Coherent H D ρ C) : Nonempty (Realization H D ρ C) := by
  obtain ⟨M⟩ := realize (D:=D) (W:=Ultrafilter.of H)
    ((e.filter_mono (Ultrafilter.of_le H)).mono fun _ h => ⟨_,h⟩)
  have a : ∀ᶠ i in H, BoundedOn (band ρ) C (F i) :=
    e.mono fun _ h => ⟨h.entire.differentiableOn,h.bounded⟩
  have t (z) (l : z ∈ band ρ) : Tendsto (fun i => F i z) H (𝓝 (M.limit z)) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro V v
    obtain ⟨G,g⟩ := normal_family (W:=V) (band_open ρ) (a.filter_mono v)
    let P : Realization (V:Filter ι) D ρ C := ⟨G,F,e.filter_mono v,g⟩
    rw [k (Ultrafilter.of_le H) v M P l]
    exact g.point z l
  exact ⟨⟨M.limit,F,e,M.cluster.regular,local_uniform (band_open ρ) a t,t⟩⟩

end YMCS.Marked.Strip
end

end

-- HolomorphicWhole
section
/-! Construct the limiting holomorphic function when the two side boxes are controlled. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

lemma choose_extensions (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C) :
    ∃ F : ι → ℂ → ℂ, ∀ᶠ i in H, Extension (D i) ρ (4*C) (F i) := by
  let F (i : ι) := if t : ∃ g, Extension (D i) ρ (4*C) g then t.choose else 0
  refine ⟨F,?_⟩
  filter_upwards [h,b,a.eventually (gt_mem_nhds p)] with i l v r
  have z := extends_four l v r.le
  simpa only [F,dif_pos z] using z.choose_spec

theorem from_boxes [H.NeBot] (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C)
    (k : Coherent H D ρ (4*C)) : Nonempty (Realization H D ρ (4*C)) := by
  obtain ⟨_,t⟩ := choose_extensions p a h b
  exact glue t k

end YMCS.Marked.Strip
end

end

-- HolomorphicAccumulation
section
/-! Convergence at any interior accumulation sequence fixes the whole bounded strip and its derivatives. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

def Readings (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) : Prop :=
  ∃ (c : ℝ) (t : ℕ → ℝ), |c| < 8*ρ ∧ Tendsto t atTop (𝓝 c) ∧
    ∀ᶠ j in atTop, t j ≠ c ∧ |t j| < 8*ρ ∧
      ∃ (l : ι → ℤ) (z : ℂ),
        Tendsto (fun i => (l i:ℝ)*(D i).q.a) H (𝓝 (t j)) ∧
        Tendsto (fun i => (D i).corr (l i) 0) H (𝓝 z)

theorem readings_unique (r : Readings H D ρ) (C : ℝ) : Coherent H D ρ C := by
  obtain ⟨c,t,p,l,g⟩ := r
  intro W V a b M P
  apply identity (band_open ρ) (band_connected ρ) M.cluster.regular.regular
    P.cluster.regular.regular (c:=c) (by simpa [band] using p) l (g.mono fun _ v => v.1)
  filter_upwards [g] with j h
  obtain ⟨_,y,u,z,x,v⟩ := h
  have s := realization_limit M u _ y (x.mono_left a)
  have w := realization_limit P u _ y (x.mono_left b)
  exact (tendsto_nhds_unique s (v.mono_left a)).trans (tendsto_nhds_unique (v.mono_left b) w)

theorem analytic_from_readings [H.NeBot] (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) (h : ∀ᶠ i in H, (D i).sidesFit ρ)
    (b : boundedBroad H D ρ) (r : Readings H D ρ) :
    ∃ C : ℝ, Nonempty (Realization H D ρ C) := by
  obtain ⟨C,y⟩ := b
  exact ⟨_,from_boxes (C:=16*C) p a h ((h.and y).mono fun _ w =>
    Twin.reduce w.1 w.2) (readings_unique r _)⟩

end YMCS.Marked.Strip
end

end

-- HolomorphicGeometry
section
/-! Read the collective time coordinate on the project's separated geometry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

open SplitGeometry
variable {X : Samples n} {s : ℝ}

def offset (ρ : ℝ) (j : ℕ) := ρ * (1/2:ℝ)^j

lemma offset_pos (p : 0 < ρ) (j : ℕ) : 0 < offset ρ j := by unfold offset; positivity

lemma offset_le (p : 0 < ρ) (j : ℕ) : offset ρ j ≤ ρ :=
  mul_le_of_le_one_right p.le (pow_le_one₀ (by norm_num) (by norm_num))

lemma offset_tends (ρ : ℝ) : Tendsto (offset ρ) atTop (𝓝 0) := by
  unfold offset
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul ρ

lemma sector_readings (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s ρ) (v : 0 < ρ) :
    Readings (evens X) (S.twin k p) ρ := by
  refine ⟨0,offset ρ,by rw [abs_zero]; positivity,offset_tends _,Eventually.of_forall ?_⟩
  intro i
  have z : |offset ρ i| ≤ ρ := by rw [abs_of_pos (offset_pos v i)]; exact offset_le v i
  let l := fun o : Observation 1 n => (lengthAt o.grid (offset ρ i):ℤ)
  have t : Tendsto (fun o => (l o:ℝ)*o.grid.a) (evens X) (𝓝 (offset ρ i)) := by
    simpa only [l,Int.cast_natCast] using length_tracks (V:=Observation.grid)
      (mesh_shrinks X) (offset_pos v i).le
  obtain ⟨d,b⟩ := moving_corr (u:=l) (v:=fun _ => 0) S.leftArm S.rightArm p w h
    (even_tends X) a g (b:=offset ρ i) (c:=0) (by linarith)
    (by rw [abs_zero]; positivity) t (by simp; exact tendsto_const_nhds)
  exact ⟨(offset_pos v i).ne',by linarith,l,d,t,b⟩

end YMCS.Marked.Strip
end

end

-- HolomorphicContinuum
section
/-! Conditional consequence of the project's exact fixed-torus target on every admissible split. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Strip
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity CutSpectra
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {s : ListSpectrum} {f : ℂ → ListSpectrum} {d m j : ℕ}
variable {a b C x y t : ℝ} {z w : ℂ}

variable {T : Twin n m} {ρ : ℝ} {i : ℤ}

open Metric
variable {ι : Type*} {H : Filter ι} {U : Set ℂ} {F : ι → ℂ → ℂ}
variable {G : ℂ → ℂ} {r : ℝ}

variable {D : ι → Twin n m} {W : Ultrafilter ι}

open SplitGeometry
variable {X : Samples n} {s : ℝ}

theorem analytic_products [(evens X).NeBot] (S : Sectors X s) (p : Fin n → Label)
    (w : SeparatedProducts k) (h : X ∈ separated n) (a : Clear (times X) s)
    (g : available X s ρ) (v : 0 < ρ) :
    ∃ C : ℝ, Nonempty (Realization (evens X) (S.twin k p) ρ C) :=
  analytic_from_readings v (D:=S.twin k p) (mesh_shrinks X) (S.fits k p h a v g)
    (tests_necessary S p w h a g v).1 (sector_readings S p w h a g v)

theorem torus_strip [(evens X).NeBot] {g R : ℝ} (b : 0 < g) (c : 0 < R)
    (f : FixedTorusLimit g k R) (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (e : available X s ρ) (v : 0 < ρ) :
    ∃ C : ℝ, Nonempty (Realization (evens X) (S.twin (k.natAbs:ℤ) p) ρ C) :=
  analytic_products S p ((reduced_abs k b c).mp f).2 h a e v

end YMCS.Marked.Strip
end

end

-- RigidityTile
section
/-! A bounded function on two adjacent periods can be extended by integer translations. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

def zone (τ : ℝ) := {z : ℂ | |z.re| < τ}
def leftZone (τ : ℝ) := {z : ℂ | -τ < z.re ∧ z.re < 0}

lemma zone_open (τ : ℝ) : IsOpen (zone τ) :=
  isOpen_lt Complex.continuous_re.abs continuous_const

lemma zone_connected (τ : ℝ) : IsPreconnected (zone τ) := by
  have s : zone τ = band (τ/8) := by
    unfold zone band
    rw [show 8*(τ/8) = τ by ring]
  rw [s]
  exact band_connected _

def foldIndex (τ : ℝ) (z : ℂ) : ℤ := ⌊z.re/τ⌋
def back (τ : ℝ) (i : ℤ) (z : ℂ) := z - (i:ℂ)*(τ:ℂ)
def tiled (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) := F (back τ (foldIndex τ z) z)

lemma back_re (τ : ℝ) (i : ℤ) (z : ℂ) : (back τ i z).re = z.re - i*τ := by
  simp [back,Complex.mul_re]

lemma fold_bounds (p : 0 < τ) (z : ℂ) :
    0 ≤ (back τ (foldIndex τ z) z).re ∧ (back τ (foldIndex τ z) z).re < τ := by
  rw [back_re,foldIndex]
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ p).mp (Int.floor_le _)),
    by linarith [(div_lt_iff₀ p).mp (Int.lt_floor_add_one (z.re/τ))]⟩

lemma fold_inside (p : 0 < τ) (z : ℂ) : back τ (foldIndex τ z) z ∈ zone τ := by
  obtain ⟨a,b⟩ := fold_bounds p z
  exact abs_lt.mpr ⟨by linarith,b⟩

end YMCS.Marked.PeriodTest
end

end

-- RigidityLocal
section
/-! The choice of translate agrees near each seam of the strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

def Overlap (τ : ℝ) (F : ℂ → ℂ) := ∀ z ∈ leftZone τ, F (z+τ) = F z

lemma covers (p : 0 < τ) (l : back τ i z ∈ zone τ) :
    foldIndex τ z = i ∨ foldIndex τ z = i-1 := by
  change |(back τ i z).re| < τ at l
  rw [back_re,abs_lt] at l
  obtain ⟨a,b⟩ := fold_bounds p z
  rw [back_re] at a b
  have d : (i:ℝ)-2 < foldIndex τ z := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith
  have f : (foldIndex τ z:ℝ) < i+1 := by
    apply lt_of_mul_lt_mul_right _ p.le
    linarith
  have g : i-2 < foldIndex τ z := by exact_mod_cast d
  have h : foldIndex τ z < i+1 := by exact_mod_cast f
  omega

lemma tiled_agrees (p : 0 < τ) (o : Overlap τ F) (v : back τ i z ∈ zone τ) :
    tiled τ F z = F (back τ i z) := by
  unfold tiled
  rcases covers p v with h|h
  · rw [h]
  have t : back τ (i-1) z = back τ i z + τ := by
    unfold PeriodTest.back
    push_cast
    ring
  have r := (fold_bounds p z).2
  rw [h,t,Complex.add_re,Complex.ofReal_re] at r
  rw [h,t]
  exact o _ ⟨(abs_lt.mp (show |(back τ i z).re| < τ from v)).1,by linarith⟩

lemma tiled_inside (p : 0 < τ) (o : Overlap τ F) (v : z ∈ zone τ) :
    tiled τ F z = F z := by
  simpa [PeriodTest.back] using tiled_agrees (z:=z) (i:=0) p o (by simpa [PeriodTest.back] using v)

end YMCS.Marked.PeriodTest
end

end

-- RigidityLiouville
section
/-! A bounded holomorphic function periodic on an overlap is constant on the two-period strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

lemma tiled_entire (p : 0 < τ) (o : Overlap τ F) (a : DifferentiableOn ℂ F (zone τ)) :
    Differentiable ℂ (tiled τ F) := by
  intro z
  let k := foldIndex τ z
  have v : back τ k z ∈ zone τ := fold_inside p _
  have q : Differentiable ℂ (back τ k) := differentiable_id.sub_const _
  have h := (a.differentiableAt ((zone_open τ).mem_nhds v)).comp z (q z)
  apply h.congr_of_eventuallyEq
  filter_upwards [q.continuous.continuousAt.eventually
    ((zone_open τ).eventually_mem v)] with w e
  exact tiled_agrees p o e

theorem overlap_constant (p : 0 < τ) (o : Overlap τ F) (a : BoundedOn (zone τ) C F)
    (h : z ∈ zone τ) (l : v ∈ zone τ) : F z = F v := by
  have b : Bornology.IsBounded (Set.range (tiled τ F)) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨C,?_⟩
    rintro _ ⟨x,rfl⟩
    exact a.bound _ (fold_inside p x)
  rw [← tiled_inside p o h,← tiled_inside p o l]
  exact (tiled_entire p o a.regular).apply_eq_apply_of_bounded b z v

end YMCS.Marked.PeriodTest
end

end

-- RigidityCentered
section
/-! A centered second difference vanishing near zero extends to the full overlap. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

def twice (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  F (z+τ) - F z - (F z - F (z-τ))

lemma inside_large (p : 0 < ρ) (l : z ∈ zone (3*ρ)) :
    z ∈ band ρ ∧ z+(↑(5*ρ:ℝ):ℂ) ∈ band ρ ∧ z-(↑(5*ρ:ℝ):ℂ) ∈ band ρ := by
  simp only [zone,band,Set.mem_setOf_eq,abs_lt,Complex.add_re,Complex.sub_re,
    Complex.ofReal_re] at *
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

lemma twice_regular (p : 0 < ρ) (h : DifferentiableOn ℂ F (band ρ)) :
    DifferentiableOn ℂ (twice (5*ρ) F) (zone (3*ρ)) := by
  intro z t
  obtain ⟨u,v,w⟩ := inside_large p t
  have a := h.differentiableAt ((band_open _).mem_nhds u)
  have b := (h.differentiableAt ((band_open _).mem_nhds v)).comp z
    (differentiableAt_id.add_const (↑(5*ρ:ℝ):ℂ))
  have c := (h.differentiableAt ((band_open _).mem_nhds w)).comp z
    (differentiableAt_id.sub_const (↑(5*ρ:ℝ):ℂ))
  exact ((b.sub a).sub (a.sub c)).differentiableWithinAt

end YMCS.Marked.PeriodTest
end

end

-- RigidityIdentity
section
/-! Uniqueness from a sequence of second differences at accumulating centers. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

theorem extends_difference (p : 0 < ρ) (h : DifferentiableOn ℂ F (band ρ))
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 0)) (a : ∀ᶠ i in atTop, u i ≠ 0)
    (t : ∀ᶠ i in atTop, twice (5*ρ) F (u i) = 0) :
    ∀ z ∈ zone (3*ρ), twice (5*ρ) F z = 0 := by
  have b : ((0:ℝ):ℂ) ∈ zone (3*ρ) := by simp [zone,p]
  have e := Strip.identity (zone_open _) (zone_connected _) (twice_regular p h)
    (K:=fun _ => (0:ℂ)) (differentiableOn_const 0) b l a t
  exact fun _ y => e y

def step (τ : ℝ) (F : ℂ → ℂ) (z : ℂ) :=
  F (z+(τ:ℂ)/2) - F (z-(τ:ℂ)/2)

lemma centered_range (p : 0 < ρ) (h : z ∈ zone (5*ρ)) :
    z+(↑(5*ρ:ℝ):ℂ)/2 ∈ band ρ ∧ z-(↑(5*ρ:ℝ):ℂ)/2 ∈ band ρ := by
  simp only [zone,band,Set.mem_setOf_eq,abs_lt,Complex.add_re,Complex.sub_re,
    Complex.div_ofNat_re,Complex.ofReal_re] at *
  constructor <;> constructor <;> linarith

end YMCS.Marked.PeriodTest
end

end

-- RigidityStep
section
/-! The centered first difference is periodic and uniformly bounded on a two-period strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

lemma step_bound (p : 0 < ρ) (a : BoundedOn (band ρ) C F) :
    BoundedOn (zone (5*ρ)) (2*C) (step (5*ρ) F) := by
  constructor
  · intro z l
    obtain ⟨v,w⟩ := centered_range p l
    have b := (a.regular.differentiableAt ((band_open _).mem_nhds v)).comp z
      (differentiableAt_id.add_const ((↑(5*ρ:ℝ):ℂ)/2))
    have c := (a.regular.differentiableAt ((band_open _).mem_nhds w)).comp z
      (differentiableAt_id.sub_const ((↑(5*ρ:ℝ):ℂ)/2))
    exact (b.sub c).differentiableWithinAt
  intro z t
  obtain ⟨v,w⟩ := centered_range p t
  rw [step,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a.bound _ v) (a.bound _ w))

lemma central_left (p : 0 < ρ) (h : z ∈ leftZone (5*ρ)) :
    z+(↑(5*ρ:ℝ):ℂ)/2 ∈ zone (3*ρ) := by
  simp only [zone,leftZone,Set.mem_setOf_eq,abs_lt,Complex.add_re,
    Complex.div_ofNat_re,Complex.ofReal_re] at *
  constructor <;> linarith

lemma step_overlap (p : 0 < ρ) (t : ∀ z ∈ zone (3*ρ), twice (5*ρ) F z = 0) :
    Overlap (5*ρ) (step (5*ρ) F) := by
  intro z h
  have b := sub_eq_zero.mp (t _ (central_left p h))
  unfold step
  rw [show ∀ x : ℂ, z+x+x/2 = z+x/2+x from fun x => by ring,
    show ∀ x : ℂ, z+x-x/2 = z+x/2 from fun x => by ring]
  simpa only [show ∀ x : ℂ, z+x/2-x = z-x/2 from fun x => by ring] using b

end YMCS.Marked.PeriodTest
end

end

-- RigidityVertical
section
/-! The increment along any imaginary translation is itself constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

def along (v : ℂ) (F : ℂ → ℂ) (z : ℂ) := F (z+v)-F z

lemma along_bound (p : 0 < ρ) (a : BoundedOn (band ρ) C F) (e : v.re = 0) :
    BoundedOn (zone (5*ρ)) (2*C) (along v F) := by
  have y (z : ℂ) (h : z ∈ zone (5*ρ)) : z+v ∈ band ρ ∧ z ∈ band ρ := by
    simp only [zone,band,Set.mem_setOf_eq,Complex.add_re,e,add_zero] at *
    exact ⟨by linarith,by linarith⟩
  constructor
  · intro z l
    obtain ⟨h,b⟩ := y z l
    exact (((a.regular.differentiableAt ((band_open _).mem_nhds h)).comp z
      (differentiableAt_id.add_const v)).sub
      (a.regular.differentiableAt ((band_open _).mem_nhds b))).differentiableWithinAt
  intro z l
  rw [along,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (a.bound _ (y z l).1) (a.bound _ (y z l).2))

lemma step_to_along (p : 0 < ρ) (a : BoundedOn (band ρ) C F)
    (t : ∀ z ∈ zone (3*ρ), twice (5*ρ) F z = 0) (e : v.re = 0) :
    Overlap (5*ρ) (along v F) := by
  intro z l
  have d (w : ℂ) (h : w ∈ leftZone (5*ρ)) : w+(↑(5*ρ:ℝ):ℂ)/2 ∈ zone (5*ρ) := by
    have y := central_left p h
    simp only [zone,Set.mem_setOf_eq] at *
    linarith
  have y : z+v ∈ leftZone (5*ρ) := by simpa [leftZone,e] using l
  have b := overlap_constant (by positivity) (step_overlap p t) (step_bound p a) (d _ y) (d _ l)
  simp only [step,add_sub_cancel_right] at b
  simp only [add_assoc,add_halves] at b
  unfold along
  rw [add_right_comm]
  rw [add_assoc z v]
  linear_combination b

end YMCS.Marked.PeriodTest
end

end

-- RigidityConstant
section
/-! A bounded arithmetic progression of imaginary-time translates has zero increment. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

lemma zero_band (p : 0 < ρ) : (0:ℂ) ∈ band ρ := by simp [band,p]

lemma zero_zone (p : 0 < ρ) : (0:ℂ) ∈ zone (5*ρ) := by simp [zone,p]

lemma drift (p : 0 < ρ) (a : BoundedOn (band ρ) C F)
    (t : ∀ z ∈ zone (3*ρ), twice (5*ρ) F z = 0) (e : v.re = 0) (k : ℕ) :
    F ((k:ℂ)*v) - F 0 = (k:ℂ) * (F v - F 0) := by
  induction k with
  | zero => simp
  | succ k h =>
    have l : (k:ℂ)*v ∈ zone (5*ρ) := by simp [zone,e,p]
    have b := overlap_constant (by positivity) (step_to_along p a t e)
      (along_bound p a e) l (zero_zone p)
    rw [along,along,zero_add] at b
    rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,← h]
    linear_combination b

end YMCS.Marked.PeriodTest
end

end

-- RigidityAxis
section
/-! Equality along the whole imaginary axis follows from boundedness, even for a complex-valued field. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

theorem vertical_eq (p : 0 < ρ) (a : BoundedOn (band ρ) C F)
    (t : ∀ z ∈ zone (3*ρ), twice (5*ρ) F z = 0) (e : v.re = 0) :
    F v = F 0 := by
  by_contra r
  have b : 0 < ‖F v - F 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr r)
  obtain ⟨k,y⟩ := exists_nat_gt (2*C/‖F v-F 0‖)
  have x : (k:ℂ)*v ∈ band ρ := by simp [band,e,p]
  have q := norm_sub_le (F ((k:ℂ)*v)) (F 0)
  rw [drift p a t e,norm_mul,Complex.norm_natCast] at q
  exact (not_le_of_gt ((div_lt_iff₀ b).mp y)) (by
    rw [two_mul]
    exact q.trans (add_le_add (a.bound _ x) (a.bound _ (zero_band p))))

lemma up_ne (i : ℕ) : (offset 1 i : ℂ)*Complex.I ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr (offset_pos one_pos i).ne') Complex.I_ne_zero

end YMCS.Marked.PeriodTest
end

end

-- RigidityAffine
section
/-! Resolve the homogeneous two-window ambiguity on a bounded holomorphic strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

theorem constant_on_strip (p : 0 < ρ) (a : BoundedOn (band ρ) C F)
    (t : ∀ z ∈ zone (3*ρ), twice (5*ρ) F z = 0) :
    ∀ z ∈ band ρ, F z = F 0 := by
  let u : ℕ → ℂ := fun i => (offset 1 i:ℂ)*Complex.I
  have l : Tendsto u atTop (𝓝 (0:ℂ)) := by
    have v := ((Complex.continuous_ofReal.tendsto _).comp (offset_tends 1)).mul_const Complex.I
    simpa only [u,Function.comp_apply,Complex.ofReal_zero,zero_mul] using v
  have v : Tendsto u atTop (𝓝[≠] (0:ℂ)) := by
    rw [nhdsWithin]
    exact tendsto_inf.2 ⟨l,tendsto_principal.2 (Eventually.of_forall up_ne)⟩
  have b : AnalyticOnNhd ℂ (fun _ : ℂ => F 0) (band ρ) := analyticOnNhd_const
  suffices e : Set.EqOn F (fun _ => F 0) (band ρ) from fun _ h => e h
  apply (a.regular.analyticOnNhd (band_open _)).eqOn_of_preconnected_of_frequently_eq b
    (band_connected _) (zero_band p)
  intro f
  obtain ⟨j,h⟩ := (v.eventually f).exists
  exact h (vertical_eq p a t (by simp [u]))

theorem remove_difference (p : 0 < ρ) (a : BoundedOn (band ρ) C F)
    {u : ℕ → ℝ} (l : Tendsto u atTop (𝓝 0)) (b : ∀ᶠ i in atTop, u i ≠ 0)
    (h : ∀ᶠ i in atTop, twice (5*ρ) F (u i) = 0) :
    ∀ z ∈ band ρ, F z = F 0 :=
  constant_on_strip p a (extends_difference p a.regular l b h)

end YMCS.Marked.PeriodTest
end

end

-- RigidityDifference
section
/-! Equality of centered second differences leaves only the value at zero undetermined. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.PeriodTest
open Strip


open Metric
variable {α τ C ρ : ℝ} {F G : ℂ → ℂ} {z v : ℂ} {i j : ℤ}

theorem constant_difference (p : 0 < ρ) (a : BoundedOn (band ρ) C F)
    (b : BoundedOn (band ρ) C G) {u : ℕ → ℝ}
    (l : Tendsto u atTop (𝓝 0)) (t : ∀ᶠ i in atTop, u i ≠ 0)
    (h : ∀ᶠ i in atTop, twice (5*ρ) F (u i) = twice (5*ρ) G (u i)) :
    ∀ z ∈ band ρ, F z - G z = F 0 - G 0 := by
  have k : BoundedOn (band ρ) (2*C) (fun z => F z - G z) := by
    refine ⟨a.regular.sub b.regular,fun z y => ?_⟩
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (a.bound _ y) (b.bound _ y))
  apply remove_difference p k l t
  filter_upwards [h] with i v
  unfold twice at *
  linear_combination v

end YMCS.Marked.PeriodTest
end

end

-- OneBoxExchange
section
/-! Exchange a translation increment with an interval count by exact subtraction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

def block (F : ℤ → ℂ) (u : ℤ) (d : ℕ) := ∑ i ∈ range d, F (u+i)

lemma partition (F : ℤ → ℂ) (u : ℤ) (d h : ℕ) :
    block F u (d+h) = block F u d + block F (u+d) h := by
  simp only [block,sum_range_add,Nat.cast_add,add_assoc]

lemma exchange (F : ℤ → ℂ) (u : ℤ) (d h : ℕ) :
    block F (u+h) d - block F u d = block F (u+d) h - block F u h := by
  have a := partition F u h d
  rw [Nat.add_comm h d,partition] at a
  linear_combination -a

def squareSum (F : ℤ → ℂ) (u : ℤ) (d h : ℕ) := block (fun v => block F v h) u d

lemma square_comm (F : ℤ → ℂ) (u : ℤ) (d h : ℕ) :
    squareSum F u d h = squareSum F u h d := by
  simp only [squareSum,block]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [add_right_comm]

end YMCS.Marked.OneWidth
end

end

-- OneBoxDouble
section
/-! A double translation of a large square equals a large translation of a small square. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

def diff2 (f : ℤ → ℂ) (u : ℤ) (h : ℕ) :=
  f (u+h+h) - f (u+h) - (f (u+h) - f u)

lemma exchange_one (F : ℤ → ℂ) (u : ℤ) (d j h : ℕ) :
    squareSum F (u+h) d j - squareSum F u d j =
      squareSum F (u+d) h j - squareSum F u h j :=
  exchange (fun v => block F v j) u d h

lemma exchange_two (F : ℤ → ℂ) (u : ℤ) (d j h : ℕ) :
    squareSum F (u+h) j d - squareSum F u j d =
      squareSum F (u+d) j h - squareSum F u j h := by
  rw [square_comm F _ j d,square_comm F u j d,exchange_one,square_comm F _ h j,
    square_comm F u h j]

theorem exchange_twice (F : ℤ → ℂ) (u : ℤ) (d h : ℕ) :
    diff2 (fun v => squareSum F v d d) u h =
      diff2 (fun v => squareSum F v h h) u d := by
  unfold diff2
  rw [exchange_one F (u+h),exchange_one F u,add_right_comm u (↑h:ℤ) d]
  have a := exchange_two F (u+d) d h h
  have b := exchange_two F u d h h
  linear_combination a - b

end YMCS.Marked.OneWidth
end

end

-- OneBoxObserved
section
/-! Convert the normalized signed box measurement into the discrete square sum. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

def meanAt (T : Twin n m) (d : ℕ) (u : ℤ) := T.test (box u d) (box 0 d)

def sequenceAt (T : Twin n m) (i : ℤ) := T.corr i 0

lemma total_square (T : Twin n m) (u : ℤ) (d : ℕ) :
    (full u d).total (fun i => (full 0 d).total (T.corr i)) =
      squareSum (sequenceAt T) u (d+1) (d+1) := by
  simp only [Segment.total,full,squareSum,block,sequenceAt,zero_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact T.at_sum _ _

lemma normalized (T : Twin n m) (u : ℤ) (d : ℕ) :
    (↑(d+1:ℕ):ℂ)^2 * meanAt T d u =
      squareSum (sequenceAt T) u (d+1) (d+1) := by
  have e := box_identity T u 0 d d
  rw [rectangleSum,total_square] at e
  have p : (T.q.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr T.q.pos.ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 p)
  rw [e,Nat.cast_succ,meanAt]
  ring

end YMCS.Marked.OneWidth
end

end

-- OneBoxAreas
section
/-! The exact exchange rule with physical areas, including both endpoint links. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

def area (q : Mesh 1) (d : ℕ) : ℂ := ((↑(d+1:ℕ):ℂ) * q.a)^2

lemma area_ne (q : Mesh 1) (d : ℕ) : area q d ≠ 0 := by
  have h := q.pos.ne'
  unfold area
  exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast (Nat.succ_ne_zero d))
    (Complex.ofReal_ne_zero.mpr h))

lemma delta_area (T : Twin n m) (u : ℤ) (d h : ℕ) :
    area T.q d * diff2 (meanAt T d) u h =
      (T.q.a:ℂ)^2 * diff2 (fun v => squareSum (sequenceAt T) v (d+1) (d+1)) u h := by
  unfold area diff2
  simp only [← normalized]
  ring

theorem short_from_long (T : Twin n m) (u : ℤ) (d h : ℕ) :
    diff2 (meanAt T h) u (d+1) =
      area T.q d * diff2 (meanAt T d) u (h+1) / area T.q h := by
  rw [eq_div_iff (area_ne _ _),mul_comm,delta_area,delta_area,exchange_twice]

end YMCS.Marked.OneWidth
end

end

-- OneBoxSamples
section
/-! Match two different counts by the same two coordinates in the unit square. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

def cell (T : Twin n m) (u : ℤ) (i j : ℕ) := T.corr (u+i) j

def sample (T : Twin n m) (d : ℕ) (u : ℤ) :=
  discretize (d+1) (cell T u)

lemma mean_cells (T : Twin n m) (d : ℕ) (u : ℤ) :
    meanAt T d u = sum2 (d+1) (cell T u) := by
  simp only [meanAt,Twin.test,box_sum,sum2,zero_add]
  rfl

lemma plain_offset (p : 0 < d) (F : ℕ → ℂ) (z : ℂ) :
    plain d (fun i => F i + z) = plain d F + z := by
  simp only [plain,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add]
  rw [inv_mul_cancel_left₀ (by exact_mod_cast p.ne' : (d:ℂ) ≠ 0)]

lemma sum_offset (p : 0 < d) (F : ℕ → ℕ → ℂ) (z : ℂ) :
    sum2 d (fun i j => F i j + z) = sum2 d F + z := by
  simp only [sum2,plain_offset p]

lemma coupled_offset {S : Twin n m}
    (a : ∀ t, ‖sample T d u t - sample S j v t - z‖ ≤ ε) :
    ‖meanAt T d u - meanAt S j v - z‖ ≤ ε := by
  rw [mean_cells,mean_cells,sub_sub,← sum_offset (Nat.succ_pos j)]
  apply coupled (Nat.succ_pos d) (Nat.succ_pos j)
  intro t
  simpa only [sub_sub,sample,discretize] using a t

end YMCS.Marked.OneWidth
end

end

-- OneBoxUniform
section
/-! Transfer a continuous joint limit on the square to the actual moving average. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

lemma constant_mean (T : Twin n m) (d : ℕ) (u : ℤ) (z : ℂ)
    (e : ∀ t, ‖sample T d u t - z‖ ≤ ε) :
    ‖meanAt T d u - z‖ ≤ ε := by
  rw [mean_cells]
  have p := coupled (F:=cell T u) (G:=fun _ _ => z) (ρ:=ε) (Nat.succ_pos d)
    (show 0 < (1:ℕ) from zero_lt_one) e
  simpa [sum2,plain] using p

lemma joint_mean {H : Filter ι}
    (e : ∀ t : SquareTime, Tendsto
      (fun j : ι × SquareTime => sample (D j.1) (M j.1) (B j.1) j.2)
      (H ×ˢ 𝓝 t) (𝓝 z)) :
    Tendsto (fun i => meanAt (D i) (M i) (B i)) H (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have a : ∀ᶠ i in H, ∀ t, ‖sample (D i) (M i) (B i) t - z‖ < ε/2 := by
    apply compact_tail
    intro t
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (e t) _ (half_pos p)
  filter_upwards [a] with i v
  rw [dist_eq_norm]
  exact (constant_mean _ _ _ _ (ε:=ε/2) (fun t => (v t).le)).trans_lt (half_lt_self p)

end YMCS.Marked.OneWidth
end

end

-- OneBoxMoving
section
/-! The physical argument of a discretized double average is a single collective time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

def tick (u : ℤ) (d : ℕ) (p : SquareTime) :=
  atTime u d p.1 + (quant (d+1) p.2:ℤ)

lemma tick_sample (T : Twin n m) (d : ℕ) (u : ℤ) (p : SquareTime) :
    sample T d u p = T.corr (tick u d p) 0 := T.at_sum _ _

def position (x y : ℝ) (t : SquareTime) := x + t.1.val*y + t.2.val*y

lemma tick_tends {V : κ → Mesh 1} (a : Tendsto (fun i => (V i).a) K (𝓝 0))
    (b : Tendsto (fun i => (A i:ℝ)*(V i).a) K (𝓝 x))
    (c : Tendsto (fun i => (M' i:ℝ)*(V i).a) K (𝓝 y))
    (w : Tendsto P' K (𝓝 t)) :
    Tendsto (fun i => (tick (A i) (M' i) (P' i):ℝ)*(V i).a) K (𝓝 (position x y t)) := by
  have q (i : κ) := (V i).pos.le
  have v := (at_tracks q a b c w.fst_nhds).add (quant_tracks q a c w.snd_nhds)
  simpa only [tick,position,Int.cast_add,Int.cast_natCast,add_mul] using v

end YMCS.Marked.OneWidth
end

end

-- OneBoxShrink
section
/-! Small squares recover point values for moving and jointly shrinking index families. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

theorem sample_tends (R : Realization H D ρ C) (l : Tendsto f K H)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (A i:ℝ)*(D (f i)).q.a) K (𝓝 x))
    (c : Tendsto (fun i => (M' i:ℝ)*(D (f i)).q.a) K (𝓝 y))
    (w : Tendsto P' K (𝓝 t)) (v : |position x y t| < 8*ρ) :
    Tendsto (fun i => sample (D (f i)) (M' i) (A i) (P' i)) K (𝓝 (R.limit (position x y t))) := by
  simp only [tick_sample]
  exact pull_limit R l _ _ v (tick_tends (V:=fun i => (D (f i)).q) (a.comp l) b c w)

theorem shrink (R : Realization H D ρ C) (l : Tendsto f K H)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (A i:ℝ)*(D (f i)).q.a) K (𝓝 x))
    (c : Tendsto (fun i => (M' i:ℝ)*(D (f i)).q.a) K (𝓝 0))
    (v : |x| < 8*ρ) :
    Tendsto (fun i => meanAt (D (f i)) (M' i) (A i)) K (𝓝 (R.limit x)) := by
  apply joint_mean (D:=D ∘ f) (M:=M') (B:=A)
  intro t
  have g : Tendsto Prod.fst (K ×ˢ 𝓝 t) K := tendsto_fst
  have u : Tendsto Prod.snd (K ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have y := sample_tends (A:=A ∘ Prod.fst) (M':=M' ∘ Prod.fst) R (l.comp g) a
    (b.comp g) (c.comp g) u (by simpa [position] using v)
  simpa only [position,mul_zero,add_zero,Function.comp_apply] using y

end YMCS.Marked.OneWidth
end

end

-- OneBoxArithmetic
section
/-! Moving position arithmetic in physical units, retaining the last link in each count. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

lemma plus_count {V : ι → Mesh 1} (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(V i).a) H (𝓝 x))
    (c : Tendsto (fun i => (M i:ℝ)*(V i).a) H (𝓝 y)) :
    Tendsto (fun i => ((B i+↑(M i+1:ℕ):ℤ):ℝ)*(V i).a) H (𝓝 (x+y)) := by
  simpa only [Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_succ,add_mul,one_mul,add_zero] using
    b.add (c.add a)

lemma area_tends {V : ι → Mesh 1} (a : Tendsto (fun i => (V i).a) H (𝓝 0))
    (c : Tendsto (fun i => (M i:ℝ)*(V i).a) H (𝓝 y)) :
    Tendsto (fun i => area (V i) (M i)) H (𝓝 ((y:ℂ)^2)) := by
  have z : Tendsto (fun i => (↑(M i+1:ℕ):ℝ)*(V i).a) H (𝓝 y) := by
    simpa only [Nat.cast_succ,add_mul,one_mul,add_zero] using c.add a
  simpa only [area,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_natCast] using
    ((Complex.continuous_ofReal.tendsto _).comp z).pow 2

end YMCS.Marked.OneWidth
end

end

-- OneBoxChain
section
/-! Factor the generic finite-difference limit through convergence of three moving readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

lemma combine_limits {E : ι → ℤ → ℂ} {a b c : ℂ}
    (l : Tendsto (fun i => E i (B i)) H (𝓝 a))
    (m : Tendsto (fun i => E i (B i+↑(M i+1:ℕ))) H (𝓝 b))
    (h : Tendsto (fun i => E i (B i+↑(M i+1:ℕ)+↑(M i+1:ℕ))) H (𝓝 c)) :
    Tendsto (fun i => diff2 (E i) (B i) (M i+1)) H (𝓝 (c-b-(b-a))) :=
  (h.sub m).sub (m.sub l)

lemma step_twice {V : ι → Mesh 1}
    (z : Tendsto (fun i => (V i).a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(V i).a) H (𝓝 (x-y)))
    (c : Tendsto (fun i => (M i:ℝ)*(V i).a) H (𝓝 y)) :
    Tendsto (fun i => ((B i+↑(M i+1:ℕ):ℤ):ℝ)*(V i).a) H (𝓝 x) ∧
    Tendsto (fun i => ((B i+↑(M i+1:ℕ)+↑(M i+1:ℕ):ℤ):ℝ)*(V i).a) H (𝓝 (x+y)) := by
  have t := b.add (c.add z)
  have g := t.add (c.add z)
  rw [add_zero,sub_add_cancel] at t g
  constructor
  · simpa only [Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_succ,add_mul,one_mul] using t
  · simpa only [Int.cast_add,Int.cast_one,Int.cast_natCast,Nat.cast_succ,add_mul,one_mul] using g

end YMCS.Marked.OneWidth
end

end

-- OneBoxCorners
section
/-! Shrinking corner averages converge jointly to the centered second difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

theorem corners (R : Realization H D ρ C) (l : Tendsto f K H)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(D i).q.a) H (𝓝 (x-y)))
    (c : Tendsto (fun i => (M i:ℝ)*(D i).q.a) H (𝓝 y))
    (j : Tendsto (fun i => (M' i:ℝ)*(D (f i)).q.a) K (𝓝 0))
    (v : |x-y| < 8*ρ) (w : |x| < 8*ρ) (u : |x+y| < 8*ρ) :
    Tendsto (fun i => diff2 (meanAt (D (f i)) (M' i)) (B (f i)) (M (f i)+1)) K
      (𝓝 (PeriodTest.twice y R.limit x)) := by
  have t := (b.add (c.add a)).comp l
  have r := ((b.add (c.add a)).add (c.add a)).comp l
  rw [add_zero,sub_add_cancel] at t r
  rw [PeriodTest.twice,← Complex.ofReal_add,← Complex.ofReal_sub]
  apply combine_limits (E:=fun i => meanAt (D (f i)) (M' i)) (B:=B ∘ f) (M:=M ∘ f)
  · exact OneWidth.shrink (A:=B ∘ f) (M':=M') R l a (b.comp l) j v
  · refine OneWidth.shrink (M':=M') R l a ?_ j w
    simpa only [Function.comp_def,Int.cast_add,Int.cast_one,Int.cast_natCast,
      Nat.cast_succ,add_mul,one_mul] using t
  refine OneWidth.shrink (M':=M') R l a ?_ j u
  simpa only [Function.comp_def,Int.cast_add,Int.cast_one,Int.cast_natCast,
    Nat.cast_succ,add_mul,one_mul] using r

end YMCS.Marked.OneWidth
end

end

-- OneBoxSlices
section
/-! Joint convergence fixes the limit of the already measured slices without requiring rates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

theorem slice_tends {V : Filter ι} [V.NeBot] {E : ℕ → ι → ℂ} {L : ℕ → ℂ}
    (t : Tendsto (fun j : ℕ × ι => E j.1 j.2) (atTop ×ˢ V) (𝓝 z))
    (s : ∀ j, Tendsto (E j) V (𝓝 (L j))) : Tendsto L atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨P,p,Q,q,h⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp t _ (half_pos e))
  filter_upwards [p] with j b
  have v := (s j).dist (tendsto_const_nhds (x:=z))
  apply lt_of_le_of_lt _ (half_lt_self e)
  exact le_of_tendsto v (q.mono fun _ d => (h b d).le)

def Converges (H : Filter ι) (F : ι → ℂ) := ∃ z, Tendsto F H (𝓝 z)

lemma common_slices {V W : Filter ι} [V.NeBot] [W.NeBot] {E : ℕ → ι → ℂ} {u v : ℂ}
    (a : V ≤ H) (b : W ≤ H)
    (c : ∀ j, Converges H (E j))
    (s : Tendsto (fun j : ℕ × ι => E j.1 j.2) (atTop ×ˢ V) (𝓝 u))
    (t : Tendsto (fun j : ℕ × ι => E j.1 j.2) (atTop ×ˢ W) (𝓝 v)) : u = v := by
  unfold Converges at c
  choose Z e using c
  exact tendsto_nhds_unique (slice_tends (L:=Z) s (fun j => (e j).mono_left a))
    (slice_tends (L:=Z) t (fun j => (e j).mono_left b))

end YMCS.Marked.OneWidth
end

end

-- OneBoxTriple
section
/-! Three starts at one large width recover a short-box second difference in the limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

def Triple (H : Filter ι) (D : ι → Twin n m)
    (B : ι → ℤ) (M J : ι → ℕ) :=
  Converges H (fun i => meanAt (D i) (M i) (B i)) ∧
  Converges H (fun i => meanAt (D i) (M i) (B i+↑(J i+1:ℕ))) ∧
  Converges H (fun i => meanAt (D i) (M i) (B i+↑(J i+1:ℕ)+↑(J i+1:ℕ)))

theorem large_to_small {J : ι → ℕ} (p : 0 < x)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (c : Tendsto (fun i => (M i:ℝ)*(D i).q.a) H (𝓝 y))
    (b : Tendsto (fun i => (J i:ℝ)*(D i).q.a) H (𝓝 x))
    (t : Triple H D B M J) :
    Converges H (fun i => diff2 (meanAt (D i) (J i)) (B i) (M i+1)) := by
  obtain ⟨⟨z,r⟩,⟨w,s⟩,⟨v,e⟩⟩ := t
  have f := (area_tends (V:=fun i => (D i).q) a c).mul ((e.sub s).sub (s.sub r))
  have g := f.div (area_tends (V:=fun i => (D i).q) a b)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr p.ne'))
  refine ⟨_,g.congr fun i => ?_⟩
  exact (short_from_long _ _ _ _).symm

end YMCS.Marked.OneWidth
end

end

-- OneBoxThin
section
/-! The physical size of a shrinking comparison box tends to zero jointly in the scale and mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

def thin (ρ : ℝ) (q : Mesh 1) (j : ℕ) := lengthAt q (Strip.offset ρ j)

lemma thin_joint (p : 0 < ρ) (D : ι → Twin n m) (H : Filter ι) :
    Tendsto (fun t : ℕ × ι => (thin ρ (D t.2).q t.1:ℝ)*(D t.2).q.a)
      (atTop ×ˢ H) (𝓝 0) := by
  have u : Tendsto Prod.fst (atTop ×ˢ H) (atTop : Filter ℕ) := tendsto_fst
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((offset_tends ρ).comp u)
  · exact fun i => mul_nonneg (Nat.cast_nonneg _) (D i.2).q.pos.le
  exact fun i => length_max _ (offset_pos p i.1).le

def shortPiece (D : ι → Twin n m) (ρ : ℝ) (B : ι → ℤ) (M : ι → ℕ) (j : ℕ) (i : ι) :=
  diff2 (meanAt (D i) (thin ρ (D i).q j)) (B i) (M i+1)

lemma thin_tends (R : Realization H D ρ C) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(D i).q.a) H (𝓝 (x-y)))
    (c : Tendsto (fun i => (M i:ℝ)*(D i).q.a) H (𝓝 y))
    (v : |x-y| < 8*ρ) (w : |x| < 8*ρ) (u : |x+y| < 8*ρ) :
    Tendsto (fun t : ℕ × ι => shortPiece D ρ B M t.1 t.2) (atTop ×ˢ H)
      (𝓝 (PeriodTest.twice y R.limit x)) :=
  corners (B:=B) (M:=M) (M':=fun t : ℕ × ι => thin ρ (D t.2).q t.1)
    R tendsto_snd a b c (thin_joint p D H) v w u

end YMCS.Marked.OneWidth
end

end

-- OneBoxCommon
section
/-! Two different mesh limits must have the same second difference at each measured center. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

def AtCenter (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) (B : ι → ℤ) (M : ι → ℕ) :=
  ∀ j, Triple H D B M (fun i => thin ρ (D i).q j)

theorem common_difference [V.NeBot] [W.NeBot] (R : Realization V D ρ C)
    (S : Realization W D ρ C) (p : 0 < ρ) (l : V ≤ H) (r : W ≤ H)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(D i).q.a) H (𝓝 (x-y)))
    (c : Tendsto (fun i => (M i:ℝ)*(D i).q.a) H (𝓝 y))
    (v : |x-y| < 8*ρ) (w : |x| < 8*ρ) (u : |x+y| < 8*ρ)
    (g : AtCenter H D ρ B M) :
    PeriodTest.twice y R.limit x = PeriodTest.twice y S.limit x := by
  refine common_slices (E:=shortPiece D ρ B M) l r ?_ ?_ ?_
  · intro j
    have e := length_tracks (V:=fun i => (D i).q) a (offset_pos p j).le
    exact large_to_small (offset_pos p j) a c e (g j)
  · exact thin_tends R p (a.mono_left l) (b.mono_left l) (c.mono_left l) v w u
  exact thin_tends S p (a.mono_left r) (b.mono_left r) (c.mono_left r) v w u

end YMCS.Marked.OneWidth
end

end

-- OneBoxTwo
section
/-! Compare a pair of mesh families at the same varying point of the unit square. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

def pairSample (D : ι → Twin n m) (M : ι → ℕ) (B : ι → ℤ) (i : ι × ι) (t : SquareTime) :=
  sample (D i.1) (M i.1) (B i.1) t - sample (D i.2) (M i.2) (B i.2) t

theorem two_samples (R : Realization V D ρ C) (S : Realization W D ρ C)
    (l : V ≤ H) (r : W ≤ H) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(D i).q.a) H (𝓝 x))
    (c : Tendsto (fun i => (M i:ℝ)*(D i).q.a) H (𝓝 y))
    (v : |position x y t| < 8*ρ) :
    Tendsto (fun i : (ι × ι) × SquareTime => pairSample D M B i.1 i.2)
      ((V ×ˢ W) ×ˢ 𝓝 t) (𝓝 (R.limit (position x y t) - S.limit (position x y t))) := by
  let f (i : (ι × ι) × SquareTime) := i.1.1
  let g (i : (ι × ι) × SquareTime) := i.1.2
  have e : Tendsto f ((V ×ˢ W) ×ˢ 𝓝 t) V := tendsto_fst.comp tendsto_fst
  have d : Tendsto g ((V ×ˢ W) ×ˢ 𝓝 t) W := tendsto_snd.comp tendsto_fst
  have w : Tendsto Prod.snd ((V ×ˢ W) ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  exact (sample_tends (A:=B ∘ f) (M':=M ∘ f) R e (a.mono_left l)
    (b.comp (e.mono_right l)) (c.comp (e.mono_right l)) w v).sub
    (sample_tends (A:=B ∘ g) (M':=M ∘ g) S d (a.mono_left r)
      (b.comp (d.mono_right r)) (c.comp (d.mono_right r)) w v)

end YMCS.Marked.OneWidth
end

end

-- OneBoxMean
section
/-! Constant shifts of the two limits persist in the difference of their box measurements. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

lemma compare_means (e : ∀ t : SquareTime, Tendsto
    (fun i : (ι × ι) × SquareTime => pairSample D M B i.1 i.2)
    ((V ×ˢ W) ×ˢ 𝓝 t) (𝓝 z)) :
    Tendsto (fun i : ι × ι =>
      meanAt (D i.1) (M i.1) (B i.1) - meanAt (D i.2) (M i.2) (B i.2))
      (V ×ˢ W) (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  have a : ∀ᶠ i in V ×ˢ W, ∀ t, ‖pairSample D M B i t-z‖ < ε/2 := by
    apply compact_tail
    intro t
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (e t) _ (half_pos p)
  filter_upwards [a] with i v
  rw [dist_eq_norm]
  exact (coupled_offset (ε:=ε/2) (fun t => (v t).le)).trans_lt (half_lt_self p)

lemma vanish [V.NeBot] [W.NeBot] (l : V ≤ H) (r : W ≤ H)
    (c : Converges H (fun i => meanAt (D i) (M i) (B i)))
    (e : ∀ t : SquareTime, Tendsto
      (fun i : (ι × ι) × SquareTime => pairSample D M B i.1 i.2)
      ((V ×ˢ W) ×ˢ 𝓝 t) (𝓝 z)) : z = 0 := by
  obtain ⟨u,a⟩ := c
  have y : Tendsto Prod.fst (V ×ˢ W) H := tendsto_fst.mono_right l
  have w : Tendsto Prod.snd (V ×ˢ W) H := tendsto_snd.mono_right r
  have g := (a.comp y).sub (a.comp w)
  rw [sub_self] at g
  exact tendsto_nhds_unique (compare_means e) g

end YMCS.Marked.OneWidth
end

end

-- OneBoxNormalize
section
/-! A single measured square fixes the last additive constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

theorem one_mean [V.NeBot] [W.NeBot] (R : Realization V D ρ C) (S : Realization W D ρ C)
    (l : V ≤ H) (r : W ≤ H) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (b : Tendsto (fun i => (B i:ℝ)*(D i).q.a) H (𝓝 x))
    (c : Tendsto (fun i => (M i:ℝ)*(D i).q.a) H (𝓝 y))
    (v : ∀ t : SquareTime, |position x y t| < 8*ρ)
    (q : Converges H (fun i => meanAt (D i) (M i) (B i)))
    (h : ∀ z ∈ Strip.band ρ, R.limit z - S.limit z = R.limit 0 - S.limit 0) :
    Set.EqOn R.limit S.limit (Strip.band ρ) := by
  have e : R.limit 0 - S.limit 0 = 0 := by
    apply vanish (D:=D) (M:=M) (B:=B) l r q
    intro t
    have g := two_samples R S l r a b c (v t)
    have m : (↑(position x y t):ℂ) ∈ Strip.band ρ := by simpa [Strip.band] using v t
    rw [h _ m] at g
    exact g
  intro z p
  exact sub_eq_zero.mp ((h z p).trans e)

lemma positions (p : 0 < ρ) (l : 0 < x) (u : x ≤ ρ) (t : SquareTime) :
    |position (x-5*ρ) (5*ρ) t| < 8*ρ := by
  have b (v : UnitTime) : 0 ≤ v.val*(5*ρ) ∧ v.val*(5*ρ) ≤ 5*ρ :=
    ⟨mul_nonneg v.property.1 (by positivity),mul_le_of_le_one_left (by positivity) v.property.2⟩
  unfold position
  rw [abs_lt]
  constructor <;> linarith [b t.1,b t.2]

end YMCS.Marked.OneWidth
end

end

-- OneBoxStarts
section
/-! One prescribed length and a countable set of translation increments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

def start (ρ : ℝ) (q : Mesh 1) (j : ℕ) : ℤ :=
  (thin ρ q j:ℤ) - breadth q ρ

def Data (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ j, AtCenter H D ρ (fun i => start ρ (D i).q j) (fun i => breadth (D i).q ρ)

lemma count_limit (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) :
    Tendsto (fun i => (breadth (D i).q ρ:ℝ)*(D i).q.a) H (𝓝 (5*ρ)) :=
  length_tracks (V:=fun i => (D i).q) a (by positivity)

lemma start_limit (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => (start ρ (D i).q j:ℝ)*(D i).q.a) H
      (𝓝 (Strip.offset ρ j - 5*ρ)) := by
  have t := length_tracks (V:=fun i => (D i).q) a (offset_pos p j).le
  simpa only [start,thin,Int.cast_sub,Int.cast_natCast,sub_mul] using
    t.sub (count_limit (D:=D) p a)

end YMCS.Marked.OneWidth
end

end

-- OneBoxDetermine
section
/-! One fixed physical width determines the complete holomorphic strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

theorem agreement (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (g : Data H D ρ) (C : ℝ) : Coherent H D ρ C := by
  intro V W l r R S
  have b := count_limit (D:=D) p a
  apply one_mean R S l r a (start_limit (D:=D) p a 0) b
    (positions p (offset_pos p 0) (offset_le p 0)) (g 0 0).1
  apply constant_difference p R.cluster.regular S.cluster.regular (offset_tends ρ)
    (Eventually.of_forall fun i => (offset_pos p i).ne')
  apply Eventually.of_forall
  intro j
  have t := offset_pos p j
  have u := offset_le p j
  exact common_difference R S p l r a (start_limit (D:=D) p a j) b
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_of_pos t]; linarith)
    (by rw [abs_of_pos (by positivity)]; linarith) (g j)

theorem one_width [H.NeBot] (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C)
    (g : Data H D ρ) : Nonempty (Realization H D ρ (4*C)) :=
  from_boxes p a h b (agreement p a g _)

end YMCS.Marked.OneWidth
end

end

-- OneBoxSide
section
/-! All side bounds at the chosen count refer to actual nonnegative squares. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

lemma side_low {r : ℕ} {e : (N 2).val = Plane.gap r 0} {β : ℝ} {L : Line N}
    (h : Walk e L 0 (2*(d:ℤ)+1)) (f : Hankel L β k) (a : 0 ≤ β)
    (l : -2*(d:ℤ) ≤ u) (b : u ≤ d) : 0 ≤ smear L β k (box u d) := by
  apply smear_low
  intro i j
  have z := box_fits u d i
  have y := box_fits u d j
  rw [← profile_at f (t:=(box u d).time i+(box u d).time j) rfl]
  exact h.profile_nn f a (by omega) (by omega)

def SideNonnegative (T : Twin n m) (ρ : ℝ) :=
  let d := breadth T.q ρ
  let b := beta 1 T.q.a
  0 ≤ smear T.first b T.k (leftBox d) ∧ 0 ≤ smear T.first b T.k (rightBox d) ∧
  0 ≤ smear T.second b T.k (leftBox d) ∧ 0 ≤ smear T.second b T.k (rightBox d)

theorem side_nonnegative (h : T.sidesFit ρ) : SideNonnegative T ρ := by
  obtain ⟨r,e,t,w⟩ := h
  have a (u : ℤ) := side_low (u:=u) (walking e _ _ _ T.p t) (trajectory_hankel T.q.a (beta 1 T.q.a)
    T.k T.p T.x) (beta_pos T.q).le
  have b (u : ℤ) := side_low (u:=u) (walking e _ _ _ T.s w) (trajectory_hankel T.q.a (beta 1 T.q.a)
    T.k T.s T.y) (beta_pos T.q).le
  exact ⟨a _ le_rfl (by omega),a _ (by omega) le_rfl,b _ le_rfl (by omega),b _ (by omega) le_rfl⟩

end YMCS.Marked.OneWidth
end

end

-- OneBoxPlaces
section
/-! The two words use exactly the same count at every measured position. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

inductive Place
  | base (j : ℕ)
  | once (j h : ℕ)
  | double (j h : ℕ)

def whereAt (ρ : ℝ) (q : Mesh 1) : Place → ℤ
  | .base j => start ρ q j
  | .once j h => start ρ q j + ↑(thin ρ q h+1:ℕ)
  | .double j h => start ρ q j + ↑(thin ρ q h+1:ℕ) + ↑(thin ρ q h+1:ℕ)

def spot (ρ : ℝ) : Place → ℝ
  | .base j => Strip.offset ρ j - 5*ρ
  | .once j h => Strip.offset ρ j - 5*ρ + Strip.offset ρ h
  | .double j h => Strip.offset ρ j - 5*ρ + Strip.offset ρ h + Strip.offset ρ h

lemma spot_range (p : 0 < ρ) (E : Place) : |spot ρ E| ≤ 3*ρ + 2*(5*ρ) := by
  rw [abs_le]
  cases E with
  | base j => simp only [spot]; constructor <;> linarith [offset_pos p j,offset_le p j]
  | once j h | double j h =>
    simp only [spot]
    constructor <;> linarith [offset_pos p j,offset_le p j,offset_pos p h,offset_le p h]

end YMCS.Marked.OneWidth
end

end

-- OneBoxLocations
section
/-! The physical limits of all placements are explicit, including accumulated rounding. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

lemma starts_track (p : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) (E : Place) :
    Tendsto (fun i => (whereAt ρ (U i) E:ℝ)*(U i).a) H (𝓝 (spot ρ E)) := by
  have h (j) := length_tracks (V:=U) a (offset_pos p j).le
  have g := length_tracks (V:=U) a (by positivity : 0 ≤ 5*ρ)
  have t (l) := (h l).add a
  cases E with
  | base j =>
    simpa only [whereAt,spot,start,thin,breadth,Int.cast_sub,Int.cast_natCast,sub_mul]
      using (h j).sub g
  | once j l =>
    simpa only [whereAt,spot,start,thin,breadth,Int.cast_sub,Int.cast_add,Int.cast_one,
      Int.cast_natCast,Nat.cast_succ,sub_mul,add_mul,one_mul,add_zero] using
      ((h j).sub g).add (t l)
  | double j l =>
    simpa only [whereAt,spot,start,thin,breadth,Int.cast_sub,Int.cast_add,Int.cast_one,
      Int.cast_natCast,Nat.cast_succ,sub_mul,add_mul,one_mul,add_zero] using
      (((h j).sub g).add (t l)).add (t l)

end YMCS.Marked.OneWidth
end

end

-- OneBoxWindows
section
/-! Both window lengths approach five times the scale for each fixed placement. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

def firstWindow (ρ : ℝ) (E : Place) (q : Mesh 1) :=
  full (whereAt ρ q E) (breadth q ρ)

def otherWindow (ρ : ℝ) (q : Mesh 1) := full 0 (breadth q ρ)

lemma count_tracks (p : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) :
    Tendsto (fun i => (↑(breadth (U i) ρ+1:ℕ):ℝ)*(U i).a) H (𝓝 (5*ρ)) := by
  simpa only [breadth,Nat.cast_succ,add_mul,one_mul,add_zero] using
    (length_tracks (V:=U) a (by positivity : 0 ≤ 5*ρ)).add a

lemma first_range (p : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) (E : Place) :
    Ranges H U (fun i => firstWindow ρ E (U i)) (3*ρ) (5*ρ) :=
  ⟨⟨_,spot_range p E,starts_track p a E⟩,count_tracks p a⟩

lemma other_range (p : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) :
    Ranges H U (fun i => otherWindow ρ (U i)) (3*ρ) (5*ρ) := by
  refine ⟨⟨0,by rw [abs_zero]; positivity,?_⟩,count_tracks p a⟩
  simp only [otherWindow,full,Int.cast_zero,zero_mul]
  exact tendsto_const_nhds

end YMCS.Marked.OneWidth
end

end

-- OneBoxThree
section
/-! Three nonnegative phase measurements determine the fourth one at exactly the same placement. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

variable {I J : ι → Segment}

def Three (H : Filter ι) (D : ι → Twin n m) (I J : ι → Segment) :=
  Measured H D I J 1 ∧ Measured H D I J (-1) ∧ Measured H D I J Complex.I

lemma phase_relation (T : Twin n m) (I J : Segment) :
    spin T I J (-Complex.I) = spin T I J 1 + spin T I J (-1) - spin T I J Complex.I := by
  simp only [TwoWidths.spin,dual_form,map_neg,map_one,Complex.conj_I]
  linear_combination -2*dual_gram (beta 1 T.q.a) T.k (normal J) (normal J)
    T.second T.second * Complex.I_sq

theorem three_iff : Three H D I J ↔ Phases H D I J := by
  constructor
  · rintro ⟨x,y,z⟩
    refine ⟨x,y,z,?_⟩
    obtain ⟨u,a⟩ := x
    obtain ⟨v,b⟩ := y
    obtain ⟨w,c⟩ := z
    exact ⟨u+v-w,((a.add b).sub c).congr fun i => by
      rw [phase_relation,Complex.sub_re,Complex.add_re]⟩
  exact fun z => ⟨z.1,z.2.1,z.2.2.1⟩

end YMCS.Marked.OneWidth
end

end

-- OneBoxMeasures
section
/-! For every separated split, all requested phase measurements are eventually nonnegative. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

open scoped ComplexOrder

def Measurements (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  (∃ C : ℝ, ∀ᶠ i in H, (D i).four ρ C) ∧
    ∀ E : Place, Three H D (fun i => firstWindow ρ E (D i).q)
      (fun i => otherWindow ρ (D i).q)

lemma room_small (g : available X s (3*ρ)) (p : 0 < ρ) : available X s ρ :=
  fun i => by linarith [g i]

theorem measured_positive (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (E : Place) :
    ∀ᶠ o in evens X, SideNonnegative (S.twin k p o) ρ ∧
      ∀ z : ℂ, 0 ≤ spin (S.twin k p o) (firstWindow ρ E o.grid) (otherWindow ρ o.grid) z := by
  have y := spin_at S.leftArm S.rightArm p h a g (by positivity)
    (first_range (U:=Observation.grid) v (mesh_shrinks X) E)
    (other_range (U:=Observation.grid) v (mesh_shrinks X)) (by linarith) (by linarith) (k:=k)
  exact ((S.fits k p h a v (room_small g v)).mono fun _ t => side_nonnegative t).and y

end YMCS.Marked.OneWidth
end

end

-- OneBoxNeed
section
/-! All side bounds and three-phase limits follow from the original separated product estimates. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

theorem necessary (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ) :
    Measurements (evens X) (S.twin k p) ρ := by
  have l := room_small g v
  obtain ⟨C,c⟩ := (tests_necessary S p w h a l v).1
  constructor
  · refine ⟨16*C,?_⟩
    filter_upwards [S.fits k p h a v l,c] with o d e
    exact Twin.reduce d e
  intro E
  exact three_iff.mpr (phases_necessary S.leftArm S.rightArm p w h a g
    (first_range (U:=Observation.grid) v (mesh_shrinks X) E)
    (other_range (U:=Observation.grid) v (mesh_shrinks X)) (by positivity) (by linarith)
      (by positivity) (by linarith))

lemma means (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (w : Measurements (evens X) (S.twin k p) ρ) (E : Place) :
    Converges (evens X) (fun o => meanAt (S.twin k p o) (breadth (S.twin k p o).q ρ)
      (whereAt ρ (S.twin k p o).q E)) := by
  have t := phase_recovery (three_iff.mp (w.2 E))
    ((measured_positive S k p h a g v E).mono fun _ r => r.2)
  unfold AverageLimit at t
  unfold Converges meanAt
  simpa only [TwoWidths.normal,firstWindow,otherWindow,full,Nat.add_sub_cancel] using t

end YMCS.Marked.OneWidth
end

end

-- OneBoxRebuild
section
/-! Return from the holomorphic strip to the original marked field observation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

theorem analytic_recovery [(evens X).NeBot] (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (w : Measurements (evens X) (S.twin k p) ρ) :
    ∃ C : ℝ, Nonempty (Realization (evens X) (S.twin k p) ρ C) := by
  obtain ⟨C,c⟩ := w.1
  refine ⟨4*C,one_width (D:=S.twin k p) v (mesh_shrinks X)
    (S.fits k p h a v (room_small g v)) c ?_⟩
  intro j t
  have y := means S p h a g v w
  exact ⟨y (.base j),y (.once j t),y (.double j t)⟩

theorem local_recovery (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (w : Measurements (evens X) (S.twin k p) ρ) :
    ∃ z, Tendsto (localRead k p) (evens X) (𝓝 z) := by
  by_cases b : (evens X).NeBot
  · haveI := b
    obtain ⟨C,⟨M⟩⟩ := analytic_recovery S p h a g v w
    have t := center_read (realization_limit M) v
    let l := fun j => p (S.index (.inr j))
    refine ⟨_,(t.const_mul (signs l)⁻¹).congr fun o => ?_⟩
    rw [S.regroup k p o]
    exact (S.twin k p o).read_eq.symm
  exact ⟨0,by rw [not_neBot.mp b]; exact tendsto_bot⟩

end YMCS.Marked.OneWidth
end

end

-- OneBoxCriterion
section
/-! One count per split, three real phases per placement and two side squares per word suffice. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OneWidth
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {ε : ℝ} {B : ι → ℤ} {M : ι → ℕ}

variable {κ : Type*} {K : Filter κ} {f : κ → ι} {t : SquareTime}
variable {A : κ → ℤ} {M' : κ → ℕ} {P' : κ → SquareTime}

variable {V W : Filter ι}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}

def SingleWidth (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ, 0 < ρ ∧
      available X s (3*ρ) ∧ Measurements (evens X) (S.twin k p) ρ

theorem products_one_width (j : ℕ) : SeparatedProducts (j:ℤ) ↔ SingleWidth (j:ℤ) := by
  constructor
  · intro f n _ X h z p
    obtain ⟨s,a,⟨S⟩⟩ := SplitGeometry.position z
    have w : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨r,b,y⟩ := ((available_small h a).and w).exists
    have g : available X s (3*(r/3)) := by rwa [show 3*(r/3)=r by ring]
    exact ⟨s,a,S,r/3,by positivity,g,necessary S p f h a g (by positivity)⟩
  intro f
  apply (stride_all j covers_two).mpr
  intro n d p X h
  suffices y : Good (j:ℤ) X from y p
  apply all_directions h d
  intro Y y q s
  obtain ⟨x,a,S,ρ,v,g,t⟩ := f n d Y y q s
  exact local_recovery S s y a g v t

theorem torus_one_width (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ OneReference (k.natAbs:ℤ) ∧ SingleWidth (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,← products_one_width]
  exact ⟨fun h => ⟨ref_necessary h.1 h.2,h.2⟩,fun h => ⟨ref_sufficient h.1,h.2⟩⟩

end YMCS.Marked.OneWidth
end

end

-- MomentLimitClamp
section
/-! Remove modes above one with a quantitative bound from a later time reading. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

def cap (x : ℝ) : ℝ := min x 1

lemma cap_pos (p : 0 ≤ x) : 0 ≤ cap x := le_min p zero_le_one

lemma cap_error (p : 0 ≤ x) (j k : ℕ) :
    (k:ℝ) * (x^j - (cap x)^j) ≤ x^(j*k) := by
  unfold cap
  rcases le_total x 1 with h|h
  · rw [min_eq_left h,sub_self,mul_zero]
    exact pow_nonneg p _
  rw [min_eq_right h,one_pow,pow_mul]
  have r := one_add_mul_le_pow (show -(2:ℝ) ≤ x^j-1 by linarith [pow_nonneg p j]) k
  rw [add_sub_cancel] at r
  linarith

def capped (s : ListSpectrum) (j : ℕ) :=
  ∑ i, s.weight i * (cap (s.mode i))^j

lemma capped_le (s : ListSpectrum) (j : ℕ) : capped s j ≤ moment s j :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cap_pos (s.positive i)) (min_le_left _ _) j) (s.charge i)

lemma capped_error (s : ListSpectrum) (j k : ℕ) :
    (k:ℝ) * (moment s j - capped s j) ≤ moment s (j*k) := by
  unfold moment capped
  rw [← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cap_error (s.positive _) j k) (s.charge _)

end YMCS.Marked.SlowModes
end

end

-- MomentLimitHigh
section
/-! A high moment rules out any surviving excess from growing modes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

lemma excess_zero (t : ∀ j, Tendsto (fun i => moment (S i) j) H (𝓝 (G j)))
    (b : ∀ j, G j ≤ C) (j : ℕ) :
    Tendsto (fun i => moment (S i) j - capped (S i) j) H (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨k,h⟩ := exists_nat_gt ((C+1)/ε)
  have z := (div_lt_iff₀ p).mp h
  filter_upwards [(t (j*k)).eventually
    (gt_mem_nhds ((b _).trans_lt (lt_add_one C)))] with i v
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (capped_le _ _))]
  exact lt_of_mul_lt_mul_left ((capped_error (S i) j k).trans_lt ((show moment (S i) (j*k)
    < C+1 from v).trans z)) (Nat.cast_nonneg _)

theorem capped_limit (t : ∀ j, Tendsto (fun i => moment (S i) j) H (𝓝 (G j)))
    (b : ∀ j, G j ≤ C) (j : ℕ) :
    Tendsto (fun i => capped (S i) j) H (𝓝 (G j)) := by
  have q := (t j).sub (excess_zero t b j)
  simpa only [sub_sub_cancel,sub_zero] using q

end YMCS.Marked.SlowModes
end

end

-- MomentLimitAtomic
section
/-! Finite nonnegative weights on the compactified unit interval, with the zero atom retained. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

def atomAt (s : ListSpectrum) (i : Fin s.size) : Heat :=
  ⟨cap (s.mode i),cap_pos (s.positive i),min_le_right _ _⟩

def weights (s : ListSpectrum) (i : Fin s.size) := ENNReal.ofReal (s.weight i)

def atomicMeasure (s : ListSpectrum) : FiniteMeasure Heat :=
  ⟨Measure.sum (fun i => weights s i • Measure.dirac (atomAt s i)),by
    constructor
    simp only [Measure.sum_apply _ MeasurableSet.univ,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one,weights]
    exact (hasSum_fintype s.weight).summable.tsum_ofReal_lt_top⟩

lemma read_atomic (s : ListSpectrum) (j : ℕ) :
    heatMoment (atomicMeasure s) j = capped s j := by
  have u := hasSum_integral_sum_dirac (x:=atomAt s) (c:=weights s)
    (f:=fun y : Heat => (y:ℝ)^(j:ℝ)) (fun _ => ENNReal.ofReal_ne_top)
    (hasSum_fintype _).summable
  refine Eq.trans u.tsum_eq.symm ?_
  rw [tsum_fintype]
  simp only [weights,ENNReal.toReal_ofReal (s.charge _),smul_eq_mul,Real.rpow_natCast,
    atomAt,capped]

end YMCS.Marked.SlowModes
end

end

-- MomentLimitSpectral
section
/-! Existence of a finite positive spectral measure for any bounded pointwise limit of lists. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

def Represents (G : ℕ → ℝ) (ν : FiniteMeasure Heat) :=
  ∀ j : ℕ, G j = heatMoment ν j

lemma read_power (ν : FiniteMeasure Heat) (j : ℕ) :
    heatMoment ν j = ∫ x : Heat, (x:ℝ)^j ∂(ν : Measure Heat) := by
  simp only [heatMoment,Real.rpow_natCast]

theorem moment_measure {S : ℕ → ListSpectrum}
    (l : ∀ j, Tendsto (fun i => moment (S i) j) atTop (𝓝 (G j)))
    (b : ∀ j, G j ≤ C) : ∃ ν, Represents G ν := by
  have r (j : ℕ) : Tendsto (fun i => heatMoment (atomicMeasure (S i)) j) atTop (𝓝 (G j)) := by
    simp only [read_atomic]
    exact capped_limit l b _
  let K : ℝ≥0 := ⟨|C|+1,by positivity⟩
  have t : G 0 < (K:ℝ) := (b _).trans_lt
    ((le_abs_self _).trans_lt (lt_add_one _))
  have a : ∀ᶠ i in atTop, (atomicMeasure (S i)).mass ≤ K := by
    filter_upwards [(r 0).eventually (gt_mem_nhds t)] with i v
    have h : heatMoment (atomicMeasure (S i)) (↑(0:ℕ)) < (K:ℝ) := v
    rw [Nat.cast_zero,heat_zero] at h
    exact h.le
  obtain ⟨ν,φ,e,w⟩ := heat_compact (atomicMeasure ∘ S) K a
  exact ⟨ν,fun j => tendsto_nhds_unique ((r j).comp e.tendsto_atTop)
    (heat_continuity (Nat.cast_nonneg j) w)⟩

end YMCS.Marked.SlowModes
end

end

-- MomentLimitDiagonal
section
/-! Select increasingly accurate finite lists from arbitrary refining filters. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

def Expanding (H : Filter ι) (F : ι → ℕ → ℝ) :=
  ∀ n : ℕ, ∀ᶠ i in H, ∃ s : ListSpectrum, ∀ j ≤ n, F i j = moment s j

def Pointwise (H : Filter ι) (F : ι → ℕ → ℝ) (G : ℕ → ℝ) :=
  ∀ j, Tendsto (fun i => F i j) H (𝓝 (G j))

theorem diagonal [H.NeBot] (w : Expanding H F) (l : Pointwise H F G) :
    ∃ S : ℕ → ListSpectrum, ∀ j, Tendsto (fun i => moment (S i) j) atTop (𝓝 (G j)) := by
  have c (n : ℕ) : ∃ s : ListSpectrum, ∀ j ≤ n, dist (moment s j) (G j) < (1/2:ℝ)^n := by
    have a : ∀ᶠ i in H, ∀ j : Fin (n+1), dist (F i j.val) (G j.val) < (1/2:ℝ)^n :=
      eventually_all.mpr fun j => Metric.tendsto_nhds.mp (l _) _ (by positivity)
    obtain ⟨i,⟨s,t⟩,y⟩ := ((w n).and a).exists
    refine ⟨s,fun j g => ?_⟩
    rw [← t j g]
    exact y ⟨j,by omega⟩
  choose S t using c
  refine ⟨S,fun j => Metric.tendsto_nhds.mpr ?_⟩
  intro ε e
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop j,v.eventually (gt_mem_nhds e)] with i p q
  exact (t i j p).trans q

theorem represent_limit [H.NeBot] (w : Expanding H F) (l : Pointwise H F G) (b : ∀ j, G j ≤ C) :
    ∃ ν, Represents G ν := by
  obtain ⟨S,t⟩ := diagonal w l
  exact moment_measure (S:=S) t b

end YMCS.Marked.SlowModes
end

end

-- MomentLimitPaths
section
/-! Reflected diagonal readings with arbitrary sampling stride on actual signed meshes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

open Torus Torus.Rigid Torus.Bridge Shell Refinement
open LinkRP
variable {level : ℤ}

structure Path (n : ℕ) where
  grid : Mesh 1
  labels : Fin n → Label
  sites : Fin n → Site grid.sides
  origin : ℤ
  stride : ℕ

def readings (level : ℤ) (P : Path n) (j : ℕ) : ℂ :=
  response P.grid level P.labels P.sites P.labels P.sites
    (2*P.origin + ↑(P.stride*j:ℕ))

def covers (P : Path n) (j : ℕ) : Prop :=
  ∃ (r : ℕ) (u w : ℤ), (P.grid.sides 2).val = Plane.gap r 0 ∧
    roomFor r P.sites u w ∧ u-w ≤ P.origin ∧
      P.origin + ↑(P.stride*j:ℕ) + 1 ≤ u+w

def powers (s : ListSpectrum) (d : ℕ) : ListSpectrum where
  size := s.size
  weight := s.weight
  mode i := s.mode i ^ d
  charge := s.charge
  positive i := pow_nonneg (s.positive i) _

lemma powers_moment (s : ListSpectrum) (d j : ℕ) :
    CutSpectra.moment (powers s d) j = CutSpectra.moment s (d*j) := by
  simp only [CutSpectra.moment,powers,pow_mul]
  rfl

theorem path_measurement (level : ℤ) {P : Path n} (a : covers P d) :
    ∃ s : ListSpectrum, ∀ j ≤ d, readings level P j = (CutSpectra.moment s j:ℂ) := by
  obtain ⟨r,u,w,e,t,b,v⟩ := a
  obtain ⟨s,m⟩ := clover_spectrum level P.labels e t b v
  refine ⟨powers s P.stride,fun j l => ?_⟩
  rw [powers_moment]
  exact m _ (by have := Nat.mul_le_mul_left P.stride l; omega)

end YMCS.Marked.SlowModes
end

end

-- MomentLimitClovers
section
/-! An infinite time limit of signed normalized reflected clovers has a positive moment measure. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

open Torus Torus.Rigid Torus.Bridge Shell Refinement
open LinkRP
variable {level : ℤ}

variable {P : ι → Path n} {A : ℕ → ℂ}

def Long (H : Filter ι) (P : ι → Path n) := ∀ d, ∀ᶠ i in H, covers (P i) d

def takesLimit (H : Filter ι) (level : ℤ) (P : ι → Path n) (A : ℕ → ℂ) :=
  ∀ j, Tendsto (fun i => readings level (P i) j) H (𝓝 (A j))

theorem expanding_path (level : ℤ) (a : Long H P) :
    Expanding H (fun i j => (readings level (P i) j).re) := by
  intro d
  filter_upwards [a d] with i h
  obtain ⟨s,t⟩ := path_measurement level h
  exact ⟨s,fun j g => by rw [t j g,Complex.ofReal_re]⟩

lemma real_path [H.NeBot] (a : Long H P) (l : takesLimit H level P A) (j : ℕ) :
    ((A j).re:ℂ) = A j := by
  have c := ((Complex.continuous_re.tendsto _).comp (l j)).ofReal
  apply tendsto_nhds_unique_of_eventuallyEq c (l j)
  filter_upwards [a j] with i h
  obtain ⟨s,t⟩ := path_measurement level h
  simp only [Function.comp_apply,t j le_rfl,Complex.ofReal_re]

theorem signed_spectrum [H.NeBot] (a : Long H P) (l : takesLimit H level P A)
    (b : ∀ j, (A j).re ≤ C) :
    ∃ ν : FiniteMeasure Heat, ∀ j : ℕ, A j = (heatMoment ν j:ℂ) := by
  obtain ⟨ν,t⟩ := represent_limit (expanding_path level a)
    (G:=fun j => (A j).re) (fun j => (Complex.continuous_re.tendsto _).comp (l j)) b
  refine ⟨ν,fun j => ?_⟩
  rw [← t j,real_path a l]

end YMCS.Marked.SlowModes
end

end

-- MomentLimitTimes
section
/-! All moving physical times and the removal of growing modes on a vanishing grid. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

def Matches (H : Filter ι) (a : ι → ℝ) (F : ι → ℕ → ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ j : ι → ℕ, Tendsto (fun i => (j i:ℝ)*a i) H (𝓝 t) →
    Tendsto (fun i => F i (j i)) H (𝓝 (R t))

def asMoments (S : ι → ListSpectrum) (i : ι) (j : ℕ) := moment (S i) j

lemma multiple_time {j : ι → ℕ} (e : Tendsto (fun i => (j i:ℝ)*a i) H (𝓝 t)) (k : ℕ) :
    Tendsto (fun i => (↑(j i*k:ℕ):ℝ)*a i) H (𝓝 (t*k)) := by
  simpa only [Nat.cast_mul,mul_right_comm _ (↑k:ℝ)] using e.mul_const (k:ℝ)

theorem cap_moving (h : Matches H a (asMoments S) R) (b : ∀ t, 0 ≤ t → R t ≤ C)
    (p : 0 ≤ t) {j : ι → ℕ} (e : Tendsto (fun i => (j i:ℝ)*a i) H (𝓝 t)) :
    Tendsto (fun i => capped (S i) (j i)) H (𝓝 (R t)) := by
  have z : Tendsto (fun i => moment (S i) (j i) - capped (S i) (j i)) H (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε v
    obtain ⟨k,l⟩ := exists_nat_gt ((C+1)/ε)
    have y := h (t*k) (by positivity) (fun i => j i*k) (multiple_time e k)
    filter_upwards [y.eventually
      (gt_mem_nhds ((b _ (by positivity)).trans_lt (lt_add_one C)))] with i u
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (capped_le _ _))]
    exact lt_of_mul_lt_mul_left ((capped_error (S i) (j i) k).trans_lt
      ((show moment (S i) (j i*k) < C+1 from u).trans ((div_lt_iff₀ v).mp l))) (Nat.cast_nonneg _)
  simpa only [asMoments,sub_sub_cancel,sub_zero] using (h t p j e).sub z

end YMCS.Marked.SlowModes
end

end

-- MomentLimitPhysical
section
/-! Use the unit-physical-time contraction as the compact spectral variable. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

lemma atomic_real (s : ListSpectrum) (t : ℝ) :
    heatMoment (atomicMeasure s) t = ∑ i, s.weight i * (cap (s.mode i))^t := by
  have u := hasSum_integral_sum_dirac (x:=atomAt s) (c:=weights s)
    (f:=fun y : Heat => (y:ℝ)^t) (fun _ => ENNReal.ofReal_ne_top)
    (hasSum_fintype _).summable
  refine Eq.trans u.tsum_eq.symm ?_
  rw [tsum_fintype]
  simp only [weights,ENNReal.toReal_ofReal (s.charge _),smul_eq_mul,atomAt]

def physicalList (s : ListSpectrum) (u : ℝ) : ListSpectrum where
  size := s.size
  weight := s.weight
  mode i := (cap (s.mode i))^u⁻¹
  charge := s.charge
  positive i := Real.rpow_nonneg (cap_pos (s.positive i)) _

def law (s : ListSpectrum) (u : ℝ) := atomicMeasure (physicalList s u)

theorem law_real (s : ListSpectrum) (p : 0 < u) (t : ℝ) :
    heatMoment (law s u) t = ∑ i, s.weight i * (cap (s.mode i))^(t/u) := by
  rw [law,atomic_real]
  change ∑ i, s.weight i * (cap ((cap (s.mode i))^u⁻¹))^t = _
  apply sum_congr rfl
  intro i _
  have q := cap_pos (s.positive i)
  have e : cap ((cap (s.mode i))^u⁻¹) = (cap (s.mode i))^u⁻¹ :=
    min_eq_left (Real.rpow_le_one q (min_le_right _ _) (by positivity))
  rw [e,← Real.rpow_mul q,div_eq_mul_inv,mul_comm u⁻¹]

end YMCS.Marked.SlowModes
end

end

-- MomentLimitBounds
section
/-! Bracket every physical time by its two neighboring contracted moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

lemma law_between (s : ListSpectrum) (p : 0 < u) (q : 0 ≤ t) :
    capped s (⌊t/u⌋₊+1) ≤ heatMoment (law s u) t ∧
    heatMoment (law s u) t ≤ capped s ⌊t/u⌋₊ := by
  have z := div_nonneg q p.le
  rw [law_real s p]
  constructor
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (s.charge i)
    rw [← Real.rpow_natCast,Nat.cast_add,Nat.cast_one]
    exact Real.rpow_le_rpow_of_exponent_ge' (cap_pos (s.positive _)) (min_le_right _ _) z
      (Nat.lt_floor_add_one _).le
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (s.charge i)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (cap_pos (s.positive _)) (min_le_right _ _)
    (Nat.cast_nonneg _) (Nat.floor_le z)

lemma step_tracks (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0)) (q : 0 ≤ t) :
    Tendsto (fun i => (⌊t/a i⌋₊:ℝ)*a i) H (𝓝 t) := by
  apply SplitGeometry.floor_tracks (fun i => div_nonneg q (p i).le) (fun i => (p i).le) e
  exact tendsto_const_nhds.congr fun i => (div_mul_cancel₀ t (p i).ne').symm

theorem law_tracks (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (h : Matches H a (asMoments S) R) (b : ∀ t, 0 ≤ t → R t ≤ C) (q : 0 ≤ t) :
    Tendsto (fun i => heatMoment (law (S i) (a i)) t) H (𝓝 (R t)) := by
  have f := step_tracks p e q
  have g : Tendsto (fun i => (↑(⌊t/a i⌋₊+1:ℕ):ℝ)*a i) H (𝓝 t) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_zero] using f.add e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (cap_moving h b q g)
    (cap_moving h b q f) (fun i => (law_between _ (p i) q).1) (fun i => (law_between _ (p i) q).2)

end YMCS.Marked.SlowModes
end

end

-- MomentLimitCompact
section
/-! Select a single positive measure for the full continuum of time arguments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

def Realizes (R : ℝ → ℝ) (ν : FiniteMeasure Heat) := ∀ t, 0 ≤ t → R t = heatMoment ν t

lemma spectral_compact [H.NeBot] {V : ι → FiniteMeasure Heat}
    (h : ∀ t, 0 ≤ t → Tendsto (fun i => heatMoment (V i) t) H (𝓝 (R t))) :
    ∃ ν, Realizes R ν := by
  let U := Ultrafilter.of H
  have u : (U:Filter ι) ≤ H := Ultrafilter.of_le H
  let K := (R 0+1).toNNReal
  have a : {μ : FiniteMeasure Heat | μ.mass ≤ K} ∈ U.map V := by
    change ∀ᶠ i in (U:Filter ι), (V i).mass ≤ K
    filter_upwards [((h 0 le_rfl).mono_left u).eventually (gt_mem_nhds
      (show R 0 < R 0 + 1 by linarith))] with i hi
    rw [heat_zero] at hi
    exact NNReal.coe_le_coe.mp (hi.le.trans (Real.le_coe_toNNReal _))
  obtain ⟨v,_,g⟩ := (isCompact_setOf_finiteMeasure_le_of_compactSpace Heat K).ultrafilter_le_nhds' _ a
  have f : Tendsto V (U:Filter ι) (𝓝 v) := g
  refine ⟨v,fun t q => tendsto_nhds_unique ((h t q).mono_left u) ?_⟩
  let w : C(Heat,ℝ) := ⟨fun x => (x:ℝ)^t,(Real.continuous_rpow_const q).comp continuous_subtype_val⟩
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp f)
    (BoundedContinuousFunction.mkOfCompact w)

theorem continuum_spectrum [H.NeBot] (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (h : Matches H a (asMoments S) R) (b : ∀ t, 0 ≤ t → R t ≤ C) :
    ∃ ν, Realizes R ν :=
  spectral_compact (V:=fun i => law (S i) (a i)) fun _ q => law_tracks p e h b q

end YMCS.Marked.SlowModes
end

end

-- MomentLimitHorizon
section
/-! Transfer moving measurements on any growing physical interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

def Recedes (H : Filter ι) (a : ι → ℝ) (L : ι → ℕ) :=
  Tendsto (fun i => (L i:ℝ)*a i) H atTop

lemma Recedes.within (v : Recedes H a L) (p : ∀ i, 0 < a i)
    {j : ι → ℕ} (l : Tendsto (fun i => (j i:ℝ)*a i) H (𝓝 t)) :
    ∀ᶠ i in H, j i ≤ L i := by
  filter_upwards [l.eventually (gt_mem_nhds (show t < t+1 by linarith)),
    (show Tendsto _ _ _ from v).eventually (eventually_ge_atTop (t+1))] with i h k
  have b : (j i:ℝ) ≤ L i := le_of_mul_le_mul_right (h.le.trans k) (p i)
  exact_mod_cast b

lemma Recedes.transfer (v : Recedes H a L) (p : ∀ i, 0 < a i) (h : Matches H a F R)
    (q : ∀ᶠ i in H, ∀ j ≤ L i, F i j = moment (S i) j) :
    Matches H a (asMoments S) R := by
  intro t g j l
  apply (h t g j l).congr'
  filter_upwards [q,v.within p l] with i y z
  exact y _ z

end YMCS.Marked.SlowModes
end

end

-- MomentLimitSelection
section
/-! Select a slowly growing accuracy index along an arbitrary refining filter. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

lemma select_slowly (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    {Pred : ι → ℕ → Prop} (h : ∀ j, ∀ᶠ i in H, Pred i j) :
    ∃ N : ι → ℕ, Tendsto N H atTop ∧ ∀ᶠ i in H, Pred i (N i) := by
  have f : Tendsto a H (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨e,.of_forall p⟩
  have z : Tendsto (fun i => ⌊(a i)⁻¹⌋₊) H atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp f)
  refine ⟨fun i => Nat.findGreatest (Pred i) ⌊(a i)⁻¹⌋₊,tendsto_atTop.mpr fun j => ?_,?_⟩
  · filter_upwards [z.eventually (eventually_ge_atTop j),h j] with i k s
    exact Nat.le_findGreatest k s
  filter_upwards [h 0] with i s
  exact Nat.findGreatest_spec (Nat.zero_le _) s

lemma approx_tracks {N : ι → ℕ} (q : Tendsto N H atTop) {g f : ι → ℝ}
    (z : Tendsto f H (𝓝 u))
    (l : ∀ᶠ i in H, dist (g i) (f i) < 1 / ((N i:ℝ)+1)) :
    Tendsto g H (𝓝 u) := by
  have k : Tendsto (fun i => 1 / ((N i:ℝ)+1)) H (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp q
  have d := squeeze_zero' (.of_forall fun _ => dist_nonneg) (l.mono fun _ h => h.le) k
  exact z.congr_dist (by simpa only [dist_comm] using d)

end YMCS.Marked.SlowModes
end

end

-- MomentLimitClosure
section
/-! Moving-grid convergence closes the graph of the limit at every finite time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

theorem Matches.closed [H.NeBot] (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (h : Matches H a F R) {b : ℕ → ℝ} (q : ∀ j, 0 ≤ b j)
    (z : Tendsto b atTop (𝓝 t)) (l : Tendsto (R ∘ b) atTop (𝓝 u)) : R t = u := by
  let j (i : ι) (n : ℕ) := ⌊b n/a i⌋₊
  have y (n : ℕ) : ∀ᶠ i in H, dist ((j i n:ℝ)*a i) (b n) < 1 / ((n:ℝ)+1) ∧
      dist (F i (j i n)) (R (b n)) < 1 / ((n:ℝ)+1) := by
    have v := step_tracks p e (q n)
    exact (Metric.tendsto_nhds.mp v _ (by positivity)).and
      (Metric.tendsto_nhds.mp (h _ (q n) (fun i => j i n) v) _ (by positivity))
  obtain ⟨N,r,d⟩ := select_slowly p e y
  have m : Tendsto (fun i => (j i (N i):ℝ)*a i) H (𝓝 t) :=
    approx_tracks r (z.comp r) (d.mono fun _ hd => hd.1)
  exact tendsto_nhds_unique (h _ (ge_of_tendsto z (.of_forall q)) (fun i => j i (N i)) m)
    (approx_tracks r (l.comp r) (d.mono fun _ hd => hd.2))

end YMCS.Marked.SlowModes
end

end

-- MomentLimitContact
section
/-! Moving-time convergence removes the zero-mode contact without a backward time margin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

variable {a : ι → ℝ} {L : ι → ℕ} {t u v : ℝ} {R : ℝ → ℝ}

theorem Matches.no_contact [H.NeBot] (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (h : Matches H a F R) (d : Realizes R ν) :
    (ν : Measure Heat).real aliveᶜ = 0 ∧ Laplace (spectral ν : Measure ℝ) R := by
  let b (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have g (j : ℕ) : 0 < b j := by unfold b; positivity
  have z : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have r : Tendsto b atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨z,.of_forall g⟩
  have k : R 0 = physical ν 0 := by
    apply h.closed p e (fun j => (g j).le) z
    exact ((physical_right ν).comp r).congr fun j => (d _ (g j).le).symm
  refine ⟨by linarith only [k,d 0 le_rfl,mass_contact ν],(spectral_laplace ν).positive,?_⟩
  intro s hs
  rcases hs.eq_or_lt with y|q
  · subst s; exact k
  exact (d s q.le).trans (positive_time ν q)

end YMCS.Marked.SlowModes
end

end

-- MomentLimitSchedule
section
/-! Use the physical mesh spacing times the declared sampling stride. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

open Torus Torus.Rigid Torus.Bridge Shell Refinement
open LinkRP
variable {level : ℤ}

variable {P : ι → Path n} {B : ℝ → ℂ} {L : ι → ℕ} {t : ℝ}

def spacing (p : Path n) : ℝ := (p.stride:ℝ)*p.grid.a

structure Exhausts (H : Filter ι) (P : ι → Path n) (L : ι → ℕ) : Prop where
  pos : ∀ i, 0 < spacing (P i)
  fine : Tendsto (fun i => spacing (P i)) H (𝓝 0)
  length : Recedes H (fun i => spacing (P i)) L
  room : ∀ᶠ i in H, covers (P i) (L i)

def Observes (H : Filter ι) (level : ℤ) (P : ι → Path n) (B : ℝ → ℂ) :=
  ∀ t : ℝ, 0 ≤ t → ∀ j : ι → ℕ, Tendsto (fun i => (j i:ℝ)*spacing (P i)) H (𝓝 t) →
    Tendsto (fun i => readings level (P i) (j i)) H (𝓝 (B t))

theorem select_lists (level : ℤ) (r : ∀ᶠ i in H, covers (P i) (L i)) :
    ∃ S : ι → ListSpectrum, ∀ᶠ i in H, ∀ j ≤ L i, readings level (P i) j = (moment (S i) j:ℂ) := by
  have c (i : ι) : ∃ s : ListSpectrum, covers (P i) (L i) →
      ∀ j ≤ L i, readings level (P i) j = (moment s j:ℂ) := by
    by_cases h : covers (P i) (L i)
    · obtain ⟨s,e⟩ := path_measurement level h
      exact ⟨s,fun _ => e⟩
    exact ⟨⟨0,fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl⟩,fun t => (h t).elim⟩
  choose S q using c
  exact ⟨S,r.mono q⟩

end YMCS.Marked.SlowModes
end

end

-- MomentLimitResult
section
/-! A positive energy measure, including time zero, for bounded limits of signed clover words. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.SlowModes
open CutSpectra


variable {s : ListSpectrum} {x y C K : ℝ} {j k d n m : ℕ}
variable {ι : Type*} {H : Filter ι} {F : ι → ℕ → ℝ} {G : ℕ → ℝ}

variable {S : ι → ListSpectrum}

open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
variable {ν : FiniteMeasure Heat}

open Torus Torus.Rigid Torus.Bridge Shell Refinement
open LinkRP
variable {level : ℤ}

variable {P : ι → Path n} {B : ℝ → ℂ} {L : ι → ℕ} {t : ℝ}

lemma Observes.real [H.NeBot] (a : Exhausts H P L) (h : Observes H level P B)
    (p : 0 ≤ t) : ((B t).re:ℂ) = B t := by
  have e := step_tracks a.pos a.fine p
  have v := h t p _ e
  apply tendsto_nhds_unique_of_eventuallyEq
    (((Complex.continuous_re.tendsto _).comp v).ofReal) v
  filter_upwards [a.room,a.length.within a.pos e] with i r k
  obtain ⟨s,g⟩ := path_measurement level r
  simp only [Function.comp_apply,g _ k,Complex.ofReal_re]

theorem signed_continuum [H.NeBot] (a : Exhausts H P L) (h : Observes H level P B)
    (b : ∀ t, 0 ≤ t → (B t).re ≤ C) :
    ∃ ν : FiniteMeasure Heat, (∀ t, 0 ≤ t → B t = (heatMoment ν t:ℂ)) ∧
      (ν : Measure Heat).real aliveᶜ = 0 ∧
      Laplace (spectral ν : Measure ℝ) (fun t => (B t).re) := by
  obtain ⟨S,k⟩ := select_lists level a.room
  have g : Matches H (fun i => spacing (P i)) (fun i j => (readings level (P i) j).re)
      (fun t => (B t).re) :=
    fun t p j e => (Complex.continuous_re.tendsto _).comp (h t p j e)
  have z := a.length.transfer (S:=S) a.pos g (k.mono fun _ u j l => by rw [u j l,Complex.ofReal_re])
  obtain ⟨ν,d⟩ := continuum_spectrum a.pos a.fine z b
  refine ⟨ν,fun t q => ?_,g.no_contact a.pos a.fine d⟩
  exact (h.real a q).symm.trans (congrArg Complex.ofReal (d t q))

end YMCS.Marked.SlowModes
end

end

-- GapProbeScalar
section
/-! A late second difference controls growing modes even when individual eigenvalues exceed one. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

def bump (x : ℝ) (m : ℕ) := x^m * (1-x)^2

lemma overshoot (h : 1 ≤ x) (j : ℕ) :
    x^j - 1 ≤ (j:ℝ)*(x-1)*x^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have z : (j:ℝ)*(x-1)*x^j ≤ (j:ℝ)*(x-1)*x^(j+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.le_succ _))
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h))
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (Nat.le_succ j)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ]
    simp only [pow_succ] at z v ⊢
    linarith only [ih,z,v]

lemma young_bound (p : 0 < ε) (x y : ℝ) :
    x*y ≤ ε + (x^2/ε)*y^2 := by
  field_simp
  nlinarith [sq_nonneg (x*y-ε),sq_nonneg (x*y)]

end YMCS.Marked.ObservableGap
end

end

-- GapProbeGrowth
section
/-! Convert a late curvature to an earlier uniform upper bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

lemma bounded_early (p : 0 ≤ x) (b : 2*j ≤ m) :
    x^j ≤ 2 + (j:ℝ)^2 * bump x m := by
  rcases le_total x 1 with h|h
  · have a : 0 ≤ bump x m := by unfold bump; positivity
    linarith only [pow_le_one₀ p h (n:=j),mul_nonneg (sq_nonneg (j:ℝ)) a]
  have q := young_bound (by norm_num : (0:ℝ) < 1) (j:ℝ) ((x-1)*x^j)
  have e : ((x-1)*x^j)^2 ≤ bump x m := by
    rw [mul_pow,← pow_mul,Nat.mul_comm j,mul_comm,show (x-1)^2 = (1-x)^2 by ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h b) (sq_nonneg _)
  rw [div_one] at q
  linarith only [overshoot h j,q,mul_le_mul_of_nonneg_left e (sq_nonneg (j:ℝ))]

lemma small_difference (p : 0 ≤ x) (h : x ≤ 1) (n k : ℕ) :
    x^(n+1) - x^(k+1) ≤ ((k:ℝ)+1)*(1-x) := by
  have v := one_add_mul_le_pow (show -(2:ℝ) ≤ x-1 by linarith) (k+1)
  rw [add_sub_cancel,Nat.cast_succ] at v
  linarith only [v,pow_le_one₀ p h (n:=n+1)]

end YMCS.Marked.ObservableGap
end

end

-- GapProbeComparison
section
/-! Separate an arbitrary low-mode part from the cost of the late reading. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

lemma compare_modes (p : 0 ≤ x) (q : 0 < φ) (e : 0 < ε) (r : n ≤ k) (m : ℕ) :
    x^(n+1) - x^(k+1) ≤ φ^n*x + ε + (((k:ℝ)+1)^2/ε) * (bump x m / φ^m) := by
  have a : 0 ≤ bump x m := by unfold bump; positivity
  have c : 0 ≤ (((k:ℝ)+1)^2/ε) * (bump x m / φ^m) := by positivity
  rcases le_total x φ with h|h
  · have t : x^(n+1) ≤ φ^n*x := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h _) p
    linarith only [e,t,c,pow_nonneg p (k+1)]
  rcases le_total 1 x with u|u
  · exact le_trans (sub_nonpos.mpr (pow_le_pow_right₀ u (Nat.add_le_add_right r 1))) (by positivity)
  have l : (1-x)^2 ≤ bump x m / φ^m := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ q.le h _) (sq_nonneg _)
  have v := mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ ((k:ℝ)+1)^2/ε)
  linarith only [v,small_difference p u n k,young_bound e ((k:ℝ)+1) (1-x),
    mul_nonneg (pow_nonneg q.le n) p]

end YMCS.Marked.ObservableGap
end

end

-- GapProbeCurvature
section
/-! The vacuum drops out of a three-reading second difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

def curve (F : ℕ → ℝ) (m : ℕ) := F m - 2*F (m+1) + F (m+2)

theorem curve_modes (s : ListSpectrum) (m : ℕ) :
    curve (moment s) m = ∑ i, s.weight i * bump (s.mode i) m := by
  unfold curve moment
  rw [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [bump,pow_add,pow_succ]
  ring

lemma curve_positive (s : ListSpectrum) (m : ℕ) : 0 ≤ curve (moment s) m := by
  rw [curve_modes]
  exact sum_nonneg fun i _ => mul_nonneg (s.charge _) (mul_nonneg (pow_nonneg (s.positive i) _)
    (sq_nonneg _))

theorem early_bound (s : ListSpectrum) (l : 2*j ≤ m) :
    moment s j ≤ 2 * moment s 0 + (j:ℝ)^2 * curve (moment s) m := by
  rw [curve_modes]
  unfold moment
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simpa only [mul_add,pow_zero,mul_one,one_mul,mul_left_comm,mul_comm,mul_assoc] using
    mul_le_mul_of_nonneg_left (bounded_early (s.positive i) l) (s.charge i)

end YMCS.Marked.ObservableGap
end

end

-- GapProbeSampling
section
/-! Two deterministic comparisons for a positive finite list. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

theorem sample_bound (s : ListSpectrum) (q : 0 < φ) (e : 0 < ε) (r : n ≤ k) (m : ℕ) :
    moment s (n+1) - moment s (k+1) ≤ φ^n * moment s 1 + ε * moment s 0 +
      (((k:ℝ)+1)^2/ε) * (curve (moment s) m / φ^m) := by
  rw [curve_modes]
  unfold moment
  rw [← sum_sub_distrib,Finset.sum_div,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have u := mul_le_mul_of_nonneg_left (compare_modes (s.positive i) q e r m) (s.charge i)
  simp only [pow_zero,pow_one]
  convert u using 1 <;> ring

lemma between (s : ListSpectrum) (l : k ≤ d) :
    moment s k ≤ moment s 0 + moment s d := by
  unfold moment
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,pow_zero]
  apply mul_le_mul_of_nonneg_left _ (s.charge i)
  rcases le_total (s.mode i) 1 with h|h
  · exact (pow_le_one₀ (s.positive _) h).trans (le_add_of_nonneg_right (pow_nonneg (s.positive _) _))
  exact (pow_le_pow_right₀ h l).trans (le_add_of_nonneg_left zero_le_one)

end YMCS.Marked.ObservableGap
end

end

-- GapProbeTerminal
section
/-! Only one distant second difference is bounded on each sufficiently fine mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

structure Terminal (H : Filter ι) (S : ι → ListSpectrum) (M : ι → ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  lt : θ < 1
  late : Tendsto M H atTop
  bound : ∃ C : ℝ, ∀ᶠ i in H, curve (moment (S i)) (M i) ≤ C * θ^(M i)

lemma Terminal.shrink (w : Terminal H S M θ) (h : θ < φ) :
    Tendsto (fun i => curve (moment (S i)) (M i) / φ^(M i)) H (𝓝 0) := by
  have f := w.pos.trans h
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg w.pos.le f.le)
    ((div_lt_one f).mpr h)
  obtain ⟨C,l⟩ := w.bound
  have z := (t.comp w.late).const_mul C
  rw [mul_zero] at z
  apply squeeze_zero' (.of_forall fun i => div_nonneg (curve_positive _ _) (by positivity)) _ z
  filter_upwards [l] with i k
  simpa only [Function.comp_apply,div_pow,mul_div_assoc] using
    div_le_div_of_nonneg_right k (pow_nonneg f.le (M i))

lemma Terminal.bounded [H.NeBot] (w : Terminal H S M θ) (t : Pointwise H (asMoments S) F)
    (j : ℕ) : F j ≤ 2*F 0 := by
  have l : Tendsto (fun i => curve (moment (S i)) (M i)) H (𝓝 0) := by
    simpa only [one_pow,div_one] using w.shrink w.lt
  have v := ((t 0).const_mul 2).add (l.const_mul ((j:ℝ)^2))
  rw [mul_zero,add_zero] at v
  apply le_of_tendsto_of_tendsto (t j) v
  filter_upwards [w.late.eventually (eventually_ge_atTop (2*j))] with i p
  exact early_bound (S i) p

end YMCS.Marked.ObservableGap
end

end

-- GapProbeRate
section
/-! The limiting rate can be taken at the endpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

lemma Terminal.relaxed [H.NeBot] (w : Terminal H S M θ)
    (t : Pointwise H (asMoments S) F) (r : n ≤ k) (e : 0 < ε) :
    F (n+1) - F (k+1) ≤ (θ+ε)^n * F 1 + ε * F 0 := by
  have v := (((t 1).const_mul ((θ+ε)^n)).add ((t 0).const_mul ε)).add
    ((w.shrink (lt_add_of_pos_right _ e)).const_mul (((k:ℝ)+1)^2/ε))
  rw [mul_zero,add_zero] at v
  apply le_of_tendsto_of_tendsto ((t _).sub (t _)) v
  exact .of_forall fun i => sample_bound _ (add_pos w.pos e) e r _

theorem Terminal.rate [H.NeBot] (w : Terminal H S M θ)
    (t : Pointwise H (asMoments S) F) (r : n ≤ k) :
    F (n+1) - F (k+1) ≤ θ^n * F 1 := by
  have a : Tendsto (fun ε : ℝ => (θ+ε)^n * F 1 + ε * F 0) (𝓝[>] 0)
      (𝓝 ((θ+0)^n * F 1 + 0 * F 0)) := by
    have v : Continuous (fun ε : ℝ => (θ+ε)^n * F 1 + ε * F 0) := by fun_prop
    exact (v.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  rw [add_zero,zero_mul,add_zero] at a
  apply ge_of_tendsto a
  filter_upwards [self_mem_nhdsWithin] with ε e
  exact w.relaxed t r e

end YMCS.Marked.ObservableGap
end

end

-- GapProbeEnergy
section
/-! Exclude slow positive energies in any matching representation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

lemma decreasing (w : Laplace ρ R) {t u : ℝ} (p : 0 ≤ t) (h : t ≤ u) : R u ≤ R t := by
  rw [w.rep _ p,w.rep _ (p.trans h)]
  apply integral_mono_ae (w.finite (p.trans h)) (w.finite p)
  filter_upwards [w.positive] with x q
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) q)

omit [IsFiniteMeasure ρ] in
lemma signal_nonneg (w : Laplace ρ R) {t : ℝ} (p : 0 ≤ t) : 0 ≤ R t := by
  rw [w.rep _ p]
  exact integral_nonneg fun x => (exp_pos _).le

theorem Terminal.exclusion [H.NeBot] (w : Terminal H S M (exp (-μ)))
    (t : Pointwise H (asMoments S) (fun j => R j)) (l : Laplace ρ R) :
    ρ (Set.Ioo 0 μ) = 0 := by
  apply l.samples_iff.mp
  intro n k
  rcases le_total n k with r|r
  · simpa only [Nat.cast_add,Nat.cast_one,← exp_nat_mul,mul_neg,neg_mul] using w.rate t r
  refine le_trans (sub_nonpos.mpr (decreasing l (by positivity) ?_))
    (mul_nonneg (exp_pos _).le (signal_nonneg l zero_le_one))
  exact add_le_add_left (Nat.cast_le.mpr r) _

end YMCS.Marked.ObservableGap
end

end

-- GapProbeGrid
section
/-! Take the floor of a unit physical time separately on each mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}
def unitGrid (a : ι → ℝ) (i : ι) := ⌊1/a i⌋₊

def units (S : ι → ListSpectrum) (a : ι → ℝ) (i : ι) := powers (S i) (unitGrid a i)

lemma units_track (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => (↑(unitGrid a i*j:ℕ):ℝ)*a i) H (𝓝 (j:ℝ)) := by
  simpa only [one_mul,unitGrid] using multiple_time (step_tracks p e zero_le_one) j

lemma sampled (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (v : Matches H a (asMoments S) R) :
    Pointwise H (asMoments (units S a)) (fun j => R j) := by
  intro j
  exact (v _ (Nat.cast_nonneg j) _ (units_track p e j)).congr fun i =>
    (powers_moment (S i) (unitGrid a i) j).symm

theorem upper [H.NeBot] (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (v : Matches H a (asMoments S) R) (w : Terminal H (units S a) M θ)
    {t : ℝ} (q : 0 ≤ t) : R t ≤ 3 * R 0 := by
  obtain ⟨j,l⟩ := exists_nat_gt t
  have f := step_tracks p e q
  have g := units_track p e j
  have u := v _ q _ f
  have z := v 0 le_rfl (fun _ => 0) (by simp)
  have r : R t ≤ R 0 + R j := by
    apply le_of_tendsto_of_tendsto u (z.add (v _ (Nat.cast_nonneg j) _ g))
    filter_upwards [f.eventually_lt g l] with i b
    apply between
    have k := le_of_mul_le_mul_right b.le (p i)
    exact_mod_cast k
  have d := w.bounded (sampled p e v) j
  simp only [Nat.cast_zero] at d
  linarith only [r,d]

end YMCS.Marked.ObservableGap
end

end

-- GapProbeTest
section
/-! The criterion involves the actual real parts of three signed readings at the late end. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {level : ℤ}

def steps (P : ι → SlowModes.Path d) (i : ι) := spacing (P i)

def probe (level : ℤ) (P : ι → SlowModes.Path d) (i : ι) (j : ℕ) :=
  (readings level (P i) (unitGrid (steps P) i*j)).re

structure LateTest (H : Filter ι) (level : ℤ) (P : ι → SlowModes.Path d)
    (L : ι → ℕ) (μ : ℝ) : Prop where
  witness : ∃ (M : ι → ℕ) (C : ℝ), Tendsto M H atTop ∧
    ∀ᶠ i in H, unitGrid (steps P) i*(M i+2) ≤ L i ∧
      curve (probe level P i) (M i) ≤ C * (exp (-μ))^(M i)

def TraceLaw (B : ℝ → ℂ) (μ : ℝ) :=
  ∃ ρ : FiniteMeasure ℝ, Laplace (ρ : Measure ℝ) (fun t => (B t).re) ∧
    (ρ : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧ ∀ t, 0 ≤ t → ((B t).re:ℂ) = B t

lemma probe_limit (u : Exhausts H P L) (v : Observes H level P B) :
    Pointwise H (probe level P) (fun j => (B j).re) := by
  intro j
  exact (Complex.continuous_re.tendsto _).comp (v _ (Nat.cast_nonneg j) _
    (units_track u.pos u.fine j))

lemma select_exact (u : Exhausts H P L) (v : Observes H level P B) :
    ∃ S : ι → ListSpectrum, Matches H (steps P) (asMoments S) (fun t => (B t).re) ∧
      ∀ᶠ i in H, ∀ j ≤ L i, readings level (P i) j = (moment (S i) j:ℂ) := by
  obtain ⟨S,h⟩ := select_lists level u.room
  have r : Matches H (steps P) (fun i j => (readings level (P i) j).re) (fun t => (B t).re) :=
    fun t p j e => (Complex.continuous_re.tendsto _).comp (v t p j e)
  exact ⟨S,u.length.transfer u.pos r (h.mono fun _ y j l => by rw [y _ l,Complex.ofReal_re]),h⟩

end YMCS.Marked.ObservableGap
end

end

-- GapProbeForward
section
/-! Pass the late-reading test to a gapped law without any bound on the limiting function. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {level : ℤ}

lemma LateTest.lists (p : 0 < μ) (h : LateTest H level P L μ)
    (e : ∀ᶠ i in H, ∀ j ≤ L i, readings level (P i) j = (moment (S i) j:ℂ)) :
    ∃ M, Terminal H (units S (steps P)) M (exp (-μ)) := by
  obtain ⟨M,C,t,r⟩ := h.witness
  refine ⟨M,exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr p),t,C,?_⟩
  filter_upwards [r,e] with i y z
  have c (j : ℕ) (v : j ≤ M i+2) :
      moment (units S (steps P) i) j = probe level P i j := by
    rw [units,powers_moment,probe,z _ ((Nat.mul_le_mul_left _ v).trans y.1),Complex.ofReal_re]
  rw [curve,c _ (by omega),c _ (by omega),c _ le_rfl]
  exact y.2

theorem LateTest.law [H.NeBot] (p : 0 < μ) (u : Exhausts H P L) (v : Observes H level P B)
    (h : LateTest H level P L μ) : TraceLaw B μ := by
  obtain ⟨S,s,k⟩ := select_exact u v
  obtain ⟨M,r⟩ := h.lists p k
  obtain ⟨ν,_,_,w⟩ := signed_continuum u v (fun _ q => upper u.pos u.fine s r q)
  exact ⟨spectral ν,w,r.exclusion (sampled u.pos u.fine s) w,fun _ q => v.real u q⟩

end YMCS.Marked.ObservableGap
end

end

-- GapProbeReverse
section
/-! A gap controls the limiting unit second differences with a fixed exponential constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {level : ℤ}

lemma gap_curve (w : Laplace ρ R) (g : ρ (Set.Ioo 0 μ) = 0) (n : ℕ) :
    curve (fun j : ℕ => R j) (n+1) ≤ R 1 * (exp (-μ))^n := by
  have y := w.samples g n (n+1)
  have z := decreasing w (show (0:ℝ) ≤ (n:ℝ)+1+1 by positivity)
    (show (n:ℝ)+1+1 ≤ (n:ℝ)+1+2 by linarith)
  rw [← exp_nat_mul,mul_neg,mul_comm (R 1)]
  simp only [curve,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,neg_mul] at y ⊢
  linarith only [y,z]

lemma curve_limit {J : ι → ℕ → ℝ} (v : Pointwise H J F) (n : ℕ) :
    Tendsto (fun i => curve (J i) n) H (𝓝 (curve F n)) :=
  ((v n).sub ((v (n+1)).const_mul 2)).add (v (n+2))

lemma gap_eventual (u : Exhausts H P L) (v : Observes H level P B)
    (w : Laplace ρ (fun t => (B t).re)) (g : ρ (Set.Ioo 0 μ) = 0) (n : ℕ) :
    ∀ᶠ i in H, unitGrid (steps P) i*(n+1+2) ≤ L i ∧
      curve (probe level P i) (n+1) ≤ ((B 1).re+1) * (exp (-μ))^n := by
  have t := curve_limit (probe_limit u v) (n+1)
  have e := (gap_curve w g n).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (exp_pos _) n))
  exact (u.length.within u.pos (units_track u.pos u.fine (n+1+2))).and
    ((t.eventually (gt_mem_nhds e)).mono fun _ h => h.le)

end YMCS.Marked.ObservableGap
end

end

-- GapProbeAnswer
section
/-! Exact late-time gap criterion on a convergent growing family of signed clovers. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ObservableGap
open CutSpectra SlowModes YMCS.Five.Exterior.Strip


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {level : ℤ}

theorem gap_test [H.NeBot] (p : 0 < μ) (u : Exhausts H P L) (v : Observes H level P B) :
    LateTest H level P L μ ↔ TraceLaw B μ := by
  refine ⟨fun h => h.law p u v,?_⟩
  rintro ⟨ρ,l,g,_⟩
  obtain ⟨N,r,t⟩ := select_slowly u.pos u.fine (gap_eventual u v l g)
  refine ⟨fun i => N i+1,((B 1).re+1)/exp (-μ),
    tendsto_atTop_mono (fun i => Nat.le_succ (N i)) r,?_⟩
  filter_upwards [t] with i h
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [pow_succ]
  field_simp

theorem nontrivial_gap [H.NeBot] (p : 0 < μ) (u : Exhausts H P L) (v : Observes H level P B) :
    (LateTest H level P L μ ∧ (B 2).re < (B 1).re) ↔
      ∃ ρ : FiniteMeasure ℝ, Laplace (ρ : Measure ℝ) (fun t => (B t).re) ∧
        (ρ : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧ 0 < (ρ : Measure ℝ) (Set.Ioi 0) ∧
        ∀ t, 0 ≤ t → ((B t).re:ℂ) = B t := by
  rw [gap_test p u v]
  constructor
  · rintro ⟨⟨ρ,l,g,e⟩,r⟩
    exact ⟨ρ,l,g,(l.positive_iff zero_lt_one).mpr (by simpa only [mul_one] using r),e⟩
  rintro ⟨ρ,l,g,r,e⟩
  exact ⟨⟨ρ,l,g,e⟩,by simpa only [mul_one] using (l.positive_iff zero_lt_one).mp r⟩

end YMCS.Marked.ObservableGap
end

end

-- ClusterTimeHeat
section
/-! Continuity at strictly positive times, including any possible contact measure. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

lemma continuous_positive (ν : FiniteMeasure Heat) (q : 0 < t) :
    ContinuousAt (heatMoment ν) t := by
  have z : ContinuousAt (physical ν) t := by
    unfold ContinuousAt physical
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
    · exact .of_forall fun _ => by fun_prop
    · filter_upwards [lt_mem_nhds q] with s hs
      exact (spectral_laplace ν).domination hs.le
    · exact integrable_const _
    filter_upwards with x
    have a : Continuous (fun s : ℝ => exp (-s*x)) := by fun_prop
    exact a.tendsto t
  unfold ContinuousAt
  rw [positive_time ν q]
  exact z.tendsto.congr' ((eventually_gt_nhds q).mono fun _ h => (positive_time ν h).symm)

lemma heat_anti (ν : FiniteMeasure Heat) (p : 0 < t) (v : t ≤ u) :
    heatMoment ν u ≤ heatMoment ν t := by
  rw [positive_time ν p,positive_time ν (p.trans_le v)]
  exact decreasing (spectral_laplace ν) p.le v

lemma weak_heat (h : Tendsto V H (𝓝 ν)) (p : 0 ≤ t) :
    Tendsto (fun i => heatMoment (V i) t) H (𝓝 (heatMoment ν t)) := by
  let f : C(Heat,ℝ) := ⟨fun x => (x:ℝ)^t,(Real.continuous_rpow_const p).comp continuous_subtype_val⟩
  exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.mkOfCompact f)

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeMoving
section
/-! Weak limits of heat measures work along every moving positive time. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

lemma weak_moving {b : ι → ℝ} (h : Tendsto V H (𝓝 ν)) (q : 0 < t)
    (z : Tendsto b H (𝓝 t)) :
    Tendsto (fun i => heatMoment (V i) (b i)) H (𝓝 (heatMoment ν t)) := by
  have c := continuous_positive ν q
  apply tendsto_order.mpr
  constructor
  · intro y l
    have f : ∀ᶠ x in 𝓝[>] t, t < x := self_mem_nhdsWithin
    obtain ⟨u,e,r⟩ := (f.and ((c.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds l))).exists
    filter_upwards [z.eventually (lt_mem_nhds q),z.eventually (gt_mem_nhds e),
      (weak_heat h (q.trans e).le).eventually (lt_mem_nhds r)] with i p w v
    exact v.trans_le (heat_anti _ p w.le)
  intro y l
  have f : ∀ᶠ x in 𝓝[<] t, x < t := self_mem_nhdsWithin
  obtain ⟨u,e,p,r⟩ := (f.and ((eventually_gt_nhds q).filter_mono nhdsWithin_le_nhds |>.and
    ((c.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds l)))).exists
  filter_upwards [z.eventually (lt_mem_nhds e),
    (weak_heat h p.le).eventually (gt_mem_nhds r)] with i w v
  exact (heat_anti _ p w.le).trans_lt v

lemma grid_value (s : ListSpectrum) (p : 0 < t) (j : ℕ) :
    heatMoment (law s t) (j*t) = capped s j := by
  rw [law_real s p,mul_div_cancel_right₀ _ p.ne']
  simp only [capped,Real.rpow_natCast]

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeLimited
section
/-! Finite bounds sufficient for tightness of the contracted heat measures. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

def Limited (H : Filter ι) (a : ι → ℝ) (S : ι → ListSpectrum) :=
  ∃ C : ℝ, ∀ (J : ι → ℕ) (t : ℝ), Tendsto (fun i => (J i:ℝ)*a i) H (𝓝 t) →
    ∀ᶠ i in H, moment (S i) (J i) ≤ C

lemma limited_endpoints (p : ∀ i, 0 < a i) (l : Recedes H a L)
    (z : ∀ᶠ i in H, moment (S i) 0 + moment (S i) (L i) ≤ C) :
    Limited H a S := by
  refine ⟨C,fun J t v => ?_⟩
  filter_upwards [l.within p v,z] with i r b
  exact (between (S i) r).trans b

lemma limited_late (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (b : ∀ᶠ i in H, moment (S i) 0 ≤ C) (w : Terminal H (units S a) M θ) :
    Limited H a S := by
  refine ⟨3*C+1,fun J t v => ?_⟩
  obtain ⟨j,l⟩ := exists_nat_gt t
  have z : Tendsto (fun i => curve (moment (units S a i)) (M i)) H (𝓝 0) := by
    simpa only [one_pow,div_one] using w.shrink w.lt
  have r := z.const_mul ((j:ℝ)^2)
  rw [mul_zero] at r
  filter_upwards [b,w.late.eventually (eventually_ge_atTop (2*j)),
    r.eventually (gt_mem_nhds zero_lt_one),v.eventually_lt (units_track p e j) l] with i y d q g
  have x : J i ≤ unitGrid a i*j := by exact_mod_cast le_of_mul_le_mul_right g.le (p i)
  have o := early_bound (units S a i) d
  rw [units,powers_moment,powers_moment,Nat.mul_zero] at o
  unfold units at q
  linarith only [q,y,o,between (S i) x]

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeRecover
section
/-! Clipped compactness recovers all moving measurements at strictly positive times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

lemma Limited.unclip (b : Limited H a S)
    (e : Tendsto (fun i => (J i:ℝ)*a i) H (𝓝 t)) :
    Tendsto (fun i => moment (S i) (J i) - capped (S i) (J i)) H (𝓝 0) := by
  obtain ⟨C,l⟩ := b
  apply Metric.tendsto_nhds.mpr
  intro ε v
  obtain ⟨k,r⟩ := exists_nat_gt (C/ε)
  filter_upwards [l _ _ (multiple_time e k)] with i y
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (capped_le _ _))]
  exact lt_of_mul_lt_mul_left (((capped_error (S i) (J i) k).trans y).trans_lt
    ((div_lt_iff₀ v).mp r)) (Nat.cast_nonneg _)

def Laws (a : ι → ℝ) (S : ι → ListSpectrum) (i : ι) := law (S i) (a i)

lemma Limited.recover (p : ∀ i, 0 < a i) (b : Limited H a S)
    (w : Tendsto (Laws a S) H (𝓝 ν)) (q : 0 < t)
    (e : Tendsto (fun i => (J i:ℝ)*a i) H (𝓝 t)) :
    Tendsto (fun i => moment (S i) (J i)) H (𝓝 (heatMoment ν t)) := by
  have v := (b.unclip e).add (weak_moving w q e)
  simpa only [Laws,grid_value _ (p _),sub_add_cancel,zero_add] using v

lemma original_mass (a : ι → ℝ) (S : ι → ListSpectrum) (i : ι) :
    heatMoment (Laws a S i) 0 = moment (S i) 0 := by
  simp only [Laws,law,atomic_real,physicalList,Real.rpow_zero,moment,pow_zero]

lemma initial (w : Tendsto (Laws a S) H (𝓝 ν)) :
    Tendsto (fun i => moment (S i) 0) H (𝓝 (heatMoment ν 0)) := by
  simpa only [original_mass] using weak_heat w le_rfl

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeExclusion
section
/-! A contact at the origin leaves the positive-time gap test unchanged. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

lemma cluster_samples (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0)) (b : Limited H a S)
    (w : Tendsto (Laws a S) H (𝓝 ν)) :
    Pointwise H (asMoments (units S a)) (fun j => heatMoment ν j) := by
  intro j
  cases j with
  | zero =>
    simpa only [asMoments,units,powers_moment,Nat.mul_zero,Nat.cast_zero] using initial w
  | succ j =>
    apply (b.recover p w (Nat.cast_pos.mpr (Nat.succ_pos j))
      (units_track p e (j+1))).congr
    exact fun i => (powers_moment (S i) (unitGrid a i) _).symm

theorem cluster_gap [H.NeBot] (p : ∀ i, 0 < a i) (e : Tendsto a H (𝓝 0))
    (b : Limited H a S) (w : Tendsto (Laws a S) H (𝓝 ν))
    (l : Terminal H (units S a) M (exp (-μ))) :
    (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  have d := spectral_laplace ν
  apply d.samples_iff.mp
  intro n k
  rcases le_total n k with r|r
  · have y := l.rate (cluster_samples p e b w) r
    simp only [Nat.cast_add,Nat.cast_one,← exp_nat_mul,mul_neg,neg_mul] at y ⊢
    rw [positive_time ν (by positivity : (0:ℝ) < n+1),
      positive_time ν (by positivity : (0:ℝ) < k+1),positive_time ν zero_lt_one] at y
    exact y
  refine le_trans (sub_nonpos.mpr (decreasing d (by positivity) ?_))
    (mul_nonneg (exp_pos _).le (signal_nonneg d zero_le_one))
  exact add_le_add_left (Nat.cast_le.mpr r) _

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeInput
section
/-! Finite checks with no convergence assumption on the readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

structure Checks (H : Filter ι) (k₀ : ℤ) (P : ι → SlowModes.Path d) (L : ι → ℕ) (μ : ℝ) : Prop where
  geometry : Exhausts H P L
  start : ∃ C : ℝ, ∀ᶠ i in H, (readings k₀ (P i) 0).re ≤ C
  late : LateTest H k₀ P L μ

structure Cluster (H : Filter ι) (k₀ : ℤ) (P : ι → SlowModes.Path d) (μ : ℝ)
    (ν : FiniteMeasure Heat) : Prop where
  origin : Tendsto (fun i => readings k₀ (P i) 0) H (𝓝 (heatMoment ν 0:ℂ))
  moves : ∀ t : ℝ, 0 < t → ∀ J : ι → ℕ,
    Tendsto (fun i => (J i:ℝ)*spacing (P i)) H (𝓝 t) →
    Tendsto (fun i => readings k₀ (P i) (J i)) H (𝓝 (physical ν t:ℂ))
  gap : (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0

structure Data (H : Filter ι) (k₀ : ℤ) (P : ι → SlowModes.Path d) (L : ι → ℕ) (μ : ℝ)
    (S : ι → ListSpectrum) (M : ι → ℕ) (C : ℝ) : Prop where
  geometry : Exhausts H P L
  exact_readings : ∀ᶠ i in H, ∀ j ≤ L i, readings k₀ (P i) j = (moment (S i) j:ℂ)
  start : ∀ᶠ i in H, moment (S i) 0 ≤ C
  late : Terminal H (units S (steps P)) M (exp (-μ))

lemma Checks.choose_data (p : 0 < μ) (v : Checks H k₀ P L μ) :
    ∃ S M C, Data H k₀ P L μ S M C := by
  obtain ⟨S,h⟩ := select_lists k₀ v.geometry.room
  obtain ⟨M,l⟩ := v.late.lists p h
  obtain ⟨C,b⟩ := v.start
  refine ⟨S,M,C,v.geometry,h,?_,l⟩
  filter_upwards [b,h] with i u z
  rwa [z _ (Nat.zero_le _),Complex.ofReal_re] at u

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeLimit
section
/-! The same choice of finite laws works along every further refinement. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

lemma Data.along (v : Data H k₀ P L μ S M C) (z : Tendsto f K H) :
    Data K k₀ (P ∘ f) (L ∘ f) μ (S ∘ f) (M ∘ f) C := by
  obtain ⟨B,b⟩ := v.late.bound
  exact ⟨⟨fun i => v.geometry.pos (f i),v.geometry.fine.comp z,
      Tendsto.comp v.geometry.length z,z.eventually v.geometry.room⟩,
    z.eventually v.exact_readings,z.eventually v.start,
    ⟨v.late.pos,v.late.lt,v.late.late.comp z,B,z.eventually b⟩⟩

theorem Data.limit [H.NeBot] (v : Data H k₀ P L μ S M C)
    (w : Tendsto (Laws (steps P) S) H (𝓝 ν)) : Cluster H k₀ P μ ν := by
  have u := v.geometry
  have b := limited_late u.pos u.fine v.start v.late
  refine ⟨?_,?_,cluster_gap u.pos u.fine b w v.late⟩
  · apply (initial w).ofReal.congr'
    filter_upwards [v.exact_readings] with i h
    exact (h _ (Nat.zero_le _)).symm
  intro t q J g
  rw [← positive_time ν q]
  apply (b.recover u.pos w q g).ofReal.congr'
  filter_upwards [v.exact_readings,u.length.within u.pos g] with i h r
  exact (h _ r).symm

lemma Data.mass (v : Data H k₀ P L μ S M C) :
    ∀ᶠ i in H, (Laws (steps P) S i).mass ≤ C.toNNReal := by
  filter_upwards [v.start] with i h
  rw [← original_mass (steps P) S i,heat_zero] at h
  exact NNReal.coe_le_coe.mp (h.trans (Real.le_coe_toNNReal _))

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeCountable
section
/-! A single subsequence for countably many compactified energy laws. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

lemma later_weak {σ ψ : ℕ → ℕ} {W : ℕ → FiniteMeasure Heat} (e : Later σ ψ)
    (h : Tendsto (W ∘ ψ) atTop (𝓝 ν)) : Tendsto (W ∘ σ) atTop (𝓝 ν) := by
  apply tendsto_def.mpr
  intro A a
  obtain ⟨n,y⟩ := eventually_atTop.mp (h.eventually a)
  filter_upwards [e n] with k g
  obtain ⟨j,l,r⟩ := g
  change W (σ k) ∈ A
  rw [r]
  exact y j l

theorem common_weak {W : ℕ → ℕ → FiniteMeasure Heat} {B : ℕ → ℝ≥0}
    (b : ∀ j, ∀ᶠ i in atTop, (W j i).mass ≤ B j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ j, ∃ ν, Tendsto (W j ∘ σ) atTop (𝓝 ν) := by
  obtain ⟨σ,r,v⟩ := refine_all (fun n ψ => ∃ ν, Tendsto (W n ∘ ψ) atTop (𝓝 ν))
    (fun n f => by
      obtain ⟨ν,ψ,y,t⟩ := heat_compact (W n ∘ f.val) (B n)
        (f.property.tendsto_atTop.eventually (b n))
      exact ⟨⟨ψ,y⟩,ν,t⟩)
  refine ⟨σ,r,fun j => ?_⟩
  obtain ⟨ψ,⟨ν,t⟩,l⟩ := v j
  exact ⟨ν,later_weak l t⟩

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeTogether
section
/-! Choose a common subsequence for actual clover words of varying arity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

theorem simultaneous {N : ℕ → ℕ} {paths : ∀ j, ℕ → SlowModes.Path (N j)}
    {lengths : ℕ → ℕ → ℕ} (p : 0 < μ)
    (b : ∀ j, Checks atTop k₀ (paths j) (lengths j) μ) :
    ∃ (σ : ℕ → ℕ) (ν : ℕ → FiniteMeasure Heat), StrictMono σ ∧
      ∀ j, Cluster atTop k₀ (paths j ∘ σ) μ (ν j) := by
  choose S U C z using fun j => (b j).choose_data p
  obtain ⟨σ,r,y⟩ := common_weak (W:=fun j => Laws (steps (paths j)) (S j))
    (B:=fun j => (C j).toNNReal) (fun j => (z j).mass)
  choose ν v using y
  exact ⟨σ,ν,r,fun j => ((z j).along r.tendsto_atTop).limit (v j)⟩

theorem every_ultrafilter (U : Ultrafilter ι) (p : 0 < μ) (b : Checks H k₀ P L μ)
    (r : (U:Filter ι) ≤ H) :
    ∃ ν, Cluster (U:Filter ι) k₀ P μ ν := by
  obtain ⟨S,M,C,v⟩ := b.choose_data p
  have z := v.along (f:=id) (K:=(U:Filter ι)) (tendsto_id.mono_right r)
  have y : {ν : FiniteMeasure Heat | ν.mass ≤ C.toNNReal} ∈ U.map (Laws (steps P) S) := z.mass
  obtain ⟨ν,_,e⟩ := (isCompact_setOf_finiteMeasure_le_of_compactSpace Heat C.toNNReal).ultrafilter_le_nhds' _ y
  exact ⟨ν,z.limit e⟩

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeEndpoint
section
/-! Finite comparisons bracketing arbitrary indices near the origin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

lemma endpoint_upper (s : ListSpectrum) (v : j*k ≤ n) :
    (k:ℝ)*(moment s j - moment s 0) ≤ moment s n := by
  unfold moment
  rw [← sum_sub_distrib,Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,pow_zero,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (s.charge i)
  rcases le_total (s.mode i) 1 with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr (pow_le_one₀ (s.positive _) h))) (pow_nonneg (s.positive _) _)
  have t := (cap_error (s.positive i) j k).trans (pow_le_pow_right₀ h v)
  rwa [cap,min_eq_right h,one_pow] at t

lemma endpoint_lower (s : ListSpectrum) (j n : ℕ) :
    2*moment s (j+n) - moment s (j+n*2) ≤ moment s j := by
  unfold moment
  rw [Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,← mul_sub,pow_add,pow_add,pow_mul]
  apply mul_le_mul_of_nonneg_left _ (s.charge i)
  linarith only [mul_nonneg (pow_nonneg (s.positive i) j) (sq_nonneg (s.mode i^n-1))]

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeLift
section
/-! Read any cluster on one simultaneous family of finite lists. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

def cont (ν : FiniteMeasure Heat) (t : ℝ) : ℂ := (physical ν t:ℂ)

def Joined (ν : FiniteMeasure Heat) := heatMoment ν 0 = physical ν 0

lemma Cluster.on_grid (v : Cluster H k₀ P μ ν) (u : Exhausts H P L)
    (b : ∀ᶠ i in H, ∀ j ≤ L i, readings k₀ (P i) j = (moment (S i) j:ℂ))
    (q : 0 < t) (g : Tendsto (fun i => (J i:ℝ)*spacing (P i)) H (𝓝 t)) :
    Tendsto (fun i => moment (S i) (J i)) H (𝓝 (physical ν t)) := by
  have z := (Complex.continuous_re.tendsto _).comp (v.moves _ q _ g)
  simp only [Complex.ofReal_re] at z
  apply z.congr'
  filter_upwards [b,u.length.within u.pos g] with i y a
  rw [Function.comp_apply,y _ a,Complex.ofReal_re]

lemma Cluster.on_origin (v : Cluster H k₀ P μ ν)
    (b : ∀ᶠ i in H, ∀ j ≤ L i, readings k₀ (P i) j = (moment (S i) j:ℂ)) :
    Tendsto (fun i => moment (S i) 0) H (𝓝 (heatMoment ν 0)) := by
  have z := (Complex.continuous_re.tendsto _).comp v.origin
  simp only [Complex.ofReal_re] at z
  apply z.congr'
  filter_upwards [b] with i y
  rw [Function.comp_apply,y _ (Nat.zero_le _),Complex.ofReal_re]

lemma add_zero_grid {A : ι → ℕ}
    (z : Tendsto (fun i => (J i:ℝ)*a i) H (𝓝 0))
    (v : Tendsto (fun i => (A i:ℝ)*a i) H (𝓝 t)) :
    Tendsto (fun i => (↑(J i+A i:ℕ):ℝ)*a i) H (𝓝 t) := by
  simpa only [Nat.cast_add,add_mul,zero_add] using z.add v

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeUpper
section
/-! An arbitrary moving approach to the origin cannot exceed the contact-inclusive limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {z : ℝ}

lemma Cluster.above (v : Cluster H k₀ P μ ν) (u : Exhausts H P L)
    (b : ∀ᶠ i in H, ∀ j ≤ L i, readings k₀ (P i) j = (moment (S i) j:ℂ))
    (g : Tendsto (fun i => (J i:ℝ)*spacing (P i)) H (𝓝 0))
    (q : heatMoment ν 0 < z) : ∀ᶠ i in H, moment (S i) (J i) < z := by
  obtain ⟨k,h⟩ := exists_nat_gt (physical ν 1/(z-heatMoment ν 0))
  have r := (div_lt_iff₀ (sub_pos.mpr q)).mp h
  have d := step_tracks u.pos u.fine zero_le_one
  have e := multiple_time g k
  have c := ((v.on_origin b).const_sub z).const_mul (k:ℝ)
  rw [zero_mul] at e
  filter_upwards [e.eventually_lt d zero_lt_one,(v.on_grid u b zero_lt_one d).eventually_lt c r]
    with i s m
  have l := le_of_mul_le_mul_right s.le (u.pos i)
  have y : J i*k ≤ ⌊1/spacing (P i)⌋₊ := by exact_mod_cast l
  have f := (endpoint_upper (S i) y).trans_lt m
  linarith only [lt_of_mul_lt_mul_left f (Nat.cast_nonneg k)]

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeLower
section
/-! A moving approach to zero stays above the right-hand limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {z : ℝ}

lemma Cluster.below (v : Cluster H k₀ P μ ν) (u : Exhausts H P L)
    (b : ∀ᶠ i in H, ∀ j ≤ L i, readings k₀ (P i) j = (moment (S i) j:ℂ))
    (g : Tendsto (fun i => (J i:ℝ)*spacing (P i)) H (𝓝 0))
    (q : z < physical ν 0) : ∀ᶠ i in H, z < moment (S i) (J i) := by
  have y : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,p,l⟩ := (y.and ((physical_right ν).eventually (lt_mem_nhds q))).exists
  rw [positive_time ν p] at l
  have r : z < 2*physical ν t - physical ν (t*(↑(2:ℕ):ℝ)) := by
    have w := decreasing (spectral_laplace ν) p.le
      (show t ≤ t*(↑(2:ℕ):ℝ) by norm_num; linarith)
    linarith only [l,w]
  have d := step_tracks u.pos u.fine p.le
  have a := (v.on_grid u b p (add_zero_grid g d)).const_mul 2
  have f := v.on_grid u b (by positivity) (add_zero_grid g (multiple_time d 2))
  filter_upwards [(a.sub f).eventually (lt_mem_nhds r)] with i s
  exact s.trans_le (endpoint_lower (S i) (J i) _)

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeMatch
section
/-! A finite initial-drop condition suffices to join the two endpoint values. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {z : ℝ}

def NoLoss (H : Filter ι) (k₀ : ℤ) (P : ι → SlowModes.Path d) :=
  ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in H,
    (readings k₀ (P i) 0).re - (readings k₀ (P i) ⌊t/spacing (P i)⌋₊).re ≤ ε

lemma Cluster.join [H.NeBot] (v : Cluster H k₀ P μ ν) (u : Exhausts H P L)
    (h : NoLoss H k₀ P) : Joined ν := by
  have a := mass_contact ν
  have e : 0 ≤ (ν : Measure Heat).real aliveᶜ := measureReal_nonneg
  apply le_antisymm _ (by linarith only [a,e])
  by_contra! r
  obtain ⟨t,p,b⟩ := h _ (half_pos (sub_pos.mpr r))
  have c := (Complex.continuous_re.tendsto _).comp v.origin
  have d := (Complex.continuous_re.tendsto _).comp
    (v.moves _ p _ (step_tracks u.pos u.fine p.le))
  have y := le_of_tendsto (c.sub d) b
  simp only [Complex.ofReal_re] at y
  linarith only [y,r,decreasing (spectral_laplace ν) le_rfl p.le]

theorem Cluster.full (v : Cluster H k₀ P μ ν) (u : Exhausts H P L)
    (h : Joined ν) : Observes H k₀ P (cont ν) := by
  intro t p J g
  rcases p.eq_or_lt with e|q
  · subst t
    obtain ⟨S,b⟩ := select_lists k₀ u.room
    have y : Tendsto (fun i => moment (S i) (J i)) H (𝓝 (physical ν 0)) := by
      apply tendsto_order.mpr
      exact ⟨fun _ r => v.below u b g r,fun _ r => v.above u b g (lt_of_eq_of_lt h r)⟩
    apply y.ofReal.congr'
    filter_upwards [b,u.length.within u.pos g] with i z r
    exact (z _ r).symm
  exact v.moves t q J g

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeSignal
section
/-! Detect positive nonvacuum mass on each common subsequence with an early time pair. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {z : ℝ}

def Signal (H : Filter ι) (k₀ : ℤ) (P : ι → SlowModes.Path d) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in H, ε ≤ probe k₀ P i 1 - probe k₀ P i 2

lemma along_exhaust (v : Exhausts H P L) (z : Tendsto f K H) :
    Exhausts K (P ∘ f) (L ∘ f) :=
  ⟨fun i => v.pos (f i),v.fine.comp z,Tendsto.comp v.length z,z.eventually v.room⟩

lemma Cluster.signal_iff [H.NeBot] (v : Cluster H k₀ P μ ν) (u : Exhausts H P L) :
    Signal H k₀ P ↔ 0 < (spectral ν : Measure ℝ) (Set.Ioi 0) := by
  have c (j : ℕ) (p : 0 < j) :
      Tendsto (fun i => probe k₀ P i j) H (𝓝 (physical ν j)) := by
    have z := (Complex.continuous_re.tendsto _).comp
      (v.moves _ (Nat.cast_pos.mpr p) _ (units_track u.pos u.fine j))
    rw [Complex.ofReal_re] at z
    exact z
  have y := (c 1 (by decide)).sub (c 2 (by decide))
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at y
  rw [(spectral_laplace ν).positive_iff zero_lt_one,mul_one,← sub_pos]
  constructor
  · rintro ⟨ε,e,h⟩
    exact e.trans_le (ge_of_tendsto y h)
  intro h
  exact ⟨_,half_pos h,(y.eventually (lt_mem_nhds (half_lt_self h))).mono fun _ r => r.le⟩

end YMCS.Marked.TimeCluster
end

end

-- ClusterTimeResult
section
/-! Extract simultaneous full gapped limits from finite inequalities alone. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeCluster
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {z : ℝ}

lemma along_no_loss (v : NoLoss H k₀ P) (z : Tendsto f K H) :
    NoLoss K k₀ (P ∘ f) := by
  intro ε e
  obtain ⟨t,p,h⟩ := v ε e
  exact ⟨t,p,z.eventually h⟩

theorem common_gapped_limit {N : ℕ → ℕ} {paths : ∀ j, ℕ → SlowModes.Path (N j)}
    {lengths : ℕ → ℕ → ℕ} (p : 0 < μ)
    (b : ∀ j, Checks atTop k₀ (paths j) (lengths j) μ)
    (c : ∀ j, NoLoss atTop k₀ (paths j)) :
    ∃ (σ : ℕ → ℕ) (ν : ℕ → FiniteMeasure Heat), StrictMono σ ∧
      ∀ j, Observes atTop k₀ (paths j ∘ σ) (cont (ν j)) ∧
        Laplace (spectral (ν j) : Measure ℝ) (physical (ν j)) ∧
        (spectral (ν j) : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
        (Signal atTop k₀ (paths j ∘ σ) ↔ 0 < (spectral (ν j) : Measure ℝ) (Set.Ioi 0)) := by
  obtain ⟨σ,ν,r,z⟩ := simultaneous p b
  refine ⟨σ,ν,r,fun j => ?_⟩
  have q := along_exhaust (b j).geometry r.tendsto_atTop
  have h := (z j).join q (along_no_loss (c j) r.tendsto_atTop)
  exact ⟨(z j).full q h,spectral_laplace _,(z j).gap,(z j).signal_iff q⟩

end YMCS.Marked.TimeCluster
end

end

-- IntegerLawPolynomial
section
/-! Positive integer moments determine all polynomial integrals after subtracting the value at zero. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

def SamePowers (ν η : FiniteMeasure Heat) :=
  ∀ n : ℕ, 0 < n → heatMoment ν n = heatMoment η n

def reduced (p : Polynomial ℝ) (x : Heat) := p.eval x.val - p.eval 0

lemma polynomial_integrable (ν : FiniteMeasure Heat) (p : Polynomial ℝ) :
    Integrable (reduced p) (ν : Measure Heat) :=
  ((p.continuous.comp continuous_subtype_val).sub continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def approx (ν : FiniteMeasure Heat) (p : Polynomial ℝ) :=
  ∫ x, reduced p x ∂(ν : Measure Heat)

lemma approx_add (ν : FiniteMeasure Heat) (p q : Polynomial ℝ) :
    approx ν (p+q) = approx ν p + approx ν q := by
  unfold approx
  rw [← integral_add (polynomial_integrable ν p) (polynomial_integrable ν q)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [reduced,Polynomial.eval_add]
  ring

theorem SamePowers.approx_eq (e : SamePowers ν η) (p : Polynomial ℝ) :
    approx ν p = approx η p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => rw [approx_add,approx_add,a,b]
  | monomial n c =>
    cases n with
    | zero => simp [approx,reduced]
    | succ n =>
      simp only [approx,reduced,Polynomial.eval_monomial,zero_pow (Nat.succ_ne_zero n),mul_zero,
        sub_zero,integral_const_mul,← read_power,e _ (Nat.succ_pos n)]

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawApprox
section
/-! Uniform approximation controls all strictly positive real heat moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

lemma approx_error (ν : FiniteMeasure Heat) (q : 0 < t) {p : Polynomial ℝ}
    (g : ∀ x ∈ Set.Icc (0:ℝ) 1, |p.eval x - x^t| < ε) :
    |approx ν p - heatMoment ν t| ≤ 2*ε * (ν : Measure Heat).real Set.univ := by
  have v : Continuous (fun x : Heat => (x:ℝ)^t) :=
    (Real.continuous_rpow_const q.le).comp continuous_subtype_val
  unfold approx heatMoment
  rw [← integral_sub (polynomial_integrable ν p)
    (v.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  have a := g 0 ⟨le_rfl,zero_le_one⟩
  rw [Real.zero_rpow q.ne',sub_zero] at a
  rw [Real.norm_eq_abs,reduced,abs_le]
  constructor <;> linarith only [(abs_lt.mp a).1,(abs_lt.mp a).2,
    (abs_lt.mp (g x x.2)).1,(abs_lt.mp (g x x.2)).2]

theorem SamePowers.positive (e : SamePowers ν η) (q : 0 < t) :
    heatMoment ν t = heatMoment η t := by
  have g (ε : ℝ) (p : 0 < ε) :
      |heatMoment ν t - heatMoment η t| ≤
        2*ε * ((ν : Measure Heat).real Set.univ + (η : Measure Heat).real Set.univ) := by
    obtain ⟨m,b⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => x^t)
      (Real.continuous_rpow_const q.le).continuousOn ε p
    have y := abs_le.mp (approx_error ν q b)
    have z := abs_le.mp (approx_error η q b)
    rw [e.approx_eq m] at y
    rw [abs_le]
    constructor <;> linarith only [y.1,y.2,z.1,z.2]
  have h : Tendsto (fun ε : ℝ => 2*ε * ((ν : Measure Heat).real Set.univ +
      (η : Measure Heat).real Set.univ)) (𝓝[>] 0) (𝓝 0) := by
    have a : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero,zero_mul] using (a.const_mul 2).mul_const
      ((ν : Measure Heat).real Set.univ + (η : Measure Heat).real Set.univ)
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply ge_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with ε p
  exact g ε p

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawUniqueness
section
/-! Integer probes fix the entire positive-time curve and its right limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

theorem SamePowers.unique (e : SamePowers ν η) (q : 0 ≤ t) : physical ν t = physical η t := by
  rcases q.eq_or_lt with h|p
  · subst t
    apply tendsto_nhds_unique_of_eventuallyEq (physical_right ν) (physical_right η)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact e.positive hy
  rw [← positive_time ν p,← positive_time η p,e.positive p]

def IntegerData (H : Filter ι) (k₀ : ℤ) (P : ι → SlowModes.Path d) (F : ℕ → ℝ) :=
  ∀ j, 0 < j → Tendsto (fun i => probe k₀ P i j) H (𝓝 (F j))

def Determines (F : ℕ → ℝ) (ν : FiniteMeasure Heat) :=
  ∀ j : ℕ, 0 < j → F j = heatMoment ν j

theorem determines [H.NeBot] (v : Cluster H k₀ P μ ν) (u : Exhausts H P L)
    (h : IntegerData H k₀ P F) : Determines F ν := by
  intro j p
  have q : (0:ℝ) < j := Nat.cast_pos.mpr p
  have z := (Complex.continuous_re.tendsto _).comp
    (v.moves _ q _ (units_track u.pos u.fine j))
  rw [Complex.ofReal_re,← positive_time ν q] at z
  exact tendsto_nhds_unique (h _ p) z

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawOrigin
section
/-! The origin needs no separate bound when the initial drop and positive integer probes are controlled. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

lemma origin_scalar (p : 0 ≤ x) (a : n ≤ j*k) (b : j*k ≤ m) :
    1 ≤ (k:ℝ)*(1-x^j) + x^n + x^m := by
  have v := one_add_mul_le_pow (show -(2:ℝ) ≤ x^j-1 by linarith [pow_nonneg p j]) k
  rw [add_sub_cancel,← pow_mul] at v
  rcases le_total x 1 with h|h
  · linarith only [v,pow_le_pow_of_le_one p h a,pow_nonneg p m]
  linarith only [v,pow_le_pow_right₀ h b,pow_nonneg p n]

lemma origin_estimate (s : ListSpectrum) (a : n ≤ j*k) (b : j*k ≤ m) :
    moment s 0 ≤ (k:ℝ)*(moment s 0-moment s j) + moment s n + moment s m := by
  unfold moment
  rw [← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [pow_zero]
  linarith only [mul_le_mul_of_nonneg_left (origin_scalar (s.positive i) a b) (s.charge i)]

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawBound
section
/-! Apply the finite estimate between two fixed integer readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

lemma IntegerData.start (u : Exhausts H P L) (d₀ : IntegerData H k₀ P F) (c : NoLoss H k₀ P) :
    ∃ C : ℝ, ∀ᶠ i in H, (readings k₀ (P i) 0).re ≤ C := by
  obtain ⟨t,p,v⟩ := c 1 zero_lt_one
  obtain ⟨l,g⟩ := exists_nat_gt (1/t)
  have r : 1 < t*l := by rw [mul_comm]; exact (div_lt_iff₀ p).mp g
  obtain ⟨j,e⟩ := exists_nat_gt (t*l)
  have o : 0 < j := by exact_mod_cast zero_lt_one.trans (r.trans e)
  have a := units_track u.pos u.fine 1
  have b := units_track u.pos u.fine j
  have z := step_tracks u.pos u.fine p.le
  have y := multiple_time z l
  rw [Nat.cast_one] at a
  obtain ⟨S,h⟩ := select_lists k₀ u.room
  refine ⟨l*1+(F 1+1)+(F j+1),?_⟩
  filter_upwards [v,h,u.length.within u.pos z,u.length.within u.pos a,u.length.within u.pos b,
    a.eventually_lt y r,y.eventually_lt b e,
    (d₀ 1 (by decide)).eventually (gt_mem_nhds (lt_add_one _)),
    (d₀ j o).eventually (gt_mem_nhds (lt_add_one _))] with i w q j₀ j₁ j₂ s m f₁ f₂
  have h₁ := le_of_mul_le_mul_right s.le (u.pos i)
  have h₂ := le_of_mul_le_mul_right m.le (u.pos i)
  rw [q _ (Nat.zero_le _),Complex.ofReal_re,q _ j₀,Complex.ofReal_re] at w
  rw [ObservableGap.probe,show steps P = (fun i => spacing (P i)) from rfl,q _ j₁,Complex.ofReal_re] at f₁
  rw [ObservableGap.probe,show steps P = (fun i => spacing (P i)) from rfl,q _ j₂,Complex.ofReal_re] at f₂
  rw [q _ (Nat.zero_le _),Complex.ofReal_re]
  exact (origin_estimate (S i) (j:=⌊t/spacing (P i)⌋₊) (k:=l)
      (n:=unitGrid (steps P) i*1) (m:=unitGrid (steps P) i*j)
      (by exact_mod_cast h₁) (by exact_mod_cast h₂)).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg l)) f₁.le) f₂.le)

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawAll
section
/-! Every finer ultrafilter has the same moving-time limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

lemma IntegerData.cluster (p : 0 < μ) (u : Exhausts H P L) (d₀ : IntegerData H k₀ P F)
    (c : NoLoss H k₀ P) (h : LateTest H k₀ P L μ) (U : Ultrafilter ι) (r : (U:Filter ι) ≤ H) :
    ∃ ν, Determines F ν ∧ Observes (U:Filter ι) k₀ P (cont ν) ∧
      (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  obtain ⟨ν,z⟩ := every_ultrafilter U p ⟨u,d₀.start u c,h⟩ r
  have a : Exhausts (U:Filter ι) P L := along_exhaust u (f:=id) (tendsto_id.mono_right r)
  have b : NoLoss (U:Filter ι) k₀ P := along_no_loss c (f:=id) (tendsto_id.mono_right r)
  exact ⟨ν,determines z a (fun j y => (d₀ _ y).mono_left r),z.full a (z.join a b),z.gap⟩

theorem IntegerData.full [H.NeBot] (p : 0 < μ) (u : Exhausts H P L) (d₀ : IntegerData H k₀ P F)
    (c : NoLoss H k₀ P) (h : LateTest H k₀ P L μ) :
    ∃ ν, Observes H k₀ P (cont ν) ∧ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  obtain ⟨ν,t,_,g⟩ := d₀.cluster p u c h (Ultrafilter.of H) (Ultrafilter.of_le H)
  refine ⟨ν,?_,g⟩
  intro x q j e
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U r
  obtain ⟨η,a,b,_⟩ := d₀.cluster p u c h U r
  have w : SamePowers ν η := fun n y => (t n y).symm.trans (a n y)
  rw [cont,w.unique q]
  exact b _ q j (e.mono_left r)

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawDrop
section
/-! The initial-drop estimate is necessary for every full gapped limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

lemma laplace_right (l : Laplace ρ R) :
    Tendsto R (𝓝[>] (0:ℝ)) (𝓝 (R 0)) := by
  have v : Tendsto (fun s => ∫ x, exp (-s*x) ∂ρ) (𝓝[>] (0:ℝ)) (𝓝 (R 0)) := by
    rw [l.rep 0 le_rfl]
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1:ℝ))
    · exact .of_forall fun _ => by fun_prop
    · filter_upwards [self_mem_nhdsWithin] with s h
      exact l.domination (le_of_lt h)
    · exact integrable_const _
    filter_upwards with x
    have a : Continuous (fun s : ℝ => exp (-s*x)) := by fun_prop
    exact (a.tendsto 0).mono_left nhdsWithin_le_nhds
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  exact (l.rep _ (le_of_lt h)).symm

lemma drop_necessary (u : Exhausts H P L) (v : Observes H k₀ P B)
    (g : TraceLaw B μ) : NoLoss H k₀ P := by
  obtain ⟨ρ,w,_⟩ := g
  intro ε e
  have z := (laplace_right w).const_sub (B 0).re
  rw [sub_self] at z
  have c : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,p,r⟩ := (c.and (z.eventually (gt_mem_nhds e))).exists
  have y := (Complex.continuous_re.tendsto _).comp (v 0 le_rfl (fun _ => 0) (by simp; exact tendsto_const_nhds))
  have f := (Complex.continuous_re.tendsto _).comp (v t p.le _ (step_tracks u.pos u.fine p.le))
  exact ⟨t,p,((y.sub f).eventually (gt_mem_nhds r)).mono fun _ a => a.le⟩

end YMCS.Marked.IntegerTimes
end

end

-- IntegerLawResult
section
/-! Exact positive-integer criterion for full gapped moving-time convergence. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.IntegerTimes
open CutSpectra SlowModes YMCS.Five.Exterior.Strip
open ObservableGap
open TimeCluster


variable {s : ListSpectrum} {x y C θ φ ε μ : ℝ} {j k d n m : ℕ}

variable {ι : Type*} {H : Filter ι} {S : ι → ListSpectrum}
variable {M D L : ι → ℕ} {F : ℕ → ℝ} {R : ℝ → ℝ}
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ]
open Real

variable {a : ι → ℝ}

variable {ν : FiniteMeasure Heat} {V : ι → FiniteMeasure Heat}
variable {t u : ℝ} {J : ι → ℕ}
open scoped NNReal ENNReal

variable {P : ι → SlowModes.Path d} {B : ℝ → ℂ} {k₀ : ℤ}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}

variable {η : FiniteMeasure Heat}

theorem integer_criterion [H.NeBot] (p : 0 < μ) (u : Exhausts H P L) :
    (∃ B, Observes H k₀ P B ∧ TraceLaw B μ) ↔
      (∃ F, IntegerData H k₀ P F) ∧ NoLoss H k₀ P ∧ LateTest H k₀ P L μ := by
  constructor
  · rintro ⟨B,v,g⟩
    exact ⟨⟨fun j => (B j).re,fun j _ => probe_limit u v j⟩,drop_necessary u v g,
      (gap_test p u v).mpr g⟩
  rintro ⟨⟨F,d₀⟩,c,h⟩
  obtain ⟨ν,v,_⟩ := d₀.full p u c h
  exact ⟨cont ν,v,(gap_test p u v).mp h⟩

theorem full_nontrivial [H.NeBot] (p : 0 < μ) (u : Exhausts H P L) (d₀ : IntegerData H k₀ P F)
    (c : NoLoss H k₀ P) (h : LateTest H k₀ P L μ) (r : F 2 < F 1) :
    ∃ ν, Observes H k₀ P (cont ν) ∧ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
      0 < (spectral ν : Measure ℝ) (Set.Ioi 0) := by
  obtain ⟨ν,v,g⟩ := d₀.full p u c h
  refine ⟨ν,v,g,?_⟩
  have y (j : ℕ) (b : 0 < j) : F j = physical ν j := by
    simpa only [cont,Complex.ofReal_re] using tendsto_nhds_unique (d₀ j b) (probe_limit u v j)
  rw [y _ (by decide),y _ (by decide)] at r
  rw [(spectral_laplace ν).positive_iff zero_lt_one,mul_one]
  simpa using r

end YMCS.Marked.IntegerTimes
end

end

-- SmearAverage
section
/-! The centered double average of an entire function is entire. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

def smooth (q : Mesh 1) (d : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  sum2 (d+1) (fun i j => F (z + ↑(((i:ℝ)+j-d)*q.a)))

lemma regular (a : Differentiable ℂ F) (q : Mesh 1) (d : ℕ) :
    Differentiable ℂ (smooth q d F) := by
  unfold smooth sum2 plain
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro i _
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro j _
  exact a.comp (differentiable_id.add_const _)

lemma plain_bound {g : ℕ → ℂ} (h : 0 < n) (b : ∀ i < n, ‖g i‖ ≤ C) :
    ‖plain n g‖ ≤ C := by
  unfold plain
  rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by exact_mod_cast h : 0 < (n:ℝ))]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) fun (i : Fin n) _ => b i.val i.isLt)

lemma plain_eq {g r : ℕ → ℂ} (b : ∀ i < n, g i = r i) :
    plain n g = plain n r := by
  unfold plain
  exact congrArg (_ * ·) (sum_congr rfl fun i _ => b i.val i.isLt)

end YMCS.Marked.Smoothed
end

end

-- SmearBand
section
/-! A width of five rho leaves a common strip for the averaged functions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

lemma width_fit (p : 0 < ρ) (q : Mesh 1) :
    (breadth q ρ:ℝ)*q.a ≤ 5*ρ := length_max _ (by positivity)

lemma inside (q : Mesh 1) (a : |x| < 8*(ρ/3)) (w : (d:ℝ)*q.a ≤ 5*ρ)
    (b : j < d+1) (c : l < d+1) :
    |x + ((j:ℝ)+l-d)*q.a| < 8*ρ := by
  have h : (0:ℝ) ≤ (d:ℝ)*q.a := mul_nonneg (Nat.cast_nonneg _) q.pos.le
  have m (j : ℕ) (e : j < d+1) : 0 ≤ (j:ℝ)*q.a ∧ (j:ℝ)*q.a ≤ (d:ℝ)*q.a :=
    ⟨mul_nonneg (Nat.cast_nonneg _) q.pos.le,
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) q.pos.le⟩
  rw [abs_lt] at a ⊢
  constructor <;> linarith [m _ b,m _ c]

lemma smooth_bound (v : Extension T ρ C F) (w : (d:ℝ)*T.q.a ≤ 5*ρ) :
    BoundedOn (band (ρ/3)) C (smooth T.q d F) := by
  refine ⟨(regular v.entire _ _).differentiableOn,fun z t => ?_⟩
  apply plain_bound (Nat.succ_pos _)
  intro i h
  apply plain_bound (Nat.succ_pos _)
  intro j y
  apply v.bounded
  simpa only [Strip.band,Set.mem_setOf_eq,Complex.add_re,Complex.ofReal_re] using
    inside T.q (x:=z.re) t w h y

end YMCS.Marked.Smoothed
end

end

-- SmearExact
section
/-! The smoothed extension samples the normalized box exactly at every admissible center. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

def center (q : Mesh 1) (d : ℕ) (u : ℤ) := ((u:ℝ)+d)*q.a

theorem exact_mean (v : Extension T ρ C F) (w : (d:ℝ)*T.q.a ≤ 5*ρ)
    (h : |center T.q d u| < 8*(ρ/3)) :
    smooth T.q d F (center T.q d u) = meanAt T d u := by
  rw [mean_cells]
  unfold smooth sum2
  apply plain_eq
  intro i l
  apply plain_eq
  intro j r
  have e : center T.q d u + ((i:ℝ)+j-d)*T.q.a =
      (↑(u+↑i+↑j:ℤ):ℝ)*T.q.a := by
    simp only [center,Int.cast_add,Int.cast_natCast]
    ring
  have a := inside T.q h w l r
  rw [e] at a
  dsimp only
  rw [← Complex.ofReal_add,e,v.sample _ a,OneWidth.cell,T.at_sum (u+↑i) ↑j]

end YMCS.Marked.Smoothed
end

end

-- SmearCompact
section
/-! Each cluster of averaged samples is represented by one holomorphic function. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

def mid (D : ι → Twin n m) (ρ : ℝ) (B : ι → ℤ) (i : ι) :=
  center (D i).q (breadth (D i).q ρ) (B i)

def avg (D : ι → Twin n m) (ρ : ℝ) (B : ι → ℤ) (i : ι) :=
  meanAt (D i) (breadth (D i).q ρ) (B i)

structure Profile (H : Filter ι) (D : ι → Twin n m) (ρ C : ℝ) (F : ℂ → ℂ) : Prop where
  regular : BoundedOn (Strip.band (ρ/3)) C F
  read : ∀ B : ι → ℤ, ∀ x : ℝ, |x| < 8*(ρ/3) → Tendsto (mid D ρ B) H (𝓝 x) →
    Tendsto (avg D ρ B) H (𝓝 (F x))

theorem compact_average (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C)
    (r : (W:Filter ι) ≤ H) : ∃ F, Profile (W:Filter ι) D ρ (4*C) F := by
  obtain ⟨f,e⟩ := choose_extensions p a h b
  let g (i : ι) := smooth (D i).q (breadth (D i).q ρ) (f i)
  have y : ∀ᶠ i in (W:Filter ι), BoundedOn (Strip.band (ρ/3)) (4*C) (g i) :=
    (e.filter_mono r).mono fun _ j => smooth_bound j (width_fit p _)
  obtain ⟨F,v⟩ := normal_family (W:=W) (band_open _) y
  refine ⟨F,v.regular,fun B x t z => ?_⟩
  have l : (x:ℂ) ∈ Strip.band (ρ/3) := by simpa [Strip.band] using t
  have k := (Complex.continuous_ofReal.tendsto _).comp z
  apply (Strip.moving (band_open _) v.uniform v.regular.regular.continuousOn l k).congr'
  filter_upwards [e.filter_mono r,z.abs.eventually (gt_mem_nhds t)] with i j d
  exact exact_mean j (width_fit p _) d

end YMCS.Marked.Smoothed
end

end

-- SmearMeans
section
/-! Full convergence of averaged windows gives the comparisons needed for unsmearing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

def Known (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ (B : ι → ℤ) (x : ℝ), |x| < 8*(ρ/3) → Tendsto (mid D ρ B) H (𝓝 x) →
    Converges H (avg D ρ B)

lemma Known.place (u : Known H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) (E : Place)
    (h : |spot ρ E + 5*ρ| < 8*(ρ/3)) :
    Converges H (avg D ρ (fun i => whereAt ρ (D i).q E)) := by
  apply u _ _ h
  unfold mid
  simpa only [center,add_mul] using
    (starts_track (U:=fun i => (D i).q) p a E).add (count_limit (D:=D) p a)

lemma Known.central (u : Known H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (j : ℕ) (g : Strip.offset ρ j < ρ/2) :
    AtCenter H D ρ (fun i => start ρ (D i).q j) (fun i => breadth (D i).q ρ) := by
  intro h
  refine ⟨u.place p a (.base j) ?_,u.place p a (.once j h) ?_,u.place p a (.double j h) ?_⟩
  all_goals
    simp only [spot,abs_lt]
    constructor <;> linarith [offset_pos p j,offset_pos p h,offset_le p h]

end YMCS.Marked.Smoothed
end

end

-- SmearRecover
section
/-! Rigidity of the unsmoothed analytic limits follows from a narrower strip of known means. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

theorem Known.unique (u : Known H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) (C : ℝ) : Coherent H D ρ C := by
  intro V W l r R S
  have b := count_limit (D:=D) p a
  apply one_mean R S l r a (start_limit (D:=D) p a 0) b
    (positions p (offset_pos p 0) (offset_le p 0))
    (u.place p a (.base 0) (by
      rw [spot,abs_lt]
      constructor <;> linarith [offset_pos p 0,offset_le p 0]))
  apply constant_difference p R.cluster.regular S.cluster.regular (offset_tends ρ)
    (Eventually.of_forall fun i => (offset_pos p i).ne')
  filter_upwards [(offset_tends ρ).eventually (gt_mem_nhds (half_pos p))] with j h
  have t := offset_pos p j
  have v := offset_le p j
  exact common_difference R S p l r a (start_limit (D:=D) p a j) b
    (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_of_pos t]; linarith)
    (by rw [abs_of_pos (by positivity)]; linarith) (u.central p a j h)

theorem Known.recover [H.NeBot] (u : Known H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C) :
    Nonempty (Realization H D ρ (4*C)) := from_boxes p a h b (u.unique p a _)

end YMCS.Marked.Smoothed
end

end

-- SmearGlue
section
/-! Use accumulating mean readings to identify the entire normalized correlation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

def Family (H : Filter ι) (D : ι → Twin n m) (ρ C : ℝ) :=
  ∀ W : Ultrafilter ι, (W:Filter ι) ≤ H → ∃ F, Profile (W:Filter ι) D ρ C F

def Agrees (H : Filter ι) (D : ι → Twin n m) (ρ C : ℝ) :=
  ∀ {W V : Ultrafilter ι}, (W:Filter ι) ≤ H → (V:Filter ι) ≤ H →
    ∀ {F G}, Profile (W:Filter ι) D ρ C F → Profile (V:Filter ι) D ρ C G →
      Set.EqOn F G (Strip.band (ρ/3))

theorem Family.known [H.NeBot] (s : Family H D ρ C) (h : Agrees H D ρ C) :
    Known H D ρ := by
  obtain ⟨F,l⟩ := s (Ultrafilter.of H) (Ultrafilter.of_le H)
  intro B x p b
  refine ⟨F x,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro W r
  obtain ⟨G,j⟩ := s W r
  have q : (x:ℂ) ∈ Strip.band (ρ/3) := by simpa [Strip.band] using p
  rw [h (Ultrafilter.of_le H) r l j q]
  exact j.read B x p (b.mono_left r)

def Probes (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ j, ∃ B : ι → ℤ, Tendsto (mid D ρ B) H (𝓝 (Strip.offset ρ j)) ∧ Converges H (avg D ρ B)

lemma narrow (p : 0 < ρ) (j : ℕ) : |Strip.offset ρ j| < 8*(ρ/3) := by
  rw [abs_of_pos (offset_pos p j)]
  linarith [offset_le p j]

end YMCS.Marked.Smoothed
end

end

-- SmearProbe
section
/-! One convergent complex mean per dyadic offset suffices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Smoothed
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

theorem Probes.agrees (v : Probes H D ρ) (p : 0 < ρ) (C : ℝ) : Agrees H D ρ C := by
  intro W V l r F G a b
  apply Strip.identity (band_open _) (band_connected _) a.regular.regular b.regular.regular
    (c:=0) (by simp [Strip.band]; positivity) (offset_tends ρ)
    (.of_forall fun j => (offset_pos p j).ne')
  filter_upwards with j
  obtain ⟨B,t,x,e⟩ := v j
  have z := a.read B _ (narrow p j) (t.mono_left l)
  have y := b.read B _ (narrow p j) (t.mono_left r)
  exact (tendsto_nhds_unique z (e.mono_left l)).trans (tendsto_nhds_unique (e.mono_left r) y)

theorem sparse_recovery [H.NeBot] (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C)
    (v : Probes H D ρ) : Nonempty (Realization H D ρ (4*C)) := by
  have y : Family H D ρ (4*C) := fun _ r => compact_average p a h b r
  exact (y.known (v.agrees p _)).recover p a h b

end YMCS.Marked.Smoothed
end

end

-- CycleWords
section
/-! Use the same shifted window for each arm of the signed square. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

def left (T : Twin n m) : Twin n n := ⟨T.q,T.k,T.p,T.x,T.p,T.x⟩

def right (T : Twin n m) : Twin m m := ⟨T.q,T.k,T.s,T.y,T.s,T.y⟩

def swap (T : Twin n m) : Twin m n := ⟨T.q,T.k,T.s,T.y,T.p,T.x⟩

lemma shifted_box (T : Twin n m) (u v : ℤ) (d : ℕ) :
    T.test (box u d) (box v d) = meanAt T d (u+v) := by
  simp only [OneWidth.meanAt,Twin.test,box_sum,zero_add]
  apply plain_eq
  intro i _
  apply plain_eq
  intro j _
  rw [T.at_sum,T.at_sum (u+v+↑i),show u+↑i+(v+↑j)=u+v+↑i+↑j by ring]

def combine (z a b c d : ℂ) := a + conj z*b + (z*c + z*conj z*d)

theorem reduce_spin (T : Twin n m) (u : ℤ) (d : ℕ) (z : ℂ) :
    spin T (full u d) (full u d) z =
      combine z (meanAt (left T) d (u+u)) (meanAt T d (u+u))
        (meanAt (swap T) d (u+u)) (meanAt (right T) d (u+u)) := by
  simp only [← shifted_box]
  rfl

end YMCS.Marked.CycleTest
end

end

-- CycleMatrix
section
/-! The same support and four norm bounds handle all four entries. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

structure MatrixProfile (H : Filter ι) (D : ι → Twin n m) (ρ C : ℝ) where
  aa : ℂ → ℂ
  ab : ℂ → ℂ
  ba : ℂ → ℂ
  bb : ℂ → ℂ
  a : Profile H (left ∘ D) ρ C aa
  b : Profile H D ρ C ab
  c : Profile H (swap ∘ D) ρ C ba
  e : Profile H (right ∘ D) ρ C bb

theorem matrix_profile (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C)
    (r : (W:Filter ι) ≤ H) : Nonempty (MatrixProfile (W:Filter ι) D ρ (4*C)) := by
  obtain ⟨F,y⟩ := compact_average (D:=left ∘ D) p a (h.mono fun _ ⟨s,x,u,_⟩ => ⟨s,x,u,u⟩)
    (b.mono fun _ v => ⟨v.1,v.1⟩) r
  obtain ⟨G,z⟩ := compact_average p a h b r
  obtain ⟨M,u⟩ := compact_average (D:=swap ∘ D) p a (h.mono fun _ ⟨s,x,u,v⟩ => ⟨s,x,v,u⟩)
    (b.mono fun _ v => ⟨v.2,v.1⟩) r
  obtain ⟨Q,v⟩ := compact_average (D:=right ∘ D) p a (h.mono fun _ ⟨s,x,_,v⟩ => ⟨s,x,v,v⟩)
    (b.mono fun _ v => ⟨v.2,v.2⟩) r
  exact ⟨F,G,M,Q,y,z,u,v⟩

end YMCS.Marked.CycleTest
end

end

-- CycleCurve
section
/-! Each fixed phase has a holomorphic square profile agreeing with translated window readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

def curve (M : MatrixProfile H D ρ C) (z t : ℂ) :=
  combine z (M.aa t) (M.ab t) (M.ba t) (M.bb t)

theorem curve_regular (M : MatrixProfile H D ρ C) (z : ℂ) :
    DifferentiableOn ℂ (curve M z) (Strip.band (ρ/3)) :=
  (M.a.regular.regular.add (M.b.regular.regular.const_mul (conj z))).add
    ((M.c.regular.regular.const_mul z).add (M.e.regular.regular.const_mul _))

def Panel (D : ι → Twin n m) (ρ : ℝ) (B : ι → ℤ) (i : ι) :=
  full (B i) (breadth (D i).q ρ)

def watch (D : ι → Twin n m) (ρ : ℝ) (B : ι → ℤ) (z : ℂ) (i : ι) :=
  spin (D i) (Panel D ρ B i) (Panel D ρ B i) z

theorem watch_limit (M : MatrixProfile H D ρ C) (z : ℂ) (g : |x| < 8*(ρ/3))
    (t : Tendsto (mid D ρ (fun i => B i+B i)) H (𝓝 x)) :
    Tendsto (watch D ρ B z) H (𝓝 (curve M z x)) := by
  let u (i) := B i + B i
  have y := ((M.a.read u x g t).add ((M.b.read u x g t).const_mul (conj z))).add
    (((M.c.read u x g t).const_mul z).add ((M.e.read u x g t).const_mul (z*conj z)))
  apply y.congr
  intro i
  exact (reduce_spin _ _ _ _).symm

end YMCS.Marked.CycleTest
end

end

-- CycleIdentify
section
/-! A phase need only occur on a sequence accumulating at zero. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

def Series (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) (z : ℂ) :=
  ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧ ∀ j, x j ≠ 0 ∧ |x j| < 8*(ρ/3) ∧
    ∃ B : ι → ℤ, Tendsto (mid D ρ (fun i => B i+B i)) H (𝓝 (x j)) ∧
      Converges H (watch D ρ B z)

theorem Series.identify (s : Series H D ρ z) (p : 0 < ρ)
    (M : MatrixProfile (W:Filter ι) D ρ C) (Q : MatrixProfile (V:Filter ι) D ρ C)
    (l : (W:Filter ι) ≤ H) (r : (V:Filter ι) ≤ H) :
    Set.EqOn (curve M z) (curve Q z) (Strip.band (ρ/3)) := by
  obtain ⟨x,t,u⟩ := s
  apply Strip.identity (band_open _) (band_connected _) (curve_regular M z) (curve_regular Q z)
    (c:=0) (by simp [Strip.band]; positivity) t (.of_forall fun j => (u j).1)
  filter_upwards with j
  obtain ⟨_,w,B,a,y,e⟩ := u j
  have m := watch_limit (B:=B) M z w (a.mono_left l)
  have q := watch_limit (B:=B) Q z w (a.mono_left r)
  exact (tendsto_nhds_unique m (e.mono_left l)).trans (tendsto_nhds_unique (e.mono_left r) q)

lemma extract (a b c d : ℂ) :
    (combine 1 a b c d - combine (-1) a b c d +
      Complex.I * (2*combine Complex.I a b c d - combine 1 a b c d -
        combine (-1) a b c d))/4 = b := by
  simp only [combine,map_one,map_neg,Complex.conj_I]
  linear_combination (-b/2+c/2-Complex.I*d/2)*Complex.I_sq

end YMCS.Marked.CycleTest
end

end

-- CycleRebuild
section
/-! Three disjoint accumulating sequences determine the mixed entry. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

def Detected (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  Series H D ρ 1 ∧ Series H D ρ (-1) ∧ Series H D ρ Complex.I

theorem Detected.equal (s : Detected H D ρ) (p : 0 < ρ)
    (M : MatrixProfile (W:Filter ι) D ρ C) (Q : MatrixProfile (V:Filter ι) D ρ C)
    (l : (W:Filter ι) ≤ H) (r : (V:Filter ι) ≤ H) :
    Set.EqOn M.ab Q.ab (Strip.band (ρ/3)) := by
  intro x y
  have formula {K : Filter ι} (R : MatrixProfile K D ρ C) :
      R.ab x = (curve R 1 x - curve R (-1) x + Complex.I *
        (2*curve R Complex.I x - curve R 1 x - curve R (-1) x))/4 :=
    (extract _ _ _ _).symm
  rw [formula M,formula Q,s.1.identify p M Q l r y,s.2.1.identify p M Q l r y,
    s.2.2.identify p M Q l r y]

theorem Detected.recover [H.NeBot] (s : Detected H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (h : ∀ᶠ i in H, (D i).sidesFit ρ) (b : ∀ᶠ i in H, (D i).four ρ C) :
    Nonempty (Realization H D ρ (4*C)) := by
  obtain ⟨M⟩ := matrix_profile p a h b (Ultrafilter.of_le H)
  apply Known.recover _ p a h b
  intro B x q e
  refine ⟨M.ab x,(tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro V r
  obtain ⟨Q⟩ := matrix_profile p a h b r
  have y : (x:ℂ) ∈ Strip.band (ρ/3) := by simpa [Strip.band] using q
  rw [s.equal p M Q (Ultrafilter.of_le H) r y]
  exact Q.b.read _ _ q (e.mono_left r)

end YMCS.Marked.CycleTest
end

end

-- CycleDyadic
section
/-! One aligned window per dyadic shift, cycling its phase modulo three. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

def color (j : ℕ) : ℂ :=
  if j%3 = 0 then 1 else if j%3 = 1 then -1 else Complex.I

def beginAt (ρ : ℝ) (q : Mesh 1) (j : ℕ) : ℤ :=
  (thin ρ q j:ℤ) - (lengthAt q (5*ρ/2):ℤ)

def segment (ρ : ℝ) (j : ℕ) (q : Mesh 1) :=
  full (beginAt ρ q j) (breadth q ρ)

def starts (D : ι → Twin n m) (ρ : ℝ) (j : ℕ) (i : ι) := beginAt ρ (D i).q j

lemma begin_limit {U : ι → Mesh 1} (p : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0))
    (j : ℕ) : Tendsto (fun i => (beginAt ρ (U i) j:ℝ)*(U i).a) H
      (𝓝 (Strip.offset ρ j-5*ρ/2)) := by
  have y := length_tracks (V:=U) a (offset_pos p j).le
  have l := length_tracks (V:=U) a (by positivity : 0 ≤ 5*ρ/2)
  simpa only [beginAt,thin,Int.cast_sub,Int.cast_natCast,sub_mul] using y.sub l

lemma midpoint_limit (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) (j : ℕ) :
    Tendsto (mid D ρ (fun i => starts D ρ j i + starts D ρ j i)) H
      (𝓝 (2 * Strip.offset ρ j)) := by
  have b := begin_limit (U:=fun i => (D i).q) p a j
  have v := (b.add b).add (count_limit (D:=D) p a)
  rw [show Strip.offset ρ j - 5*ρ/2 + (Strip.offset ρ j - 5*ρ/2) + 5*ρ =
    2 * Strip.offset ρ j by ring] at v
  unfold mid
  simpa only [Smoothed.center,starts,Int.cast_add,add_mul] using v

end YMCS.Marked.CycleTest
end

end

-- CyclePartition
section
/-! Each phase occurs on its own subsequence of the single test. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

def Sampled (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ j, Converges H (watch D ρ (starts D ρ j) (color j))

lemma Sampled.series (v : Sampled H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (d : ℕ) (r : ∀ j, color (3*j+d) = z) :
    Series H D ρ z := by
  have q : Tendsto (fun j => 3*j+d) atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id_eq]; omega) tendsto_id
  refine ⟨fun j => 2 * Strip.offset ρ (3*j+d),?_,fun j => ?_⟩
  · simpa only [Function.comp_apply,mul_zero] using ((offset_tends ρ).comp q).const_mul 2
  have y := offset_pos p (3*j+d)
  have h := v (3*j+d)
  rw [r] at h
  refine ⟨(by positivity : 0 < 2 * Strip.offset ρ (3*j+d)).ne',?_,starts D ρ (3*j+d),
    midpoint_limit p a _,h⟩
  rw [abs_of_pos (by positivity)]
  linarith [offset_le p (3*j+d)]

theorem Sampled.detect (v : Sampled H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) : Detected H D ρ := by
  refine ⟨v.series p a 0 ?_,v.series p a 1 ?_,v.series p a 2 ?_⟩
  all_goals
    intro j
    unfold color
    split_ifs <;> first | rfl | omega

end YMCS.Marked.CycleTest
end

end

-- CycleObserved
section
/-! The displayed readings are real nonnegative squares on the actual moving observation filter. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}
open scoped ComplexOrder

lemma window_ranges (v : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) (j : ℕ) :
    Ranges H U (fun i => segment ρ j (U i)) (3*ρ) (5*ρ) := by
  refine ⟨⟨_,?_,begin_limit v a j⟩,?_⟩
  · rw [abs_le]
    constructor <;> linarith [offset_pos v j,offset_le v j]
  simpa only [segment,full,breadth,Nat.cast_succ,add_mul,one_mul,add_zero] using
    (length_tracks (V:=U) a (by positivity : 0 ≤ 5*ρ)).add a

def RealTests (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ j, Measured H D (fun i => segment ρ j (D i).q) (fun i => segment ρ j (D i).q) (color j)

theorem positive (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (j : ℕ) : ∀ᶠ o in evens X, 0 ≤ watch (S.twin k p) ρ (starts (S.twin k p) ρ j) (color j) o := by
  have y := window_ranges (U:=Observation.grid) v (mesh_shrinks X) j
  exact (spin_at S.leftArm S.rightArm p h a g (by positivity) y y (by linarith) (by linarith)
    (k:=k)).mono fun _ e => e _

end YMCS.Marked.CycleTest
end

end

-- CycleSectors
section
/-! Keep the four diagonal upper bounds while reducing all phase measurements to a sequence. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}
open scoped ComplexOrder

def Table (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  (∃ C : ℝ, ∀ᶠ i in H, (D i).four ρ C) ∧ RealTests H D ρ

theorem needed (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ) :
    Table (evens X) (S.twin k p) ρ := by
  refine ⟨(OneWidth.necessary S p w h a g v).1,fun j => ?_⟩
  have y := window_ranges (U:=Observation.grid) v (mesh_shrinks X) j
  have r := phases_necessary S.leftArm S.rightArm p w h a g y y
    (by positivity) (by linarith) (by positivity) (by linarith)
  unfold color
  split_ifs
  · exact r.1
  · exact r.2.1
  exact r.2.2.1

theorem actual_samples (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (w : RealTests (evens X) (S.twin k p) ρ) :
    Sampled (evens X) (S.twin k p) ρ := by
  intro j
  obtain ⟨x,r⟩ := w j
  refine ⟨x,r.ofReal.congr' ?_⟩
  filter_upwards [positive S k p h a g v j] with o e
  exact Complex.ext rfl (Complex.nonneg_iff.mp e).2

end YMCS.Marked.CycleTest
end

end

-- CycleCriterion
section
/-! One nonnegative square per dyadic translate in the exact fixed-torus criterion. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CycleTest
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {z : ℂ} {B : ι → ℤ} {F : ℂ → ℂ} {U : Set ℂ}

variable {W V : Ultrafilter ι} {G : ℂ → ℂ}

variable {A B₁ B₂ E : ℂ → ℂ} {Z : ℂ}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
variable {U : ι → Mesh 1}
open scoped ComplexOrder

theorem at_cut (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (3*ρ)) (v : 0 < ρ)
    (w : Table (evens X) (S.twin k p) ρ) :
    ∃ z, Tendsto (localRead k p) (evens X) (𝓝 z) := by
  by_cases b : (evens X).NeBot
  · haveI := b
    obtain ⟨C,c⟩ := w.1
    have r := (actual_samples S p h a g v w.2).detect v (mesh_shrinks X)
    obtain ⟨M⟩ := r.recover v (mesh_shrinks X) (S.fits k p h a v (room_small g v)) c
    have t := center_read (realization_limit M) v
    let l := fun j => p (S.index (.inr j))
    refine ⟨_,(t.const_mul (signs l)⁻¹).congr fun o => ?_⟩
    rw [S.regroup k p o]
    exact (S.twin k p o).read_eq.symm
  exact ⟨0,by rw [not_neBot.mp b]; exact tendsto_bot⟩

def Cycle (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ, 0 < ρ ∧
      available X s (3*ρ) ∧ Table (evens X) (S.twin k p) ρ

theorem products_cycle (j : ℕ) : SeparatedProducts (j:ℤ) ↔ Cycle (j:ℤ) := by
  constructor
  · intro f n _ X h z p
    obtain ⟨s,a,⟨S⟩⟩ := SplitGeometry.position z
    have w : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨r,b,y⟩ := ((available_small h a).and w).exists
    have g : available X s (3*(r/3)) := by rwa [show 3*(r/3)=r by ring]
    exact ⟨s,a,S,r/3,by positivity,g,needed S p f h a g (by positivity)⟩
  intro f
  apply (stride_all j covers_two).mpr
  intro n d p X h
  suffices y : Good (j:ℤ) X from y p
  apply all_directions h d
  intro Y y q s
  obtain ⟨x,a,S,ρ,v,g,t⟩ := f n d Y y q s
  exact at_cut S s y a g v t

theorem torus_cycle (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ OneReference (k.natAbs:ℤ) ∧ Cycle (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,← products_cycle]
  exact ⟨fun h => ⟨ref_necessary h.1 h.2,h.2⟩,fun h => ⟨ref_sufficient h.1,h.2⟩⟩

end YMCS.Marked.CycleTest
end

end

-- OuterDelta
section
/-! Second differences of aligned squares are themselves squares of differenced words. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

lemma entry_delta (β : ℝ) (k : ℤ) (A E : Line N) (i j : ℤ) :
    bil β k (A.delta.front i) (E.delta.back j) =
      bil β k (A.front (i-1)) (E.back (j-1)) - bil β k (A.front (i-1)) (E.back (j+1)) -
      (bil β k (A.front (i+1)) (E.back (j-1)) - bil β k (A.front (i+1)) (E.back (j+1))) := by
  simp only [Line.delta]
  have c : Continuous (fun U => E.back (j-1) U - E.back (j+1) U) := E.delta.cb j
  rw [bil_sub_left β k (A.cf _) (A.cf _) c,
    bil_sub_right β k (A.cf _) (E.cb _) (E.cb _),
    bil_sub_right β k (A.cf _) (E.cb _) (E.cb _)]

def piece (β : ℝ) (k : ℤ) (A E : Line N) (d : ℕ) (u v : ℤ) :=
  dual_gram β k (box u d) (box v d) A E

lemma piece_delta (β : ℝ) (k : ℤ) (A E : Line N) (d : ℕ) (u : ℤ) :
    piece β k A.delta E.delta d (u+1) (u+1) =
      piece β k A E d u u - piece β k A E d u (u+2) -
      (piece β k A E d (u+2) u - piece β k A E d (u+2) (u+2)) := by
  have b (i : ℕ) : u+1+↑i-1=u+↑i := by omega
  have c (i : ℕ) : u+1+↑i+1=u+2+↑i := by omega
  simp only [piece,dual_gram,box_sum,entry_delta,b,c,plain,mul_sub,sum_sub_distrib]

end YMCS.Marked.OuterSquares
end

end

-- OuterSquare
section
/-! The off-diagonal blocks depend only on the sum of the starts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

def delta_pieces (T : Twin n m) (d : ℕ) (u : ℤ) :=
  piece (beta 1 T.q.a) T.k T.first.delta T.second.delta d (u+1) (u+1)

def aligned (T : Twin n m) (d : ℕ) (u : ℤ) :=
  piece (beta 1 T.q.a) T.k T.first T.second d u u

lemma piece_eq (T : Twin n m) (d : ℕ) (u v : ℤ) :
    piece (beta 1 T.q.a) T.k T.first T.second d u v = OneWidth.meanAt T d (u+v) :=
  shifted_box T u v d

lemma delta_aligned (T : Twin n m) (d : ℕ) (u : ℤ) :
    delta_pieces T d u =
      aligned T d u - 2*aligned T d (u+1) + aligned T d (u+2) := by
  simp only [delta_pieces,piece_delta,aligned,piece_eq,
    show u+(u+2)=u+1+(u+1) by omega,show u+2+u=u+1+(u+1) by omega]
  ring

def square (T : Twin n m) (d : ℕ) (z : ℂ) (u : ℤ) :=
  spin T (full u d) (full u d) z

lemma delta_square (T : Twin n m) (d : ℕ) (z : ℂ) (u : ℤ) :
    dual_form (beta 1 T.q.a) T.k (box (u+1) d) (box (u+1) d) T.first.delta T.second.delta z =
      square T d z u - 2*square T d z (u+1) + square T d z (u+2) := by
  have y (x : ℤ) : square T d z x =
      combine z (aligned (left T) d x) (aligned T d x) (aligned (swap T) d x)
        (aligned (right T) d x) := rfl
  change combine z (delta_pieces (left T) d u) (delta_pieces T d u) (delta_pieces (swap T) d u)
    (delta_pieces (right T) d u) = _
  simp only [y,delta_aligned,CycleTest.combine]
  ring

end YMCS.Marked.OuterSquares
end

end

-- OuterConvex
section
/-! Signed aligned squares are convex throughout any common admissible interval of starts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

open scoped ComplexOrder

lemma delta_support (w : Admits e A 0 (2*(l:ℤ)+1)) (b : d ≤ l)
    (p : -(l:ℤ) ≤ u) (q : u+2 ≤ l) :
    BoxSquare.Supports e (box (u+1) d) A.delta := by
  intro i
  have y := box_fits (u+1) d i
  apply w.delta
  · omega
  omega

def realSquare (T : Twin n m) (d : ℕ) (z : ℂ) (u : ℤ) := (square T d z u).re

theorem convex_square (y : T.sidesFit x) (h : d ≤ breadth T.q x) (z : ℂ) :
    Bend (realSquare T d z) (-(breadth T.q x:ℤ)) (breadth T.q x) := by
  obtain ⟨r,e,a,b⟩ := y
  intro u p q
  have f : Walk e T.first 0 (2*(breadth T.q x:ℤ)+1) := walking e _ _ _ T.p a
  have g : Walk e T.second 0 (2*(breadth T.q x:ℤ)+1) := walking e _ _ _ T.s b
  have v := dual_form_nonneg (delta_support f.link h p q) (delta_support g.link h p q)
    (beta_pos T.q).le T.k z
  rw [delta_square] at v
  have t := (Complex.nonneg_iff.mp v).1
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero] at t
  unfold realSquare
  linarith only [t]

end YMCS.Marked.OuterSquares
end

end

-- OuterParallel
section
/-! Bounds on the two opposite phases control all four side norms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

lemma sum_squares (T : Twin n m) (d : ℕ) (u : ℤ) :
    realSquare T d 1 u + realSquare T d (-1) u =
      2*(smear T.first (beta 1 T.q.a) T.k (box u d) +
        smear T.second (beta 1 T.q.a) T.k (box u d)) := by
  change (dual_form (beta 1 T.q.a) T.k (box u d) (box u d) T.first T.second 1).re +
    (dual_form (beta 1 T.q.a) T.k (box u d) (box u d) T.first T.second (-1)).re = _
  simp only [dual_form,map_one,map_neg,mul_one,one_mul,neg_mul,mul_neg,neg_neg,
    Complex.add_re,Complex.neg_re]
  unfold dual_gram smear Line.entry
  ring

def Across (T : Twin n m) (d : ℕ) (z : ℂ) (C : ℝ) :=
  ∀ u : ℤ, -2*(d:ℤ) ≤ u → u ≤ d → realSquare T d z u ≤ C

lemma bound_four (w : T.sidesFit ρ) (p : Across T (breadth T.q ρ) 1 C)
    (q : Across T (breadth T.q ρ) (-1) x) : T.four ρ ((C+x)/2) := by
  obtain ⟨i,j,l,r⟩ := side_nonnegative w
  have a := add_le_add (p _ le_rfl (by omega)) (q _ le_rfl (by omega))
  have b := add_le_add (p _ (by omega) le_rfl) (q _ (by omega) le_rfl)
  rw [sum_squares] at a b
  unfold leftBox at i l
  unfold rightBox at j r
  unfold Twin.four boxesBelow leftBox rightBox
  exact ⟨⟨by linarith only [a,l],by linarith only [b,r]⟩,
    ⟨by linarith only [a,i],by linarith only [b,j]⟩⟩

end YMCS.Marked.OuterSquares
end

end

-- OuterOutside
section
/-! Two distinct exterior starts bound every interior square of the same phase. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

def bracket (T : Twin n m) (ρ : ℝ) (a b : ℤ) :=
  -(breadth T.q (128*ρ):ℤ) ≤ a ∧ a ≤ -2*(breadth T.q ρ:ℤ) ∧
    (breadth T.q ρ:ℤ) ≤ b ∧ b ≤ (breadth T.q (128*ρ):ℤ)

theorem two_anchors (w : T.sidesFit (128*ρ)) (g : bracket T ρ u v) (z : ℂ)
    (a : realSquare T (breadth T.q ρ) z u ≤ C)
    (b : realSquare T (breadth T.q ρ) z v ≤ C) :
    Across T (breadth T.q ρ) z C := by
  obtain ⟨q,i,j,y⟩ := g
  have l := Nat.cast_le.mp (j.trans y)
  intro t r h
  exact ((convex_square w l z).edges q (i.trans r) (h.trans j) y).elim
    (fun k => k.trans a) (fun k => k.trans b)

def shortSide (j : ℕ) : ℤ := if j%2 = 0 then 1 else -1

def shift (ρ : ℝ) (j : ℕ) := (shortSide j:ℝ) * Strip.offset (128*ρ) j

def anchor (ρ : ℝ) (q : Mesh 1) (j : ℕ) :=
  shortSide j * ↑(thin (128*ρ) q j) - (lengthAt q (5*ρ/2):ℤ)

lemma anchor_limit (v : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) (j : ℕ) :
    Tendsto (fun i => (anchor ρ (U i) j:ℝ)*(U i).a) H (𝓝 (shift ρ j-5*ρ/2)) := by
  have y := length_tracks (V:=U) a (offset_pos (by positivity : 0 < 128*ρ) j).le
  have l := length_tracks (V:=U) a (by positivity : 0 ≤ 5*ρ/2)
  simpa only [anchor,thin,shift,Int.cast_mul,Int.cast_sub,Int.cast_natCast,sub_mul,mul_assoc]
    using (y.const_mul (shortSide j:ℝ)).sub l

end YMCS.Marked.OuterSquares
end

end

-- OuterOrder
section
/-! The first five indices straddle both side intervals after rounding. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

lemma straddle (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (l₁ : -5*(128*ρ) < shift ρ j-5*ρ/2) (l₂ : shift ρ j-5*ρ/2 < -2*(5*ρ))
    (r₁ : 5*ρ < shift ρ l-5*ρ/2) (r₂ : shift ρ l-5*ρ/2 < 5*(128*ρ)) :
    ∀ᶠ i in H, bracket (D i) ρ (anchor ρ (D i).q j) (anchor ρ (D i).q l) := by
  have v := anchor_limit (U:=fun i => (D i).q) p a j
  have w := anchor_limit (U:=fun i => (D i).q) p a l
  have b := count_limit (D:=D) p a
  have c := count_limit (D:=D) (by positivity : 0 < 128*ρ) a
  rw [neg_mul] at l₁
  filter_upwards [c.neg.eventually_lt v l₁,v.eventually_lt (b.const_mul (-2)) l₂,
    b.eventually_lt w r₁,w.eventually_lt c r₂] with i y z t u
  rw [← neg_mul] at y
  rw [← mul_assoc] at z
  have f := (D i).q.pos
  unfold bracket
  exact ⟨by exact_mod_cast le_of_mul_le_mul_right y.le f,
    by exact_mod_cast le_of_mul_le_mul_right z.le f,
    by exact_mod_cast le_of_mul_le_mul_right t.le f,
    by exact_mod_cast le_of_mul_le_mul_right u.le f⟩

lemma initial_anchors (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) :
    ∀ᶠ i in H, bracket (D i) ρ (anchor ρ (D i).q 3) (anchor ρ (D i).q 0) ∧
      bracket (D i) ρ (anchor ρ (D i).q 1) (anchor ρ (D i).q 4) := by
  apply Eventually.and
  · apply straddle p a <;> norm_num [shift,shortSide,Strip.offset] <;> linarith
  apply straddle p a <;> norm_num [shift,shortSide,Strip.offset] <;> linarith

end YMCS.Marked.OuterSquares
end

end

-- OuterBounds
section
/-! Convergence of four terms of the sequence supplies all side bounds. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

def startAt (D : ι → Twin n m) (ρ : ℝ) (j : ℕ) (i : ι) := anchor ρ (D i).q j

def reading (D : ι → Twin n m) (ρ : ℝ) (j : ℕ) (i : ι) :=
  realSquare (D i) (breadth (D i).q ρ) (color j) (startAt D ρ j i)

def SequenceTest (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ j, ∃ y : ℝ, Tendsto (reading D ρ j) H (𝓝 y)

lemma SequenceTest.bound (y : SequenceTest H D ρ) (j : ℕ) :
    ∃ C : ℝ, ∀ᶠ i in H, reading D ρ j i ≤ C := by
  obtain ⟨x,a⟩ := y j
  exact ⟨_,(a.eventually (gt_mem_nhds (lt_add_one x))).mono fun _ t => t.le⟩

theorem SequenceTest.four (y : SequenceTest H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (g : ∀ᶠ i in H, (D i).sidesFit (128*ρ)) (v : ∀ᶠ i in H, (D i).sidesFit ρ) :
    ∃ C : ℝ, ∀ᶠ i in H, (D i).four ρ C := by
  obtain ⟨b,s⟩ := y.bound 0
  obtain ⟨c,t⟩ := y.bound 1
  obtain ⟨d,h⟩ := y.bound 3
  obtain ⟨e,r⟩ := y.bound 4
  refine ⟨(max d b + max c e)/2,?_⟩
  filter_upwards [v,g,initial_anchors p a,s,t,h,r] with i k f z w x u l
  apply bound_four k
  · exact two_anchors f z.1 1 (u.trans (le_max_left _ _)) (w.trans (le_max_right _ _))
  exact two_anchors f z.2 (-1) (x.trans (le_max_left _ _)) (l.trans (le_max_right _ _))

end YMCS.Marked.OuterSquares
end

end

-- OuterTrack
section
/-! The unmeasured limiting center is approached from both sides. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

lemma shift_abs (p : 0 < ρ) (j : ℕ) : |shift ρ j| = Strip.offset (128*ρ) j := by
  rw [shift,abs_mul,abs_of_pos (offset_pos (by positivity) j)]
  unfold shortSide
  split <;> simp

lemma shift_small (p : 0 < ρ) : Tendsto (fun j => 2 * shift ρ j) atTop (𝓝 0) := by
  have h := offset_tends (128*ρ)
  have q : Tendsto (shift ρ) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact h.congr fun j => by rw [dist_zero_right,Real.norm_eq_abs,shift_abs p]
  simpa only [mul_zero] using q.const_mul 2

lemma mid_limit (p : 0 < ρ) (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) (j : ℕ) :
    Tendsto (mid D ρ (fun i => startAt D ρ j i + startAt D ρ j i)) H
      (𝓝 (2 * shift ρ j)) := by
  have b := anchor_limit (U:=fun i => (D i).q) p a j
  have v := (b.add b).add (count_limit (D:=D) p a)
  rw [show shift ρ j - 5*ρ/2 + (shift ρ j - 5*ρ/2) + 5*ρ =
    2 * shift ρ j by ring] at v
  unfold mid
  simpa only [Smoothed.center,startAt,Int.cast_add,add_mul] using v

end YMCS.Marked.OuterSquares
end

end

-- OuterTail
section
/-! All three phase subsequences pass through the narrow analytic strip. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

def Converging (H : Filter ι) (D : ι → Twin n m) (ρ : ℝ) :=
  ∀ j, Converges H (watch D ρ (startAt D ρ j) (CycleTest.color j))

lemma Converging.series (y : Converging H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0))
    (d : ℕ) (r : ∀ j, CycleTest.color (3*j+d) = z) : Series H D ρ z := by
  have t := shift_small p
  have u := t.abs
  rw [abs_zero] at u
  obtain ⟨n,b⟩ := eventually_atTop.mp (u.eventually
    (gt_mem_nhds (by positivity : 0 < 8*(ρ/3))))
  let w (j : ℕ) := 3*(j+n)+d
  have c : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun j => by simp only [id_eq,w]; omega) tendsto_id
  refine ⟨_,t.comp c,fun j => ?_⟩
  have h : shift ρ (w j) ≠ 0 := abs_pos.mp (by rw [shift_abs p]; exact offset_pos (by positivity) _)
  have g := y (w j)
  rw [show CycleTest.color (w j) = z from r _] at g
  exact ⟨mul_ne_zero (by norm_num) h,b (w j) (by unfold w; omega),startAt D ρ (w j),
    mid_limit p a _,g⟩

theorem Converging.detect (y : Converging H D ρ) (p : 0 < ρ)
    (a : Tendsto (fun i => (D i).q.a) H (𝓝 0)) : Detected H D ρ := by
  refine ⟨y.series p a 0 ?_,y.series p a 1 ?_,y.series p a 2 ?_⟩
  all_goals
    intro j
    unfold CycleTest.color
    split_ifs <;> first | rfl | omega

end YMCS.Marked.OuterSquares
end

end

-- OuterSites
section
/-! The full alternating sequence is supported inside the available region. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
open scoped ComplexOrder

def window (ρ : ℝ) (j : ℕ) (q : Mesh 1) :=
  full (anchor ρ q j) (breadth q ρ)

lemma ranges (v : 0 < ρ) (a : Tendsto (fun i => (U i).a) H (𝓝 0)) (j : ℕ) :
    Ranges H U (fun i => window ρ j (U i)) (128*ρ) (5*ρ) := by
  refine ⟨⟨_,?_,anchor_limit v a j⟩,?_⟩
  · have z : |shift ρ j| ≤ 128*ρ := (shift_abs v _).trans_le (offset_le (by positivity) _)
    rw [abs_le] at z ⊢
    constructor <;> linarith
  simpa only [window,full,breadth,Nat.cast_succ,add_mul,one_mul,add_zero] using
    (length_tracks (V:=U) a (by positivity : 0 ≤ 5*ρ)).add a

theorem nonnegative (S : Sectors X s) (k : ℤ) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (128*ρ)) (v : 0 < ρ)
    (j : ℕ) : ∀ᶠ o in evens X,
      0 ≤ watch (S.twin k p) ρ (startAt (S.twin k p) ρ j) (color j) o := by
  have y := ranges (U:=Observation.grid) v (mesh_shrinks X) j
  exact (spin_at S.leftArm S.rightArm p h a g (by positivity) y y (by linarith) (by linarith)
    (k:=k)).mono fun _ e => e _

end YMCS.Marked.OuterSquares
end

end

-- OuterTests
section
/-! The original separated-product limit implies the alternating scalar test. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
open scoped ComplexOrder

theorem scalar_necessary (S : Sectors X s) (p : Fin n → Label) (w : SeparatedProducts k)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (128*ρ)) (v : 0 < ρ) :
    SequenceTest (evens X) (S.twin k p) ρ := by
  intro j
  have y := ranges (U:=Observation.grid) v (mesh_shrinks X) j
  have r := phases_necessary S.leftArm S.rightArm p w h a g y y
    (by positivity) (by linarith) (by positivity) (by linarith)
  unfold reading CycleTest.color
  split_ifs
  · exact r.1
  · exact r.2.1
  exact r.2.2.1

theorem complex_tests (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (128*ρ)) (v : 0 < ρ)
    (w : SequenceTest (evens X) (S.twin k p) ρ) :
    Converging (evens X) (S.twin k p) ρ := by
  intro j
  obtain ⟨x,r⟩ := w j
  refine ⟨x,r.ofReal.congr' ?_⟩
  filter_upwards [nonnegative S k p h a g v j] with o e
  exact Complex.ext rfl (Complex.nonneg_iff.mp e).2

end YMCS.Marked.OuterSquares
end

end

-- OuterTarget
section
/-! The reference pair and a single alternating sequence of real squares characterize the fixed-torus target. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.OuterSquares
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison Torus.Bridge
open Shell Shell.LocalPhase Shell.MarkFlow Shell.Unpaired
open Assembly Refinement SiteRegularity SplitGeometry TwoWidths Strip PeriodTest OneWidth Smoothed CycleTest
open Half Reversal LinkRP
variable {N : Shape} {k : ℤ} {L : Period} {q : Mesh 1} {n : ℕ}
variable {R P : Selection} {o : ℕ+} {θ τ δ : ℝ}


variable {m d j l h : ℕ} {u v : ℤ} {ρ C x y : ℝ} {T : Twin n m}
variable {ι : Type*} {H : Filter ι} {D : ι → Twin n m}

variable {β : ℝ} {z : ℂ} {r : ℕ} {e : (N 2).val = r+1+r+1}
variable {A E : Line N}

variable {U : ι → Mesh 1} {B : ι → ℤ}

variable {X : Samples n} {s : ℝ} {p : Fin n → Label}
open scoped ComplexOrder

theorem from_scalar (S : Sectors X s) (p : Fin n → Label)
    (h : X ∈ separated n) (a : Clear (times X) s) (g : available X s (128*ρ)) (v : 0 < ρ)
    (w : SequenceTest (evens X) (S.twin k p) ρ) :
    ∃ z, Tendsto (localRead k p) (evens X) (𝓝 z) := by
  by_cases b : (evens X).NeBot
  · haveI := b
    have d := S.fits k p h a v (fun i => by linarith [g i])
    obtain ⟨C,c⟩ := w.four v (mesh_shrinks X) (S.fits k p h a (by positivity) g) d
    have r := (complex_tests S p h a g v w).detect v (mesh_shrinks X)
    obtain ⟨M⟩ := r.recover v (mesh_shrinks X) d c
    have t := center_read (realization_limit M) v
    let l := fun j => p (S.index (.inr j))
    refine ⟨_,(t.const_mul (signs l)⁻¹).congr fun o => ?_⟩
    rw [S.regroup k p o]
    exact (S.twin k p o).read_eq.symm
  exact ⟨0,by rw [not_neBot.mp b]; exact tendsto_bot⟩

def SingleSequence (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ X ∈ separated n, splittable X → ∀ p : Fin n → Label,
    ∃ s : ℝ, Clear (times X) s ∧ ∃ S : Sectors X s, ∃ ρ : ℝ, 0 < ρ ∧
      available X s (128*ρ) ∧ SequenceTest (evens X) (S.twin k p) ρ

theorem products_single_sequence (j : ℕ) : SeparatedProducts (j:ℤ) ↔ SingleSequence (j:ℤ) := by
  constructor
  · intro f n _ X h z p
    obtain ⟨s,a,⟨S⟩⟩ := SplitGeometry.position z
    have w : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    obtain ⟨r,b,y⟩ := ((available_small h a).and w).exists
    have g : available X s (128*(r/128)) := by rwa [show 128*(r/128)=r by ring]
    exact ⟨s,a,S,r/128,by positivity,g,scalar_necessary S p f h a g (by positivity)⟩
  intro f
  apply (stride_all j covers_two).mpr
  intro n d p X h
  suffices y : Good (j:ℤ) X from y p
  apply all_directions h d
  intro Y y q s
  obtain ⟨x,a,S,ρ,v,g,t⟩ := f n d Y y q s
  exact from_scalar S s y a g v t

theorem torus_single_sequence (k : ℤ) {g R : ℝ} (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ OneReference (k.natAbs:ℤ) ∧ SingleSequence (k.natAbs:ℤ) := by
  rw [reduced_abs k a b,← products_single_sequence]
  exact ⟨fun h => ⟨ref_necessary h.1 h.2,h.2⟩,fun h => ⟨ref_sufficient h.1,h.2⟩⟩

end YMCS.Marked.OuterSquares
end

end

-- MidpointClock
section
/-! A single-time word reflects to a pure translation by an odd number of links. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

def Slice (x : Fin n → Site N) (b : ℤ) := ∀ i, x i 2 = (b:ZMod (N 2).val)

lemma reflected (l : Slice x b) (u : ℤ) :
    reflectSite ∘ later x u = later x (-(2*b+1)-u) := by
  funext i t
  by_cases e : t = 2
  · subst t
    simp [reflectSite,rev,mirror,later,clockStep,l i]
    ring
  simp [reflectSite,rev,mirror,later,clockStep,e]

lemma unshifted (x : Fin n → Site N) : later x 0 = x := by
  funext i
  simp [later,clock_zero]

lemma time_period (x : Fin n → Site N) (u : ℤ) :
    later x (u+↑(N 2).val) = later x u := by
  have e : clockStep N (↑(N 2).val) = 0 := by simp [clockStep]
  funext i
  simp only [later,clock_add,e,add_zero]

lemma reverse_clock (l : Slice x b) (w : u+v+2*(2*b+1) = ↑(N 2).val) :
    reflectSite ∘ later x (u+(2*b+1)) = later x v := by
  rw [reflected l,show -(2*b+1)-(u+(2*b+1))=v-↑(N 2).val by omega]
  simpa only [sub_add_cancel] using (time_period x (v-↑(N 2).val)).symm

end YMCS.Marked.Midpoint
end

end

-- MidpointSymmetry
section
/-! Translation invariance and exchange of factors give exact reflection about half the time circumference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {P : SlowModes.Path n} {s : ListSpectrum}

lemma reverse_pair (l : Slice x b) (w : u+v+2*(2*b+1) = ↑(N 2).val)
    (a β : ℝ) (k : ℤ) (p : Fin n → Label) :
    crossed a β k p (later x u) p x = crossed a β k p (later x v) p x := by
  have y := cross_move a β k p x p x u 0 (-(2*b+1)-u)
  rw [unshifted,show u+(-(2*b+1)-u)=-(2*b+1) by omega,
    show 0-(-(2*b+1)-u)=u+(2*b+1) by omega] at y
  have z := reflected l 0
  rw [unshifted,sub_zero] at z
  rw [y,crossed,crossed,reverse_clock l w,← z]
  apply congrArg (expectation β k)
  funext U
  exact mul_left_comm _ _ _ |>.trans (congrArg (_ * ·) (mul_comm _ _) |>.trans (mul_left_comm _ _ _))

def Centered (P : SlowModes.Path n) (h : ℕ) := ∃ b : ℤ, Slice P.sites b ∧
  2*(2*P.origin + ↑(P.stride*h:ℕ) + (2*b+1)) = ↑(P.grid.sides 2).val

theorem palindrome (v : Centered P h) (k : ℤ) (e : j+m=2*h) :
    readings k P j = readings k P m := by
  obtain ⟨b,l,w⟩ := v
  apply reverse_pair l
  have s := congrArg (fun t : ℕ => (↑(P.stride*t:ℕ):ℤ)) e
  simp only [Nat.mul_add,Nat.mul_left_comm P.stride 2,Int.natCast_add,Int.natCast_mul,
    Nat.cast_ofNat] at s w ⊢
  linarith

end YMCS.Marked.Midpoint
end

end

-- MidpointSlopes
section
/-! The finite spectral second differences force monotonicity up to the midpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {P : SlowModes.Path n} {s : ListSpectrum}

lemma slopes (s : ListSpectrum) (h : j ≤ m) :
    moment s (j+1) - moment s j ≤ moment s (m+1) - moment s m := by
  induction h with
  | refl => exact le_rfl
  | @step m _ t =>
    have e := curve_positive s m
    unfold curve at e
    change moment s (j+1) - moment s j ≤ moment s (m+2) - moment s (m+1)
    linarith only [e,t]

lemma down (s : ListSpectrum) (z : moment s h = moment s (h+2)) (l : j ≤ m) (t : m ≤ h+1) :
    moment s m ≤ moment s j := by
  have u := curve_positive s h
  unfold curve at u
  have v : moment s (h+1) ≤ moment s h := by linarith only [z,u]
  induction l with
  | refl => exact le_rfl
  | @step m _ ih =>
    have w := slopes s (show m ≤ h by omega)
    exact le_trans (by linarith only [v,w] : moment s (m+1) ≤ moment s m)
      (ih (by omega))

theorem decreasing_to_center (v : Centered P h) (w : covers P (h+1))
    (k : ℤ) (l : j ≤ m) (t : m ≤ h) : (readings k P m).re ≤ (readings k P j).re := by
  obtain ⟨s,y⟩ := path_measurement k w
  rw [y _ (by omega),y _ (by omega),Complex.ofReal_re,Complex.ofReal_re]
  cases h with
  | zero => rw [show j = m by omega]
  | succ h =>
    have g := palindrome v k (show h+(h+2)=2*(h+1) by omega)
    rw [y _ (by omega),y _ (by omega),Complex.ofReal_inj] at g
    exact down s g l t

end YMCS.Marked.Midpoint
end

end

-- MidpointRun
section
/-! Paths extending from an equal-time word up to half the circumference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

structure Round (H : Filter ι) (P : ι → SlowModes.Path n) (L : ι → ℕ) : Prop where
  pos : ∀ i, 0 < spacing (P i)
  fine : Tendsto (steps P) H (𝓝 0)
  long : Recedes H (steps P) L
  midpoint : ∀ᶠ i in H, Centered (P i) (L i) ∧ covers (P i) (L i+1)

lemma covers_less {P : SlowModes.Path n} (b : covers P h) (l : j ≤ h) : covers P j := by
  obtain ⟨r,u,w,e,y,z,q⟩ := b
  exact ⟨r,u,w,e,y,z,by have := Nat.mul_le_mul_left P.stride l; omega⟩

lemma Round.exhausts (v : Round H P L) : Exhausts H P L :=
  ⟨v.pos,v.fine,v.long,v.midpoint.mono fun _ h => covers_less h.2 (Nat.le_succ _)⟩

lemma Round.drops (v : Round H P L) (k : ℤ) :
    ∀ᶠ i in H, ∀ u w : ℕ, u ≤ w → w ≤ L i →
      (readings k (P i) w).re ≤ (readings k (P i) u).re := by
  filter_upwards [v.midpoint] with i h _ _ l t
  exact decreasing_to_center h.1 h.2 k l t

def PairTest (H : Filter ι) (k : ℤ) (P : ι → SlowModes.Path n)
    (L : ι → ℕ) (μ : ℝ) : Prop :=
  ∃ (M : ι → ℕ) (C : ℝ), Tendsto M H atTop ∧ ∀ᶠ i in H,
    unitGrid (steps P) i * (M i+2) ≤ L i ∧
    ObservableGap.probe k P i (M i) - ObservableGap.probe k P i (M i+1) ≤ C * (exp (-μ))^(M i)

end YMCS.Marked.Midpoint
end

end

-- MidpointPair
section
/-! Only the first difference of two late probes is needed on an equal-time circle. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

theorem PairTest.late (v : Round H P L) (g : PairTest H k P L μ) :
    LateTest H k P L μ := by
  obtain ⟨M,C,z,a⟩ := g
  refine ⟨M,C,z,?_⟩
  filter_upwards [a,v.drops k] with i r b
  have d : ObservableGap.probe k P i (M i+2) ≤ ObservableGap.probe k P i (M i+1) :=
    b _ _ (Nat.mul_le_mul_left _ (Nat.le_succ _)) r.1
  exact ⟨r.1,by unfold curve; linarith only [r.2,d]⟩

lemma pair_eventual (u : Exhausts H P L) (v : Observes H k P B) (g : TraceLaw B μ) (n : ℕ) :
    ∀ᶠ i in H, unitGrid (steps P) i*(n+1+2) ≤ L i ∧
      ObservableGap.probe k P i (n+1) - ObservableGap.probe k P i (n+1+1) ≤
        ((B 1).re+1) * (exp (-μ))^n := by
  obtain ⟨ρ,w,r,_⟩ := g
  have y := w.samples r n (n+1)
  have b : (B ↑(n+1:ℕ)).re - (B ↑(n+1+1:ℕ)).re ≤ (B 1).re * (exp (-μ))^n := by
    rw [← exp_nat_mul,mul_neg,mul_comm (B 1).re]
    simpa only [Nat.cast_add,Nat.cast_one,neg_mul] using y
  have p := b.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (exp_pos _) n))
  have e := (probe_limit u v (n+1)).sub (probe_limit u v (n+1+1))
  exact (u.length.within u.pos (units_track u.pos u.fine (n+1+2))).and
    ((e.eventually (gt_mem_nhds p)).mono fun _ a => a.le)

end YMCS.Marked.Midpoint
end

end

-- MidpointAnswer
section
/-! Exact gapped convergence criterion for time-slice words on an expanding circle. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

lemma pair_necessary (u : Exhausts H P L) (v : Observes H k P B) (g : TraceLaw B μ) :
    PairTest H k P L μ := by
  obtain ⟨N,r,t⟩ := select_slowly u.pos u.fine (pair_eventual u v g)
  refine ⟨fun i => N i+1,((B 1).re+1)/exp (-μ),
    tendsto_atTop_mono (fun i => Nat.le_succ (N i)) r,?_⟩
  filter_upwards [t] with i h
  refine ⟨h.1,h.2.trans_eq ?_⟩
  rw [pow_succ]
  field_simp

theorem pair_criterion [H.NeBot] (p : 0 < μ) (u : Round H P L) :
    (∃ B, Observes H k P B ∧ TraceLaw B μ) ↔
      (∃ F, IntegerData H k P F) ∧ NoLoss H k P ∧ PairTest H k P L μ := by
  constructor
  · rintro ⟨B,v,g⟩
    exact ⟨⟨fun j => (B j).re,fun j _ => probe_limit u.exhausts v j⟩,
      drop_necessary u.exhausts v g,pair_necessary u.exhausts v g⟩
  rintro ⟨f,c,t⟩
  exact (integer_criterion p u.exhausts).mpr ⟨f,c,t.late u⟩

end YMCS.Marked.Midpoint
end

end

-- MidpointCompact
section
/-! Time reflection replaces any assumed bound at the far edge of the interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

structure Model (H : Filter ι) (k : ℤ) (P : ι → SlowModes.Path n) (L : ι → ℕ)
    (S : ι → ListSpectrum) (C : ℝ) : Prop where
  circle : Round H P L
  origin : ∀ᶠ i in H, (readings k (P i) 0).re ≤ C
  exact_readings : ∀ᶠ i in H, ∀ j ≤ L i, readings k (P i) j = (moment (S i) j:ℂ)

lemma Model.along (w : Model H k P L S C) (t : Tendsto f K H) :
    Model K k (P ∘ f) (L ∘ f) (S ∘ f) C :=
  ⟨⟨fun _ => w.circle.pos _,w.circle.fine.comp t,Tendsto.comp w.circle.long t,
    t.eventually w.circle.midpoint⟩,t.eventually w.origin,t.eventually w.exact_readings⟩

lemma Model.mass (w : Model H k P L S C) :
    ∀ᶠ i in H, (Laws (steps P) S i).mass ≤ C.toNNReal := by
  filter_upwards [w.exact_readings,w.origin] with i e b
  rw [e _ (Nat.zero_le _),Complex.ofReal_re,← original_mass (steps P) S i,heat_zero] at b
  exact NNReal.coe_le_coe.mp (b.trans (Real.le_coe_toNNReal _))

theorem Model.bounded (w : Model H k P L S C) : Limited H (steps P) S := by
  apply limited_endpoints (C:=C+C) w.circle.pos w.circle.long
  filter_upwards [w.exact_readings,w.origin,w.circle.drops k] with i e b r
  have v := add_le_add b ((r 0 (L i) (Nat.zero_le _) le_rfl).trans b)
  rwa [e _ (Nat.zero_le _),e _ le_rfl,Complex.ofReal_re,Complex.ofReal_re] at v

end YMCS.Marked.Midpoint
end

end

-- MidpointExtract
section
/-! One bounded initial reading gives compactness on every strictly positive time interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

theorem Model.limit (w : Model H k P L S C)
    (z : Tendsto (Laws (steps P) S) H (𝓝 ν)) :
    Cluster H k P 0 ν := by
  refine ⟨?_,?_,by simp⟩
  · apply (initial z).ofReal.congr'
    filter_upwards [w.exact_readings] with i e
    exact (e _ (Nat.zero_le _)).symm
  intro t q J g
  rw [← positive_time ν q]
  apply (w.bounded.recover w.circle.pos z q g).ofReal.congr'
  filter_upwards [w.exact_readings,w.circle.long.within w.circle.pos g] with i e r
  exact (e _ r).symm

theorem Round.compact (v : Round H P L)
    (b : ∀ᶠ i in H, (readings k (P i) 0).re ≤ C) (u : (U:Filter ι) ≤ H) :
    ∃ ν, Cluster (U:Filter ι) k P 0 ν := by
  obtain ⟨S,h⟩ := select_lists k v.exhausts.room
  have w : Model H k P L S C := ⟨v,b,h⟩
  have y : {ν : FiniteMeasure Heat | ν.mass ≤ C.toNNReal} ∈ U.map (Laws (steps P) S) :=
    w.mass.filter_mono u
  obtain ⟨ν,_,e⟩ := (isCompact_setOf_finiteMeasure_le_of_compactSpace Heat C.toNNReal).ultrafilter_le_nhds' _ y
  exact ⟨ν,(w.along (f:=id) (tendsto_id.mono_right u)).limit e⟩

theorem extract {P : ℕ → SlowModes.Path n} {L : ℕ → ℕ} (v : Round atTop P L)
    (b : ∀ᶠ i in atTop, (readings k (P i) 0).re ≤ C) :
    ∃ (σ : ℕ → ℕ) (ν : FiniteMeasure Heat), StrictMono σ ∧ Cluster atTop k (P ∘ σ) 0 ν := by
  obtain ⟨S,h⟩ := select_lists k v.exhausts.room
  have w : Model atTop k P L S C := ⟨v,b,h⟩
  obtain ⟨ν,σ,r,z⟩ := heat_compact (Laws (steps P) S) C.toNNReal w.mass
  exact ⟨σ,ν,r,(w.along r.tendsto_atTop).limit z⟩

end YMCS.Marked.Midpoint
end

end

-- MidpointWhole
section
/-! No late decay test is needed to reconstruct the complete positive law without a gap. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

lemma lifted_limit (v : Round H P L) (t : IntegerData H k P F)
    (c : NoLoss H k P) (u : (U:Filter ι) ≤ H) :
    ∃ ν, Determines F ν ∧ Observes (U:Filter ι) k P (cont ν) := by
  obtain ⟨_,a⟩ := t.start v.exhausts c
  obtain ⟨ν,z⟩ := v.compact a u
  have x : Exhausts (U:Filter ι) P L := along_exhaust v.exhausts (f:=id) (tendsto_id.mono_right u)
  have l : NoLoss (U:Filter ι) k P := along_no_loss c (f:=id) (tendsto_id.mono_right u)
  exact ⟨ν,determines z x (fun j y => (t _ y).mono_left u),z.full x (z.join x l)⟩

theorem observed [H.NeBot] (v : Round H P L) (t : IntegerData H k P F) (c : NoLoss H k P) :
    ∃ ν, Observes H k P (cont ν) := by
  obtain ⟨ν,a,_⟩ := lifted_limit v t c (Ultrafilter.of_le H)
  refine ⟨ν,fun x p j e => (tendsto_iff_ultrafilter _ _ _).mpr ?_⟩
  intro U u
  obtain ⟨η,b,l⟩ := lifted_limit v t c u
  have r : SamePowers ν η := fun n y => (a n y).symm.trans (b n y)
  rw [cont,r.unique p]
  exact l _ p _ (e.mono_left u)

theorem round_criterion [H.NeBot] (v : Round H P L) :
    (∃ B, Observes H k P B ∧ TraceLaw B 0) ↔ (∃ F, IntegerData H k P F) ∧ NoLoss H k P := by
  constructor
  · rintro ⟨B,y,g⟩
    exact ⟨⟨_,fun j _ => probe_limit v.exhausts y j⟩,drop_necessary v.exhausts y g⟩
  rintro ⟨⟨F,t⟩,c⟩
  obtain ⟨ν,h⟩ := observed v t c
  refine ⟨_,h,spectral ν,?_,by simp,fun _ _ => ?_⟩
  · simpa only [cont,Complex.ofReal_re] using spectral_laplace ν
  simp only [cont,Complex.ofReal_re]

end YMCS.Marked.Midpoint
end

end

-- MidpointSchedule
section
/-! Pick consecutive unit probes just short of the exact midpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

variable {α : ℝ}

def width (P : ι → SlowModes.Path n) (i : ι) := unitGrid (steps P) i
def times (P : ι → SlowModes.Path n) (L : ι → ℕ) (i : ι) := L i / width P i

lemma Round.unit (v : Round H P L) :
    Tendsto (fun i => (width P i:ℝ)*spacing (P i)) H (𝓝 1) :=
  step_tracks v.pos v.fine zero_le_one

lemma Round.width_pos (v : Round H P L) : ∀ᶠ i in H, 0 < width P i := by
  filter_upwards [v.unit.eventually (lt_mem_nhds zero_lt_one)] with i p
  by_contra! r
  simp [Nat.eq_zero_of_le_zero r] at p

lemma Round.times (v : Round H P L) : Tendsto (times P L) H atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [v.width_pos,v.long.within v.pos (units_track v.pos v.fine j)] with i p t
  rw [Midpoint.times,Nat.le_div_iff_mul_le p,Nat.mul_comm]
  exact t

def late (P : ι → SlowModes.Path n) (L : ι → ℕ) (i : ι) := times P L i - 2

lemma Round.late (v : Round H P L) : Tendsto (late P L) H atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [v.times.eventually (eventually_ge_atTop (j+2))] with i p
  exact Nat.le_sub_of_add_le p

lemma arithmetic (j d : ℕ) (p : 0 < d) (r : 2 ≤ j/d) :
    d*(j/d-2+2) ≤ j ∧ j-3*d ≤ d*(j/d-2) := by
  rw [Nat.sub_add_cancel r]
  have y := Nat.mod_add_div j d
  have h := Nat.mod_lt j p
  rw [Nat.mul_sub]
  constructor <;> omega

end YMCS.Marked.Midpoint
end

end

-- MidpointRate
section
/-! Compare the exact physical exponent with the rounded unit grid without tying the volume to the spacing. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

variable {α : ℝ}

lemma Round.rate (v : Round H P L) (p : 0 < μ) (g : α < μ) :
    ∀ᶠ i in H, exp (-((L i:ℝ)*spacing (P i))*μ) ≤ exp (-α)^(Midpoint.late P L i) := by
  have h := v.unit.mul_const μ
  rw [one_mul] at h
  filter_upwards [h.eventually (lt_mem_nhds g)] with i l
  have y : Midpoint.late P L i * width P i ≤ L i :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le (Midpoint.times P L i) 2)) (Nat.div_mul_le_self _ _)
  have z : (Midpoint.late P L i:ℝ)*width P i ≤ L i := by exact_mod_cast y
  have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z (v.pos i).le) p.le
  rw [← exp_nat_mul,exp_le_exp,mul_neg,neg_mul,neg_le_neg_iff]
  exact le_trans (mul_le_mul_of_nonneg_left l.le (Nat.cast_nonneg _)) (by simpa only [mul_assoc] using b)

def MidpointTest (H : Filter ι) (k : ℤ) (P : ι → SlowModes.Path n) (L : ι → ℕ) (μ : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in H,
    (readings k (P i) (L i-3*width P i)).re - (readings k (P i) (L i)).re ≤
      C * exp (-((L i:ℝ)*spacing (P i))*μ)

theorem MidpointTest.pair (v : Round H P L) (b : MidpointTest H k P L μ)
    (p : 0 < μ) (g : α < μ) : PairTest H k P L α := by
  obtain ⟨C,z,h⟩ := b
  refine ⟨Midpoint.late P L,C,v.late,?_⟩
  filter_upwards [v.rate p g,h,v.width_pos,v.times.eventually (eventually_ge_atTop 2),v.drops k]
    with i t e d l r
  obtain ⟨a,y⟩ := arithmetic (L i) (width P i) d l
  have w : width P i * (Midpoint.late P L i+1) ≤ L i :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) a
  have u := r _ _ y (le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) w)
  have o := r _ _ w le_rfl
  exact ⟨a,(sub_le_sub u o).trans (e.trans (mul_le_mul_of_nonneg_left t z))⟩

end YMCS.Marked.Midpoint
end

end

-- MidpointEndpoint
section
/-! Recover the full physical exponent from all smaller rates in the same spectral representation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

variable {α : ℝ}

lemma open_end {ρ : Measure ℝ}
    (g : ∀ α : ℝ, 0 < α → α < μ → ρ (Set.Ioo 0 α) = 0) : ρ (Set.Ioo 0 μ) = 0 := by
  let a (j : ℕ) := μ-1/((j:ℝ)+1)
  have b (j : ℕ) : ρ (Set.Ioo 0 (a j)) = 0 := by
    by_cases h : 0 < a j
    · exact g _ h (sub_lt_self _ (by positivity))
    rw [Set.Ioo_eq_empty_of_le (not_lt.mp h),measure_empty]
  refine measure_mono_null (t:=⋃ j, Set.Ioo 0 (a j)) ?_ (measure_iUnion_null b)
  intro x hx
  obtain ⟨j,l⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
  exact Set.mem_iUnion.mpr ⟨j,hx.1,by unfold a; linarith⟩

theorem Model.gap [H.NeBot] (p : 0 < μ) (w : Model H k P L S C)
    (t : MidpointTest H k P L μ) (z : Tendsto (Laws (steps P) S) H (𝓝 ν)) :
    Cluster H k P μ ν := by
  have h := w.limit z
  refine ⟨h.origin,h.moves,open_end (fun α a b => ?_)⟩
  have y := (t.pair w.circle p b).late w.circle
  obtain ⟨M,r⟩ := y.lists a w.exact_readings
  exact cluster_gap w.circle.pos w.circle.fine w.bounded z r

lemma MidpointTest.along (t : MidpointTest H k P L μ) (l : Tendsto f K H) :
    MidpointTest K k (P ∘ f) (L ∘ f) μ := by
  obtain ⟨D,v,w⟩ := t
  exact ⟨D,v,l.eventually w⟩

end YMCS.Marked.Midpoint
end

end

-- MidpointResult
section
/-! A prescribed pair of readings near half-period suffices for a gapped subsequence, or a full gapped limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Midpoint
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {N : Shape} {k : ℤ} {n m d j r h : ℕ}
variable {p : Fin n → Label} {x : Fin n → Site N} {q : Mesh 1}
variable {u v b : ℤ} {a β C μ : ℝ}

variable {ι : Type*} {H : Filter ι} {P : ι → SlowModes.Path n}
variable {L M : ι → ℕ} {F : ℕ → ℝ} {B : ℝ → ℂ}
open Real

variable {ν : FiniteMeasure Heat} {S : ι → ListSpectrum} {U : Ultrafilter ι}
variable {κ : Type*} {K : Filter κ} {f : κ → ι}
open scoped NNReal ENNReal

variable {α : ℝ}

theorem midpoint_subsequence {P : ℕ → SlowModes.Path n} {L : ℕ → ℕ}
    (v : Round atTop P L) (b : ∀ᶠ i in atTop, (readings k (P i) 0).re ≤ C)
    (p : 0 < μ) (t : MidpointTest atTop k P L μ) :
    ∃ (σ : ℕ → ℕ) (ν : FiniteMeasure Heat), StrictMono σ ∧
      Cluster atTop k (P ∘ σ) μ ν := by
  obtain ⟨S,h⟩ := select_lists k v.exhausts.room
  have w : Model atTop k P L S C := ⟨v,b,h⟩
  obtain ⟨ν,σ,r,z⟩ := heat_compact (Laws (steps P) S) C.toNNReal w.mass
  exact ⟨σ,ν,r,(w.along r.tendsto_atTop).gap p (t.along r.tendsto_atTop) z⟩

theorem midpoint_full [H.NeBot] (v : Round H P L) (d₀ : IntegerData H k P F)
    (h : NoLoss H k P) (p : 0 < μ) (t : MidpointTest H k P L μ) :
    ∃ ν, Observes H k P (cont ν) ∧
      (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  obtain ⟨ν,z⟩ := observed v d₀ h
  refine ⟨ν,z,open_end fun α a b => ?_⟩
  have x := (t.pair v p b).late v
  obtain ⟨S,y⟩ := select_lists k v.exhausts.room
  obtain ⟨M,r⟩ := x.lists a y
  have j : Pointwise H (asMoments (units S (steps P))) (fun j => physical ν j) := by
    intro j
    have l := probe_limit v.exhausts z j
    simp only [cont,Complex.ofReal_re] at l
    apply l.congr'
    filter_upwards [y,v.long.within v.pos (units_track v.pos v.fine j)] with i e g
    change unitGrid (steps P) i * j ≤ L i at g
    rw [ObservableGap.probe,e _ g,Complex.ofReal_re,asMoments,units,powers_moment]
  exact r.exclusion j (spectral_laplace ν)

end YMCS.Marked.Midpoint
end

end

-- CubeMesh
section
/-! Cubic mesh with exactly one third of a unit of initial separation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

def depth (n : ℕ) := n+6
def resolution (i : ℕ) := 3*(2*(i+7)+1)
def side (n i : ℕ) := 2*depth n*resolution i
def radius (n i : ℕ) := depth n*resolution i-2
def base (i : ℕ) := i+7
def span (n i : ℕ) := depth n*resolution i - (2*base i+1)

lemma res_pos (i : ℕ) : 0 < resolution i := by unfold resolution; omega

lemma enough (n i : ℕ) : 6*resolution i ≤ depth n*resolution i :=
  Nat.mul_le_mul_right _ (by unfold depth; omega)

lemma time_span (n i : ℕ) :
    2*base i + 1 + span n i = depth n*resolution i := by
  have y := enough n i
  unfold span base
  unfold resolution at *
  omega

lemma side_gap (n i : ℕ) : side n i = Torus.Bridge.Plane.gap (radius n i) 0 := by
  have y := enough n i
  have p := res_pos i
  unfold side radius
  rw [mul_assoc]
  change _ = (depth n*resolution i-2+1+0)+1+(depth n*resolution i-2+1+0)+1
  omega

def mesh (n i : ℕ) : Mesh 1 where
  a := (resolution i:ℝ)⁻¹
  pos := inv_pos.mpr (Nat.cast_pos.mpr (res_pos i))
  sides := cube ⟨side n i,by rw [side_gap]; unfold Torus.Bridge.Plane.gap; omega⟩
  counts _ := by change 2 ≤ side n i; rw [side_gap]; unfold Torus.Bridge.Plane.gap; omega
  ref := ⟨resolution i,res_pos i⟩
  ref_count := by change 2 ≤ resolution i; unfold resolution; omega
  nearest := by
    have p : (0:ℝ) < resolution i := Nat.cast_pos.mpr (res_pos i)
    change |(resolution i:ℝ)⁻¹ * resolution i - 1| ≤ _
    rw [inv_mul_cancel₀ p.ne',sub_self,abs_zero]
    positivity

end YMCS.Marked.CircleCubes
end

end

-- CubePath
section
/-! The clover starts at time b with its reflected partner at minus b minus one. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

def site (q : Mesh 1) (i : ℕ) : Site q.sides := clockStep q.sides i

def clover (p : Label) (n i : ℕ) : SlowModes.Path 1 where
  grid := mesh n i
  labels := fun _ => p
  sites := fun _ => site (mesh n i) (base i)
  origin := 0
  stride := 1

lemma clock_at (N : Shape) (i : ℕ) : clockStep N i 2 = (i : ZMod (N 2).val) := by
  simp [clockStep]

lemma centered (p : Label) (n i : ℕ) : Centered (clover p n i) (span n i) := by
  refine ⟨base i,fun _ => ?_,?_⟩
  · change clockStep (mesh n i).sides ↑(base i) 2 = ((↑(base i):ℤ):ZMod ((mesh n i).sides 2).val)
    rw [clock_at,Int.cast_natCast]
  change 2*(2*(0:ℤ) + ↑(1*span n i:ℕ) + (2*(base i:ℤ)+1)) = ↑(side n i)
  have g := time_span n i
  rw [side,mul_assoc,Nat.one_mul]
  omega

lemma on_slice (q : Mesh 1) {t : ℤ} (g : (2:ℤ) ≤ (b:ℤ)+t)
    (l : (b:ℤ)+t+2 < r) (a : r ≤ (q.sides 2).val) :
    LinkRP.margin r 2 (site q b + clockStep q.sides t) := by
  let u := ((b:ℤ)+t).toNat
  have e : (u:ℤ) = (b:ℤ)+t := by unfold u; omega
  have y : site q b + clockStep q.sides t = clockStep q.sides u := by
    rw [e,clock_add]; rfl
  rw [y]
  unfold LinkRP.margin
  rw [clock_at,ZMod.val_natCast_of_lt (by omega)]
  omega

end YMCS.Marked.CircleCubes
end

end

-- CubeRoom
section
/-! Every cube in the selected family has enough reflection room through one step past the midpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

theorem fits (p : Label) (n i : ℕ) : covers (clover p n i) (span n i+1) := by
  let a := (span n i+2)/2
  let w := (span n i+3)/2
  refine ⟨radius n i,a,w,side_gap n i,?_,?_,?_⟩
  · intro t l r j
    have y := time_span n i
    have g : 7 ≤ base i := by unfold base; omega
    have b : radius n i ≤ ((mesh n i).sides 2).val := by
      change radius n i ≤ side n i
      rw [side_gap]
      unfold Torus.Bridge.Plane.gap Torus.Bridge.Plane.panelWidth
      omega
    apply on_slice (mesh n i) (b:=base i) _ _ b
    · unfold a w at l
      omega
    unfold a w at r
    unfold radius
    omega
  · change (a:ℤ)-w ≤ 0
    unfold a w; omega
  change 0 + (↑(1*(span n i+1):ℕ):ℤ) + 1 ≤ a+w
  rw [Nat.one_mul]
  unfold a w; omega

end YMCS.Marked.CircleCubes
end

end

-- CubeLength
section
/-! The initial separation and the two midpoint separations have exact physical values. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

def spacingAt (i : ℕ) : ℝ := (resolution i:ℝ)⁻¹
def half (n : ℕ) : ℝ := (depth n:ℝ)
def duration (n : ℕ) := half n - 1/3

lemma spacing_eq (p : Label) (n i : ℕ) : spacing (clover p n i) = spacingAt i := by
  change ((1:ℕ):ℝ) * spacingAt i = _
  simp

lemma scale (i : ℕ) : (resolution i:ℝ) * spacingAt i = 1 :=
  mul_inv_cancel₀ (Nat.cast_pos.mpr (res_pos i)).ne'

lemma initial (i : ℕ) : (↑(2*base i+1:ℕ):ℝ)*spacingAt i = 1/3 := by
  have t := scale i
  rw [show resolution i = 3*(2*base i+1) by rfl,Nat.cast_mul,Nat.cast_ofNat] at t
  linarith

lemma exact_span (n i : ℕ) : (span n i:ℝ)*spacingAt i = duration n := by
  have t := congrArg (fun j : ℕ => (j:ℝ)*spacingAt i) (time_span n i)
  change (↑(2*base i+1+span n i:ℕ):ℝ)*spacingAt i =
    (↑(depth n*resolution i:ℕ):ℝ)*spacingAt i at t
  rw [Nat.cast_add,add_mul,initial,Nat.cast_mul,mul_assoc,scale,mul_one] at t
  unfold duration half
  linarith

lemma scale_limit : Tendsto spacingAt atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (f:=id) (g:=resolution) (fun j => by unfold id resolution; omega) tendsto_id))

end YMCS.Marked.CircleCubes
end

end

-- CubeGrowing
section
/-! Any unbounded refining resolution schedule yields a certified expanding path. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

def family (p : Label) (f : ℕ → ℕ) (n : ℕ) := clover p n (f n)
def horizon (f : ℕ → ℕ) (n : ℕ) := span n (f n)

lemma spacetime (p : Label) (f : ℕ → ℕ) (n : ℕ) :
    (horizon f n:ℝ)*spacing (family p f n) = duration n := by
  rw [family,spacing_eq,horizon,exact_span]

theorem growing (p : Label) {f : ℕ → ℕ} (g : Tendsto f atTop atTop) :
    Round atTop (family p f) (horizon f) := by
  refine ⟨fun i => ?_,?_,?_,.of_forall fun i => ⟨centered _ _ _,fits _ _ _⟩⟩
  · rw [family,spacing_eq]
    exact (mesh i (f i)).pos
  · exact (scale_limit.comp g).congr fun i => (spacing_eq p i (f i)).symm
  unfold SlowModes.Recedes
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro i
  change (i:ℝ) ≤ (horizon f i:ℝ)*spacing (family p f i)
  rw [spacetime,duration,half,depth,Nat.cast_add,Nat.cast_ofNat]
  linarith

lemma unit_count (p : Label) (f : ℕ → ℕ) (n : ℕ) :
    Midpoint.width (family p f) n = resolution (f n) := by
  change ⌊1 / spacing (clover p n (f n))⌋₊ = _
  rw [spacing_eq,spacingAt,one_div,inv_inv,Nat.floor_natCast]

lemma subtract_three (n i : ℕ) : 3*resolution i ≤ span n i := by
  have y := time_span n i
  have w := enough n i
  unfold resolution base at *
  omega

lemma left_time (n i : ℕ) :
    (↑(span n i - 3*resolution i:ℕ):ℝ)*spacingAt i = duration n - 3 := by
  rw [Nat.cast_sub (subtract_three _ _),sub_mul,exact_span,Nat.cast_mul,mul_assoc,scale,
    mul_one,Nat.cast_ofNat]

end YMCS.Marked.CircleCubes
end

end

-- CubeTranslate
section
/-! Translate the reflected pair so the earlier insertion is at the spatial and temporal origin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

def labels (p : Label) : Fin 1 → Label := fun _ => p

def marks (p : Label) : Fin 2 → Label := Fin.append (labels p) (labels p)

def col (q : Mesh 1) (b : ℕ) : Fin 1 → Site q.sides := fun _ => site q b

lemma col_time (q : Mesh 1) (b : ℕ) : Slice (col q b) b := by
  intro i
  rw [col,site,clock_at,Int.cast_natCast]

lemma early_origin (q : Mesh 1) (b : ℕ) :
    reflectSite ∘ later (col q b) (0-((b:ℤ)+1)) = (0 : Fin 1 → Site q.sides) := by
  rw [reflected (col_time q b),show -(2*(b:ℤ)+1)-(0-(b+1))=-(b:ℤ) by ring]
  funext i
  simp only [later,col,site,clock_neg,add_neg_cancel,Pi.zero_apply]

lemma late_site (q : Mesh 1) (b j : ℕ) :
    later (col q b) ((j:ℤ)+(b+1)) = col q (2*b+1+j) := by
  funext i
  simp only [later,col,site,← clock_add]
  congr 1
  omega

def observe (n i j : ℕ) : Observation 1 2 :=
  ⟨mesh n i,Fin.append (col (mesh n i) (2*base i+1+j)) (0 : Fin 1 → Site (mesh n i).sides),0⟩

lemma read_as_pair (k : ℤ) (p : Label) (n i j : ℕ) :
    readings k (clover p n i) j =
      signs (labels p) * localRead k (marks p) (observe n i j) := by
  let q := mesh n i
  let A := col q (base i)
  let t := labels p
  have e := cross_move q.a (beta 1 q.a) k t A t A j 0 ((base i:ℤ)+1)
  unfold A at e
  rw [unshifted,late_site,crossed_array _ _ _ _ _ (later _ _),early_origin] at e
  change crossed q.a (beta 1 q.a) k t (later A (2*0 + ↑(1*j:ℕ))) t A = _
  rw [Nat.one_mul,mul_zero,zero_add]
  exact e

end YMCS.Marked.CircleCubes
end

end

-- CubePoint
section
/-! Separated fixed-cube data indexed by elapsed time from the first reading. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

def fraction (n : ℕ) (t : ℝ) := (1/3 + t) / (2 * half n)

def point (n : ℕ) (t : ℝ) : Samples 2 :=
  (fun _ => 2*half n,fun l a => if l = 0 ∧ a = 2 then fraction n t else 0)

lemma point_continuous (n : ℕ) : Continuous (point n) := by
  apply Continuous.prodMk continuous_const
  apply continuous_pi
  intro l
  apply continuous_pi
  intro a
  by_cases h : l=0 ∧ a=2
  · simp only [if_pos h,fraction]
    fun_prop
  simp only [if_neg h]
  exact continuous_const

lemma half_pos (n : ℕ) : 0 < half n := by
  unfold half depth
  positivity

lemma fraction_bounds (w : x ∈ Set.Icc 0 (duration n)) :
    0 < fraction n x ∧ fraction n x < 1 := by
  have h := half_pos n
  have q : 0 < 1/3+x := by linarith [w.1]
  exact ⟨div_pos q (by positivity),(div_lt_one (by positivity)).mpr
    (by unfold duration at w; linarith [w.2])⟩

lemma point_sep (w : x ∈ Set.Icc 0 (duration n)) : point n x ∈ separated 2 := by
  obtain ⟨a,c⟩ := fraction_bounds w
  have d (m : ℤ) : fraction n x ≠ (m:ℝ) := by
    intro e
    rw [e] at a c
    have mpos : 0 < m := by exact_mod_cast a
    have : m < 1 := by exact_mod_cast c
    omega
  refine ⟨fun _ => mul_pos (by norm_num) (half_pos n),?_⟩
  intro i j h
  refine ⟨2,fun m => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [point] at h ⊢
  · exact d m
  intro e
  exact d (-m) (by rw [Int.cast_neg]; linarith)

end YMCS.Marked.CircleCubes
end

end

-- CubeSlots
section
/-! Exact physical lengths and the two site coordinates on the mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

lemma cube_length (n i : ℕ) (j : Axis) : lengths (mesh n i) j = 2*half n := by
  change spacingAt i * (side n i:ℝ) = _
  rw [mul_comm,side,Nat.cast_mul,mul_assoc,scale,mul_one,Nat.cast_mul,Nat.cast_ofNat]
  rfl

lemma slot0 (n i j : ℕ) :
    (observe n i j).node 0 = site (mesh n i) (2*base i+1+j) := by
  exact Fin.append_left 
    (col (mesh n i) (2*base i+1+j)) (0 : Fin 1 → Site (mesh n i).sides) 0

lemma slot1 (n i j : ℕ) : (observe n i j).node 1 = 0 :=
  Fin.append_right 
    (col (mesh n i) (2*base i+1+j)) (0 : Fin 1 → Site (mesh n i).sides) 0

lemma clk_frac (w : j ≤ span n i) :
    (((site (mesh n i) (2*base i+1+j) 2).val:ℝ) / (side n i:ℝ)) =
      fraction n (j*spacingAt i) := by
  have l : 2*base i+1+j < ((mesh n i).sides 2).val := by
    change _ < side n i
    rw [side,mul_assoc]
    have := time_span n i
    omega
  rw [site,clock_at,ZMod.val_natCast_of_lt l,fraction]
  have g : (0:ℝ) < resolution i := Nat.cast_pos.mpr (res_pos i)
  have z := half_pos n
  have e : (↑(2*base i+1+j:ℕ):ℝ)*spacingAt i = 1/3+j*spacingAt i := by
    rw [Nat.cast_add,add_mul,initial]
  rw [← e,side,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  unfold half at *
  unfold spacingAt
  field_simp

end YMCS.Marked.CircleCubes
end

end

-- CubeSample
section
/-! The observation in the fixed-torus filter is exactly the prescribed cube datum. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

lemma sample_eq (w : j ≤ span n i) :
    sample (observe n i j) = point n (j*spacingAt i) := by
  apply Prod.ext
  · funext l
    exact cube_length n i l
  funext l a
  change (((observe n i j).node l a).val:ℝ) / (side n i:ℝ) + ((0:ℤ):ℝ) =
    if l = 0 ∧ a = 2 then fraction n (j*spacingAt i) else 0
  rw [Int.cast_zero,add_zero]
  fin_cases l
  · change (((observe n i j).node 0 a).val:ℝ) / (side n i:ℝ) =
      if (0:Fin 2) = 0 ∧ a = 2 then fraction n (j*spacingAt i) else 0
    rw [slot0]
    by_cases h : a = 2
    · subst a
      rw [if_pos ⟨rfl,rfl⟩]
      exact clk_frac w
    simp [site,clockStep,h]
  change (((observe n i j).node 1 a).val:ℝ) / (side n i:ℝ) =
    if (1:Fin 2) = 0 ∧ a = 2 then fraction n (j*spacingAt i) else 0
  rw [slot1]
  simp

abbrev Interval (n : ℕ) := Set.Icc (0:ℝ) (duration n)

def atIndex (i : ℕ) (t : ℝ) := ⌊t/spacingAt i⌋₊

lemma step_pos (i : ℕ) : 0 < spacingAt i := inv_pos.mpr (Nat.cast_pos.mpr (res_pos _))

lemma atIndex_le (i : ℕ) (t : Interval n) : atIndex i t ≤ span n i := by
  have q := t.property.2
  rw [← exact_span n i] at q
  exact Nat.floor_le_of_le ((div_le_iff₀ (step_pos i)).mpr q)

lemma at_grid (i j : ℕ) : atIndex i (j*spacingAt i) = j := by
  rw [atIndex,mul_div_cancel_right₀ _ (step_pos i).ne',Nat.floor_natCast]

end YMCS.Marked.CircleCubes
end

end

-- CubeApproach
section
/-! Joint convergence of spacing and arbitrary physical times on each compact interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

def pick (n : ℕ) (u : ℕ × Interval n) : Observation 1 2 :=
  observe n u.1 (atIndex u.1 u.2)

lemma time_track (t : Interval n) :
    Tendsto (fun u : ℕ × Interval n => (atIndex u.1 u.2:ℝ)*spacingAt u.1)
      (atTop ×ˢ 𝓝 t) (𝓝 t.val) := by
  have a : Tendsto (fun u : ℕ × Interval n => spacingAt u.1)
      (atTop ×ˢ 𝓝 t) (𝓝 0) := scale_limit.comp tendsto_fst
  have b : Tendsto (fun u : ℕ × Interval n => u.2.val) (atTop ×ˢ 𝓝 t) (𝓝 t.val) :=
    (continuous_subtype_val.tendsto t).comp tendsto_snd
  apply SplitGeometry.floor_tracks (f:=fun u : ℕ × Interval n => u.2.val/spacingAt u.1)
    (fun u => div_nonneg u.2.property.1 (step_pos _).le)
    (fun _ => (step_pos _).le) a
  exact b.congr fun u => (div_mul_cancel₀ _ (step_pos u.1).ne').symm

theorem arrives (t : Interval n) :
    Tendsto (pick n) (atTop ×ˢ 𝓝 t) (approach fieldNode (point n t)) := by
  have a : Tendsto (fun u : ℕ × Interval n => spacingAt u.1)
      (atTop ×ˢ 𝓝 t) (𝓝 0) := scale_limit.comp tendsto_fst
  have b := ((point_continuous n).tendsto t.val).comp (time_track t)
  apply tendsto_comap_iff.mpr
  apply (a.prodMk_nhds b).congr
  intro u
  exact Prod.ext rfl (sample_eq (atIndex_le u.1 u.2)).symm

end YMCS.Marked.CircleCubes
end

end

-- CubeUniform
section
/-! The fixed-torus target gives a uniform approximation on each cube through its midpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

def RealizesPair (k : ℤ) (p : Label) (G : Samples 2 → ℂ) :=
  Returns fieldNode (localRead k (marks p)) (separated 2) G

lemma from_torus {g R : ℝ} (a : 0 < g) (c : 0 < R) (f : FixedTorusLimit g k R)
    (p : Label) : ∃ G, RealizesPair (k.natAbs:ℤ) p G := by
  exact (settles_iff _).mp (((reduced_abs k a c).mp f).2 2 le_rfl (marks p))

def covariance (p : Label) (G : Samples 2 → ℂ) (n : ℕ) (t : ℝ) :=
  signs (labels p) * G (point n t)

def lattice (k : ℤ) (p : Label) (n i : ℕ) (t : ℝ) :=
  readings k (clover p n i) (atIndex i t)

lemma RealizesPair.joint (h : RealizesPair k p G) (t : Interval n) :
    Tendsto (fun u : ℕ × Interval n => lattice k p n u.1 u.2)
      (atTop ×ˢ 𝓝 t) (𝓝 (covariance p G n t)) := by
  have y := ((h.2 _ (point_sep t.property)).2.comp (arrives t)).const_mul (signs (labels p))
  exact y.congr fun u => (read_as_pair _ _ _ _ _).symm

lemma RealizesPair.continuous (h : RealizesPair k p G) (n : ℕ) :
    Continuous (fun t : Interval n => covariance p G n t) := by
  apply continuous_const.mul
  exact h.1.comp_continuous ((point_continuous n).comp continuous_subtype_val)
    fun t => point_sep t.property

theorem RealizesPair.uniform (h : RealizesPair k p G) (n : ℕ) (v : 0 < x) :
    ∀ᶠ i in atTop, ∀ t : Interval n, dist (lattice k p n i t) (covariance p G n t) < x := by
  apply SplitGeometry.compact_tail
  intro t
  have r := (h.joint t).dist (((h.continuous n).tendsto t).comp tendsto_snd)
  rw [dist_self] at r
  exact r.eventually (gt_mem_nhds v)

end YMCS.Marked.CircleCubes
end

end

-- CubePositive
section
/-! The continuum covariance on each cube is real, nonnegative and decreasing up to half-period. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

lemma RealizesPair.fixed (h : RealizesPair k p G) (l : x ∈ Set.Icc 0 (duration n)) :
    Tendsto (fun i => lattice k p n i x) atTop (𝓝 (covariance p G n x)) :=
  Metric.tendsto_nhds.mpr fun _ v => (h.uniform n v).mono fun _ u => u ⟨x,l⟩

lemma finite_value (k : ℤ) (p : Label) (i : ℕ) (l : x ∈ Set.Icc 0 (duration n)) :
    ∃ y : ℝ, 0 ≤ y ∧ lattice k p n i x = (y:ℂ) := by
  obtain ⟨s,e⟩ := path_measurement k (fits p n i)
  exact ⟨_,moment_nonneg _ _,e (atIndex i x)
    ((atIndex_le i (⟨x,l⟩ : Interval n)).trans (Nat.le_succ _))⟩

lemma RealizesPair.positive (h : RealizesPair k p G) (l : x ∈ Set.Icc 0 (duration n)) :
    0 ≤ (covariance p G n x).re ∧ ((covariance p G n x).re:ℂ) = covariance p G n x := by
  have y := h.fixed l
  have e := (Complex.continuous_re.tendsto _).comp y
  constructor
  · apply ge_of_tendsto e
    filter_upwards with i
    obtain ⟨w,u,r⟩ := finite_value k p i l
    rwa [Function.comp_apply,r,Complex.ofReal_re]
  apply tendsto_nhds_unique_of_eventuallyEq e.ofReal y
  filter_upwards with i
  obtain ⟨w,_,r⟩ := finite_value k p i l
  rw [Function.comp_apply,r,Complex.ofReal_re]

lemma RealizesPair.decreasing (h : RealizesPair k p G) (l : x ∈ Set.Icc 0 (duration n))
    (r : y ∈ Set.Icc 0 (duration n)) (w : x ≤ y) :
    (covariance p G n y).re ≤ (covariance p G n x).re := by
  apply le_of_tendsto_of_tendsto ((Complex.continuous_re.tendsto _).comp (h.fixed r))
    ((Complex.continuous_re.tendsto _).comp (h.fixed l))
  filter_upwards with i
  exact decreasing_to_center (centered p n i) (fits p n i) k
    (Nat.floor_mono (div_le_div_of_nonneg_right w (step_pos i).le))
    (atIndex_le i (⟨y,r⟩ : Interval n))

end YMCS.Marked.CircleCubes
end

end

-- CubeDiagonal
section
/-! Choose a refining resolution schedule at arbitrary volume-dependent accuracy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

def error (μ : ℝ) (n : ℕ) := Real.exp (-(duration n)*μ)

lemma time_grows : Tendsto duration atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro i
  rw [duration,half,depth,Nat.cast_add,Nat.cast_ofNat]
  linarith

lemma error_zero (v : 0 < μ) : Tendsto (error μ) atTop (𝓝 0) :=
  (exp_vanish v).comp time_grows

structure Tracks (k : ℤ) (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) (f : ℕ → ℕ) : Prop where
  fine : Tendsto f atTop atTop
  match_grid : ∀ n (x : ℝ), x ∈ Set.Icc 0 (duration n) →
    dist (lattice k p n (f n) x) (covariance p G n x) < error μ n

theorem RealizesPair.schedule (h : RealizesPair k p G) (μ : ℝ) :
    ∃ f, Tracks k p G μ f := by
  have u (n : ℕ) : ∃ i : ℕ, n ≤ i ∧ ∀ t : Interval n,
      dist (lattice k p n i t) (covariance p G n t) < error μ n :=
    ((eventually_ge_atTop n).and (h.uniform n (Real.exp_pos _))).exists
  choose f y z using u
  exact ⟨f,tendsto_atTop_mono y tendsto_id,fun n x v => z n ⟨x,v⟩⟩

end YMCS.Marked.CircleCubes
end

end

-- CubeInitial
section
/-! A fixed physical upper bound suffices on the selected path. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

lemma duration_large (n : ℕ) : 3 ≤ duration n := by
  unfold duration half depth
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma zero_mem (n : ℕ) : (0:ℝ) ∈ Set.Icc 0 (duration n) :=
  ⟨le_rfl,le_trans (by norm_num) (duration_large n)⟩

def InitialBound (p : Label) (G : Samples 2 → ℂ) :=
  ∃ C : ℝ, ∀ᶠ n in atTop, (covariance p G n 0).re ≤ C

lemma Tracks.real_error (a : Tracks k p G μ f) (h : x ∈ Set.Icc 0 (duration n)) :
    |(lattice k p n (f n) x).re - (covariance p G n x).re| ≤ error μ n := by
  have e := a.match_grid n x h
  rw [dist_eq_norm] at e
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans e.le

theorem Tracks.initial_bound (a : Tracks k p G μ f) (b : InitialBound p G) (v : 0 < μ) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (readings k (family p f n) 0).re ≤ C := by
  obtain ⟨C,y⟩ := b
  refine ⟨C+1,?_⟩
  filter_upwards [y,(error_zero v).eventually (gt_mem_nhds zero_lt_one)] with n r t
  have z := (abs_le.mp (a.real_error (zero_mem n))).2
  simp only [lattice,atIndex,zero_div,Nat.floor_zero] at z
  unfold family
  linarith only [z,r,t]

end YMCS.Marked.CircleCubes
end

end

-- CubeMiddle
section
/-! Transfer only the continuum midpoint drop to the selected finite lattices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

def MiddleBound (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    (covariance p G n (duration n-3)).re - (covariance p G n (duration n)).re ≤ C * error μ n

lemma lattice_end (k : ℤ) (p : Label) (n i : ℕ) :
    lattice k p n i (duration n) = readings k (clover p n i) (span n i) := by
  rw [lattice,← exact_span n i,at_grid]

lemma lattice_left (k : ℤ) (p : Label) (n i : ℕ) :
    lattice k p n i (duration n-3) =
      readings k (clover p n i) (span n i - 3*resolution i) := by
  rw [lattice,← left_time n i,at_grid]

theorem Tracks.middle (a : Tracks k p G μ f) (b : MiddleBound p G μ) :
    MidpointTest atTop k (family p f) (horizon f) μ := by
  obtain ⟨C,c,h⟩ := b
  refine ⟨C+2,by positivity,?_⟩
  filter_upwards [h] with n y
  have z := (abs_le.mp (a.real_error (n:=n)
    (x:=duration n-3) ⟨sub_nonneg.mpr (duration_large n),by linarith⟩)).2
  have v := (abs_le.mp (a.real_error (n:=n) (x:=duration n)
    ⟨(zero_mem n).2,le_rfl⟩)).1
  rw [lattice_left] at z
  rw [lattice_end] at v
  rw [unit_count,spacetime]
  change (readings k (clover p n (f n)) (span n (f n) - 3*resolution (f n))).re -
    (readings k (clover p n (f n)) (span n (f n))).re ≤ (C+2) * error μ n
  linarith only [y,z,v]

end YMCS.Marked.CircleCubes
end

end

-- CubeMoving
section
/-! Read the continuum curve along arbitrary moving times on any unbounded set of cube indices. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

lemma eventually_inside (l : Tendsto w H atTop) (v : 0 < x) (u : Tendsto T H (𝓝 x)) :
    ∀ᶠ i in H, T i ∈ Set.Icc 0 (duration (w i)) := by
  filter_upwards [u.eventually (lt_mem_nhds v),u.eventually (gt_mem_nhds (lt_add_one x)),
    (time_grows.comp l).eventually (eventually_ge_atTop (x+1))] with i p q b
  exact ⟨p.le,q.le.trans b⟩

lemma Tracks.time (a : Tracks k p G μ f) (l : Tendsto w H atTop) (v : 0 < x)
    (u : Tendsto T H (𝓝 x)) :
    Tendsto (fun i => (atIndex (f (w i)) (T i):ℝ)*spacing (family p f (w i))) H (𝓝 x) := by
  have e := scale_limit.comp (a.fine.comp l)
  have z := u.sub e
  rw [sub_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z u
  · filter_upwards with i
    rw [family,spacing_eq]
    have y := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one
      (T i/spacingAt (f (w i)))).le (step_pos (f (w i))).le
    rw [div_mul_cancel₀ _ (step_pos _).ne'] at y
    simp only [Function.comp_apply,atIndex]
    linarith only [y]
  filter_upwards [u.eventually (lt_mem_nhds v)] with i h
  rw [family,spacing_eq]
  have y := step_pos (f (w i))
  exact (le_div_iff₀ y).mp (Nat.floor_le (div_nonneg h.le y.le))

def PlaneLimit (H : Filter ι) (w : ι → ℕ) (p : Label) (G : Samples 2 → ℂ) (ν : FiniteMeasure Heat) :=
  ∀ x : ℝ, 0 < x → ∀ T : ι → ℝ, Tendsto T H (𝓝 x) →
    Tendsto (fun i => covariance p G (w i) (T i)) H (𝓝 (physical ν x:ℂ))

end YMCS.Marked.CircleCubes
end

end

-- CubeTransfer
section
/-! One common subsequence works for the original continuum covariance, including moving times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

theorem Tracks.transfer {α : ℝ} (a : Tracks k p G μ f) (v : 0 < μ)
    (l : Tendsto w H atTop) (q : Cluster H k (family p f ∘ w) α ν) :
    PlaneLimit H w p G ν := by
  intro x h T t
  have y := q.moves _ h (fun i => atIndex (f (w i)) (T i)) (a.time l h t)
  apply y.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ ((error_zero v).comp l)
  filter_upwards [eventually_inside l h t] with i r
  exact (a.match_grid _ _ r).le

theorem continuum_compact (a : RealizesPair k p G) (b : InitialBound p G) :
    ∃ (w : ℕ → ℕ) (ν : FiniteMeasure Heat), StrictMono w ∧ PlaneLimit atTop w p G ν := by
  obtain ⟨f,y⟩ := a.schedule 1
  obtain ⟨_,e⟩ := y.initial_bound b zero_lt_one
  obtain ⟨w,ν,l,z⟩ := Midpoint.extract (growing p y.fine) e
  exact ⟨w,ν,l,y.transfer zero_lt_one l.tendsto_atTop z⟩

theorem continuum_gap (a : RealizesPair k p G) (b : InitialBound p G) (v : 0 < μ)
    (m : MiddleBound p G μ) :
    ∃ (w : ℕ → ℕ) (ν : FiniteMeasure Heat), StrictMono w ∧ PlaneLimit atTop w p G ν ∧
      (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  obtain ⟨f,y⟩ := a.schedule μ
  obtain ⟨_,e⟩ := y.initial_bound b v
  obtain ⟨w,ν,l,z⟩ := midpoint_subsequence (growing p y.fine) e v (y.middle m)
  exact ⟨w,ν,l,y.transfer v l.tendsto_atTop z,z.gap⟩

end YMCS.Marked.CircleCubes
end

end

-- CubeAgreement
section
/-! Positive integer samples of the fixed-volume curves determine every limit at strictly positive times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

def Values (p : Label) (G : Samples 2 → ℂ) (F : ℕ → ℝ) :=
  ∀ j : ℕ, 0 < j → Tendsto (fun n => (covariance p G n j).re) atTop (𝓝 (F j))

lemma determines_law [H.NeBot] {F : ℕ → ℝ} (h : PlaneLimit H w p G ν)
    (l : Tendsto w H atTop) (a : Values p G F) :
    Determines F ν := by
  intro j b
  have v : 0 < (j:ℝ) := Nat.cast_pos.mpr b
  have e := (Complex.continuous_re.tendsto _).comp
    (h j v (fun _ => j) tendsto_const_nhds)
  rw [Complex.ofReal_re,← positive_time ν v] at e
  exact tendsto_nhds_unique ((a j b).comp l) e

lemma full_limit {F : ℕ → ℝ} (a : RealizesPair k p G) (b : InitialBound p G)
    (s : Values p G F) (h : Determines F ν) :
    PlaneLimit atTop id p G ν := by
  obtain ⟨f,y⟩ := a.schedule 1
  obtain ⟨C,e⟩ := y.initial_bound b zero_lt_one
  intro x r T t
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U v
  obtain ⟨η,w⟩ := (growing p y.fine).compact e v
  have g : Tendsto id (U:Filter ℕ) atTop := tendsto_id.mono_right v
  have z := y.transfer zero_lt_one g w
  have c := determines_law z g s
  have q : SamePowers ν η := fun j u => (h _ u).symm.trans (c _ u)
  rw [q.unique r.le]
  exact z x r T (t.mono_left v)

end YMCS.Marked.CircleCubes
end

end

-- CubeResult
section
/-! From the fixed-torus target to a common spectral measure on the expanding continuum cubes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.CircleCubes
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

theorem convergence_iff (a : RealizesPair k p G) (b : InitialBound p G) :
    (∃ ν, PlaneLimit atTop id p G ν) ↔ ∃ F, Values p G F := by
  constructor
  · rintro ⟨ν,g⟩
    refine ⟨fun j => physical ν j,fun j r => ?_⟩
    have l := (Complex.continuous_re.tendsto _).comp
      (g _ (Nat.cast_pos.mpr r) (fun _ => j) tendsto_const_nhds)
    rw [Complex.ofReal_re] at l
    exact l
  rintro ⟨F,h⟩
  obtain ⟨_,ν,l,g⟩ := continuum_compact a b
  exact ⟨ν,full_limit a b h (determines_law g l.tendsto_atTop h)⟩

theorem middle_full {F : ℕ → ℝ} (a : RealizesPair k p G) (b : InitialBound p G)
    (v : 0 < μ) (m : MiddleBound p G μ) (s : Values p G F) :
    ∃ ν, PlaneLimit atTop id p G ν ∧ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
      (0 < (spectral ν : Measure ℝ) (Set.Ioi 0) ↔ F 2 < F 1) := by
  obtain ⟨_,ν,l,g,e⟩ := continuum_gap a b v m
  have h := determines_law g l.tendsto_atTop s
  refine ⟨ν,full_limit a b s h,e,?_⟩
  rw [(spectral_laplace ν).positive_iff zero_lt_one,mul_one,h 2 (by decide),h 1 (by decide)]
  norm_num
  rw [positive_time ν zero_lt_one,positive_time ν (by norm_num : (0:ℝ) < 2)]

end YMCS.Marked.CircleCubes
end

end

-- ThermalPairDrop
section
/-! Read two continuum values one unit apart, with the earlier index free to grow slowly. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ThermalPair
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

def Drop (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ (M : ℕ → ℕ) (C : ℝ), Tendsto M atTop atTop ∧ ∀ᶠ n in atTop, M n ≤ n ∧
    (covariance p G n (M n)).re - (covariance p G n (M n+1:ℝ)).re ≤ C * (exp (-μ))^(M n)

lemma before_end (l : j ≤ n) : (j:ℝ)+2 ≤ duration n := by
  unfold duration CircleCubes.half CircleCubes.depth
  push_cast
  linarith only [show (j:ℝ) ≤ n from Nat.cast_le.mpr l]

lemma unit_identity (k : ℤ) (p : Label) (n j : ℕ) (f : ℕ → ℕ) :
    ObservableGap.probe k (family p f) n j = (lattice k p n (f n) j).re := by
  have e : (↑(resolution (f n)*j:ℕ):ℝ)*spacingAt (f n) = j := by
    rw [Nat.cast_mul,mul_comm (resolution (f n):ℝ),mul_assoc,CircleCubes.scale,mul_one]
  have w : atIndex (f n) j = resolution (f n)*j := by
    convert at_grid (f n) (resolution (f n)*j) using 2
    exact e.symm
  change (readings k _ (Midpoint.width (family p f) n * j)).re = _
  rw [unit_count,CircleCubes.lattice,w]
  rfl

lemma within_end (l : j ≤ n) (f : ℕ → ℕ) (p : Label) :
    unitGrid (steps (family p f)) n * (j+2) ≤ horizon f n := by
  change Midpoint.width (family p f) n * (j+2) ≤ span n (f n)
  rw [unit_count]
  have e := before_end l
  rw [← exact_span n (f n)] at e
  have u : (↑(resolution (f n)*(j+2):ℕ):ℝ) ≤ span n (f n) := by
    apply le_of_mul_le_mul_right _ (step_pos (f n))
    rw [Nat.cast_mul,mul_comm (resolution (f n):ℝ),mul_assoc,CircleCubes.scale,mul_one,Nat.cast_add,
      Nat.cast_ofNat]
    exact e
  exact_mod_cast u

end YMCS.Marked.ThermalPair
end

end

-- ThermalPairTransfer
section
/-! Transfer the freely selected late pair from the limiting cubes to a certified mesh schedule. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ThermalPair
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

lemma error_le (v : 0 < μ) (l : j ≤ n) :
    CircleCubes.error μ n ≤ (exp (-μ))^j := by
  rw [CircleCubes.error,← exp_nat_mul,exp_le_exp,neg_mul,mul_neg,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (by linarith only [before_end l]) v.le

theorem Drop.transfer (a : Tracks k p G μ f) (b : Drop p G μ) (v : 0 < μ) :
    PairTest atTop k (family p f) (horizon f) μ := by
  obtain ⟨M,D,l,t⟩ := b
  refine ⟨M,D+2,l,?_⟩
  filter_upwards [t] with n r
  refine ⟨within_end r.1 f p,?_⟩
  rw [unit_identity,unit_identity]
  have e := before_end r.1
  have y := (abs_le.mp (a.real_error (n:=n) (x:=(M n:ℝ))
    ⟨by positivity,by linarith⟩)).2
  have z := (abs_le.mp (a.real_error (n:=n) (x:=(M n:ℝ)+1)
    ⟨by positivity,by linarith⟩)).1
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [r.2,y,z,error_le v r.1]

end YMCS.Marked.ThermalPair
end

end

-- ThermalPairGap
section
/-! A single late pair plus the integer-time data suffices for a full continuum spectral gap. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ThermalPair
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

def Gapped (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ ν, PlaneLimit atTop id p G ν ∧ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0

theorem from_pair (a : RealizesPair k p G) (b : InitialBound p G)
    (v : 0 < μ) (s : CircleCubes.Values p G F) (d : Drop p G μ) : Gapped p G μ := by
  obtain ⟨f,y⟩ := a.schedule μ
  have u := growing p y.fine
  have t : Checks atTop k (family p f) (horizon f) μ :=
    ⟨u.exhausts,y.initial_bound b v,(d.transfer y v).late u⟩
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have l : (U:Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,z⟩ := every_ultrafilter U v t l
  have r : Tendsto id (U:Filter ℕ) atTop := tendsto_id.mono_right l
  have m := y.transfer v r z
  exact ⟨ν,full_limit a b s (determines_law m r s),z.gap⟩

lemma Gapped.integer (h : Gapped p G μ) : ∃ F, CircleCubes.Values p G F := by
  obtain ⟨ν,g,_⟩ := h
  refine ⟨fun j => physical ν j,fun j r => ?_⟩
  have l := (Complex.continuous_re.tendsto _).comp
    (g _ (Nat.cast_pos.mpr r) (fun _ => j) tendsto_const_nhds)
  rw [Complex.ofReal_re] at l
  exact l

end YMCS.Marked.ThermalPair
end

end

-- ThermalPairNecessary
section
/-! Select one late measurement pair from each sufficiently large continuum cube. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ThermalPair
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

lemma samples (q : PlaneLimit atTop id p G ν) (v : 0 < x) :
    Tendsto (fun n => (covariance p G n x).re) atTop (𝓝 (physical ν x)) := by
  have u := (Complex.continuous_re.tendsto _).comp (q _ v (fun _ => x) tendsto_const_nhds)
  rw [Complex.ofReal_re] at u
  exact u

lemma cube_pair (h : PlaneLimit atTop id p G ν) (g : (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0)
    (j : ℕ) :
    ∀ᶠ n in atTop, j+1 ≤ n ∧
      (covariance p G n (j+1:ℝ)).re - (covariance p G n (j+1+1:ℝ)).re ≤
        (physical ν 1+1) * (exp (-μ))^j := by
  have y := (spectral_laplace ν).samples g j (j+1)
  have a : physical ν (j+1) - physical ν (j+1+1) ≤ physical ν 1 * (exp (-μ))^j := by
    rw [← exp_nat_mul,mul_neg,mul_comm (physical ν 1)]
    simpa only [Nat.cast_add,Nat.cast_one,neg_mul] using y
  have r := a.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (exp_pos _) j))
  have e := (samples h (by positivity : (0:ℝ) < (j+1:ℝ))).sub
    (samples h (by positivity : (0:ℝ) < (j+1+1:ℝ)))
  exact (eventually_ge_atTop _).and ((e.eventually (gt_mem_nhds r)).mono fun _ v => v.le)

theorem Gapped.drop (h : Gapped p G μ) : Drop p G μ := by
  obtain ⟨ν,g,t⟩ := h
  obtain ⟨N,r,z⟩ := select_slowly step_pos scale_limit (cube_pair g t)
  refine ⟨fun n => N n+1,(physical ν 1+1)/exp (-μ),
    tendsto_atTop_mono (fun i => Nat.le_succ (N i)) r,?_⟩
  filter_upwards [z] with n y
  rw [Nat.cast_add,Nat.cast_one]
  refine ⟨y.1,y.2.trans_eq ?_⟩
  rw [pow_succ]
  field_simp

end YMCS.Marked.ThermalPair
end

end

-- ThermalPairFull
section
/-! A necessary and sufficient two-reading test on the continuum cubes, with nontriviality. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ThermalPair
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

theorem continuum_criterion (a : RealizesPair k p G) (b : InitialBound p G) (v : 0 < μ) :
    Gapped p G μ ↔ (∃ F, CircleCubes.Values p G F) ∧ Drop p G μ := by
  refine ⟨fun h => ⟨h.integer,h.drop⟩,?_⟩
  rintro ⟨⟨_,s⟩,d⟩
  exact from_pair a b v s d

def Active (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ ν, PlaneLimit atTop id p G ν ∧ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
    0 < (spectral ν : Measure ℝ) (Set.Ioi 0)

theorem active_criterion (a : RealizesPair k p G) (b : InitialBound p G) (v : 0 < μ) :
    Active p G μ ↔ (∃ F, CircleCubes.Values p G F ∧ F 2 < F 1) ∧ Drop p G μ := by
  constructor
  · rintro ⟨ν,g,h,t⟩
    have y : Gapped p G μ := ⟨ν,g,h⟩
    refine ⟨⟨fun j => physical ν j,fun j r => samples g (Nat.cast_pos.mpr r),?_⟩,y.drop⟩
    simpa using ((spectral_laplace ν).positive_iff zero_lt_one).mp t
  rintro ⟨⟨F,s,t⟩,l⟩
  obtain ⟨ν,g,h⟩ := from_pair a b v s l
  have d := determines_law g tendsto_id s
  rw [d 2 (by decide),d 1 (by decide)] at t
  norm_num at t
  rw [positive_time ν zero_lt_one,positive_time ν (by norm_num : (0:ℝ) < 2)] at t
  refine ⟨ν,g,h,((spectral_laplace ν).positive_iff zero_lt_one).mpr ?_⟩
  rwa [mul_one]

end YMCS.Marked.ThermalPair
end

end

-- ThermalPairResult
section
/-! The fixed-torus tests and the two-reading criterion for the resulting continuum cubes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ThermalPair
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

theorem joint_target (k : ℤ) {g R μ : ℝ} (a : 0 < g) (b : 0 < R) (v : 0 < μ) :
    (FixedTorusLimit g k R ↔ TwoWidths.OneReference (k.natAbs:ℤ) ∧
      OuterSquares.SingleSequence (k.natAbs:ℤ)) ∧
    (FixedTorusLimit g k R → ∀ p : Label, ∃ G, RealizesPair (k.natAbs:ℤ) p G ∧
      (InitialBound p G →
        ((Gapped p G μ ↔ (∃ F, CircleCubes.Values p G F) ∧ Drop p G μ) ∧
         (Active p G μ ↔ (∃ F, CircleCubes.Values p G F ∧ F 2 < F 1) ∧ Drop p G μ)))) := by
  refine ⟨OuterSquares.torus_single_sequence k a b,fun h p => ?_⟩
  obtain ⟨G,e⟩ := from_torus a b h p
  exact ⟨G,e,fun t => ⟨continuum_criterion e t v,active_criterion e t v⟩⟩

end YMCS.Marked.ThermalPair
end

end

-- SectorTable
section
/-! Use all word indices for the same observable. The scale of any form is the squared sum of its coefficients. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

def entries (ν : FiniteMeasure Heat) (t : ℝ) : Table := fun _ _ => physical ν t

lemma constant_form (D : Finset ℕ) (z : ℕ → ℂ) (w : ℂ) :
    form D z (fun _ _ => w) = (↑‖∑ i ∈ D, z i‖ : ℂ)^2 * w := by
  rw [← Complex.conj_mul',map_sum]
  simp only [form,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

lemma all_forms (gap : (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0) :
    Spectral (entries ν) (2*μ) := by
  intro D z
  let c : ℝ≥0 := ⟨‖∑ i ∈ D, z i‖^2,by positivity⟩
  refine ⟨c • spectral ν,?_,?_,?_⟩
  · rw [FiniteMeasure.toMeasure_smul]
    exact Measure.ae_smul_measure (spectral_laplace ν).positive _
  · rw [FiniteMeasure.toMeasure_smul,Measure.smul_apply,show 2*μ/2=μ by ring,gap,smul_zero]
  · intro s _
    unfold entries
    rw [constant_form,Cutoff.transform,FiniteMeasure.toMeasure_smul,
      integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,Complex.ofReal_mul]
    rw [← Complex.ofReal_pow]
    rfl

end YMCS.Marked.TimeSector
end

end

-- SectorReflection
section
/-! Positivity on all finite sets of strictly positive times by integration of a squared modulus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

def factor (τ : ℕ → ℝ) (z : ℕ → ℂ) (i : ℕ) (x : ℝ) :=
  z i * (exp (-(τ i)*x) : ℂ)

def integrand (τ : ℕ → ℝ) (z : ℕ → ℂ) (i j : ℕ) (x : ℝ) :=
  conj (z i) * z j * (exp (-(τ i + τ j)*x) : ℂ)

lemma gram (D : Finset ℕ) (τ : ℕ → ℝ) (z : ℕ → ℂ) (x : ℝ) :
    0 ≤ ∑ i ∈ D, ∑ j ∈ D, integrand τ z i j x := by
  have h : 0 ≤ (↑‖∑ i ∈ D, factor τ z i x‖ : ℂ)^2 * 1 := by
    rw [mul_one,← Complex.ofReal_pow,Complex.zero_le_real]
    positivity
  rw [← constant_form D (fun i => factor τ z i x)] at h
  refine le_of_le_of_eq h (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  simp only [factor,integrand,neg_add,add_mul,exp_add,Complex.ofReal_mul,map_mul,
    Complex.conj_ofReal]
  ring

lemma reflection (ν : FiniteMeasure Heat) : Reflection (entries ν) := by
  intro ι τ h D z
  have fin : ∀ i j, Integrable (integrand τ z i j) (spectral ν : Measure ℝ) :=
    fun i j => (((spectral_laplace ν).finite (add_pos (h i) (h j)).le).ofReal
      (𝕜 := ℂ)).const_mul _
  have u : 0 ≤ ∫ x, ∑ i ∈ D, ∑ j ∈ D, integrand τ z i j x ∂(spectral ν : Measure ℝ) :=
    integral_nonneg (gram D τ z)
  rw [integral_finsetSum D (fun i _ => integrable_finsetSum D (fun j _ => fin i j))] at u
  refine le_of_le_of_eq u (sum_congr rfl fun i _ => ?_)
  rw [integral_finsetSum D (fun j _ => fin i j)]
  refine sum_congr rfl fun j _ => ?_
  unfold integrand
  rw [integral_const_mul,integral_complex_ofReal]
  rfl

end YMCS.Marked.TimeSector
end

end

-- SectorLaw
section
/-! Reconstruct every limiting law before asking whether it has a positive gap. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

def model (ν : FiniteMeasure Heat) : Law where
  data := entries ν
  rate := 2 * 0
  reflect := reflection ν
  spectral := all_forms (by simp)

lemma scalar_gap : Gap (model ν) μ ↔ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  rw [gap_iff]
  refine ⟨fun h => ?_,all_forms⟩
  obtain ⟨ρ,r⟩ := h {0} (fun _ => 1)
  have e (s : ℝ) (a : 0 < s) : physical ν s = Cutoff.transform ρ s := by
    simpa [model,form,entries] using r.value s a
  have g := r.gap
  rw [show 2*μ/2=μ by ring] at g
  apply (spectral_laplace ν).samples_iff.mp
  intro n k
  rw [e _ (by positivity),e _ (by positivity),e _ (by positivity)]
  exact r.laplace.samples g n k

theorem scalar_excited :
    Excited (model ν) ↔ 0 < (spectral ν : Measure ℝ) (Set.Ioi 0) := by
  rw [excited_iff,(spectral_laplace ν).positive_iff zero_lt_one,mul_one]
  constructor
  · intro h
    obtain ⟨i,d⟩ := (model ν).spectral.detect one_pos h
    simpa [model,entries] using d
  · intro h
    refine ⟨1,2,one_pos,by norm_num,fun e => ?_⟩
    have l := congrArg (fun M : Table => (M 0 0).re) e
    exact h.ne' (by simpa [model,entries] using l)

end YMCS.Marked.TimeSector
end

end

-- SectorCyclic
section
/-! One vector generates the completed reconstructed space under positive-time translation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

def source (ν : FiniteMeasure Heat) := origin (model ν) 0

lemma same_source (ν : FiniteMeasure Heat) (i : ℕ) :
    origin (model ν) i = source ν := by
  apply sub_eq_zero.mp
  apply T_zero_only 1
  rw [map_sub,source,at_time _ (by simp),at_time _ (by simp)]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [_root_.inner_sub_left,_root_.inner_sub_right,_root_.inner_sub_right,correlation,
    correlation,correlation,correlation]
  simp only [model,entries,sub_self]

def orbit (ν : FiniteMeasure Heat) (s : ℝ≥0) := T s (source ν)

theorem generates (ν : FiniteMeasure Heat) :
    (Submodule.span ℂ (Set.range (orbit ν))).topologicalClosure = ⊤ := by
  let M := Submodule.span ℂ (Set.range (orbit ν))
  rw [eq_top_iff]
  intro f _
  apply cyclic (P := fun x => x ∈ M.topologicalClosure) M.isClosed_topologicalClosure
    M.topologicalClosure.zero_mem (fun _ _ => M.topologicalClosure.add_mem)
    (fun b _ => M.topologicalClosure.smul_mem b) _ f
  intro i s
  rw [same_source]
  exact M.le_topologicalClosure (Submodule.subset_span ⟨s,rfl⟩)

lemma response (ν : FiniteMeasure Heat) (s : ℝ≥0) (h : 0 < (s:ℝ)) :
    ⟪source ν,orbit ν s⟫_ℂ = (physical ν s : ℂ) :=
  realize (model ν) 0 0 s h

end YMCS.Marked.TimeSector
end

end

-- SectorVectors
section
/-! Mixed inner products of translated source vectors for the scalar law. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

lemma orbit_inner (ν : FiniteMeasure Heat) (s r : ℝ≥0) (v : 0 < (s:ℝ) + r) :
    ⟪orbit ν s,orbit ν r⟫_ℂ = (physical ν (s+r) : ℂ) := by
  rw [orbit,orbit,T_symmetric,← T_add]
  exact response _ (s+r) v

def packet (ν : FiniteMeasure Heat) (D : Finset ℕ) (z : ℕ → ℂ) (τ : ℕ → ℝ≥0) :=
  ∑ i ∈ D, z i • orbit ν (τ i)

lemma packet_inner (ν : FiniteMeasure Heat) (D E : Finset ℕ) (z w : ℕ → ℂ) (τ σ : ℕ → ℝ≥0)
    (h : ∀ i ∈ D, ∀ j ∈ E, 0 < (τ i:ℝ) + σ j) :
    ⟪packet ν D z τ,packet ν E w σ⟫_ℂ =
      ∑ i ∈ D, ∑ j ∈ E, conj (z i) * w j * (physical ν ((τ i:ℝ) + σ j) : ℂ) := by
  rw [packet,packet,sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [inner_smul_left,inner_smul_right,orbit_inner _ _ _ (h i hi j hj),mul_assoc]

end YMCS.Marked.TimeSector
end

end

-- SectorPairing
section
/-! Mixed pairings of finite combinations are moving limits of the signed continuum readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

theorem pairing_limit (h : PlaneLimit atTop id p G ν)
    (D E : Finset ℕ) (z w : ℕ → ℂ) (τ σ : ℕ → ℝ≥0)
    (v : ∀ i ∈ D, ∀ j ∈ E, 0 < (τ i:ℝ) + σ j)
    (t : ℕ → ℕ → ℕ → ℝ)
    (l : ∀ i ∈ D, ∀ j ∈ E, Tendsto (t i j) atTop (𝓝 ((τ i:ℝ) + σ j))) :
    Tendsto (fun n => ∑ i ∈ D, ∑ j ∈ E,
      conj (z i) * w j * covariance p G n (t i j n)) atTop
      (𝓝 ⟪packet ν D z τ,packet ν E w σ⟫_ℂ) := by
  rw [packet_inner ν D E z w τ σ v]
  exact tendsto_finsetSum _ fun i a => tendsto_finsetSum _ fun j b =>
    (h _ (v i a j b) _ (l i a j b)).const_mul _

theorem matrix_element (h : PlaneLimit atTop id p G ν) (s : ℝ≥0) (a : 0 < (s:ℝ))
    {x : ℕ → ℝ} (l : Tendsto x atTop (𝓝 (s:ℝ))) :
    Tendsto (fun n => covariance p G n (x n)) atTop (𝓝 ⟪source ν,orbit ν s⟫_ℂ) := by
  rw [response _ _ a]
  exact h _ a _ l

end YMCS.Marked.TimeSector
end

end

-- SectorResult
section
/-! A two-reading criterion for the gap on the entire one-observable Hilbert space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeSector
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair Cutoff.Mixed Cutoff.Words.Reconstruct
open scoped ComplexOrder InnerProductSpace NNReal


variable {p : Label} {k : ℤ} {μ t : ℝ} {G : Samples 2 → ℂ}
variable {ν : FiniteMeasure Heat} {F : ℕ → ℝ}
open Real

def HasSector (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ ν, PlaneLimit atTop id p G ν ∧ Gap (model ν) μ ∧ Excited (model ν)

theorem sector_criterion (a : RealizesPair k p G) (b : InitialBound p G) (v : 0 < μ) :
    HasSector p G μ ↔ (∃ F, CircleCubes.Values p G F ∧ F 2 < F 1) ∧ Drop p G μ := by
  rw [← active_criterion a b v]
  simp only [HasSector,Active,scalar_gap,scalar_excited]

theorem sector_of_squares {g R : ℝ} (a : 0 < g) (b : 0 < R) (v : 0 < μ)
    (u : TwoWidths.OneReference (k.natAbs:ℤ)) (w : OuterSquares.SingleSequence (k.natAbs:ℤ))
    (p : Label) :
    ∃ G, RealizesPair (k.natAbs:ℤ) p G ∧ (InitialBound p G →
      (HasSector p G μ ↔ (∃ F, CircleCubes.Values p G F ∧ F 2 < F 1) ∧ Drop p G μ)) := by
  obtain ⟨G,h⟩ := from_torus a b ((OuterSquares.torus_single_sequence k a b).mpr ⟨u,w⟩) p
  exact ⟨G,h,fun t => sector_criterion h t v⟩

end YMCS.Marked.TimeSector
end

end

-- CurveModes
section
/-! Compare the curvature at an intermediate time with the first and a late curvature, for every nonnegative mode. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeDifferences
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {s : ListSpectrum} {θ φ : ℝ} {m : ℕ}

lemma cut_mode (a : 0 ≤ x) (v : 0 < φ) (u : j+1 ≤ m) :
    bump x (j+1) ≤ φ^j * bump x 1 + φ^(j+1) * (bump x m / φ^m) := by
  have h : 0 ≤ bump x m := by unfold bump; positivity
  rcases le_total x φ with r|r
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    unfold bump
    rw [pow_succ,pow_one,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a r j) a) (sq_nonneg _)
  refine le_add_of_nonneg_of_le (by unfold bump; positivity) ?_
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),bump,bump,pow_add φ (j+1) d,pow_add x (j+1) d]
  calc
    _ = φ^(j+1) * (x^(j+1)*φ^d*(1-x)^2) := by ring
    _ ≤ _ := by gcongr

theorem cut_list (s : ListSpectrum) (v : 0 < φ) (u : j+1 ≤ m) :
    curve (moment s) (j+1) ≤ φ^j * curve (moment s) 1 +
      φ^(j+1) * (curve (moment s) m / φ^m) := by
  rw [curve_modes,curve_modes,curve_modes,mul_sum,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (cut_mode (s.positive i) v u) (s.charge i)
  refine h.trans_eq ?_
  ring

end YMCS.Marked.TimeDifferences
end

end

-- CurveGrid
section
/-! Within any one cube the integer samples are limits of finite CutSpectra.moment sequences up to the required horizon. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeDifferences
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {s : ListSpectrum} {θ φ : ℝ} {m : ℕ}

def row (p : Label) (G : Samples 2 → ℂ) (n j : ℕ) := (covariance p G n j).re

def discrete (k : ℤ) (p : Label) (n i j : ℕ) := (lattice k p n i j).re

lemma unit_moments (k : ℤ) (p : Label) (n i : ℕ) :
    ∃ s : ListSpectrum, ∀ j ≤ n+2, discrete k p n i j = CutSpectra.moment s j := by
  obtain ⟨s,e⟩ := path_measurement k (fits p n i)
  refine ⟨powers s (resolution i),fun j l => ?_⟩
  let f : ℕ → ℕ := fun _ => i
  have u := within_end le_rfl f p (n:=n)
  change Midpoint.width (family p f) n * (n+2) ≤ span n i at u
  rw [unit_count] at u
  have r : resolution i * j ≤ span n i+1 :=
    (Nat.mul_le_mul_left _ l).trans (u.trans (Nat.le_succ _))
  have t := unit_identity k p n j f
  change (readings k (clover p n i) (Midpoint.width (family p f) n * j)).re =
    discrete k p n i j at t
  rw [unit_count] at t
  rw [← t,powers_moment,e _ r,Complex.ofReal_re]

lemma room (u : j ≤ n+2) : (j:ℝ) ∈ Set.Icc 0 (duration n) := by
  refine ⟨by positivity,le_trans ?_ (before_end (n:=n) le_rfl)⟩
  exact_mod_cast u

lemma fixed_row (a : RealizesPair k p G) (u : j ≤ n+2) :
    Tendsto (fun i => discrete k p n i j) atTop (𝓝 (row p G n j)) :=
  (Complex.continuous_re.tendsto _).comp (a.fixed (room u))

end YMCS.Marked.TimeDifferences
end

end

-- CurveFixed
section
/-! The curvature comparison survives the fixed-torus continuum limit. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeDifferences
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {s : ListSpectrum} {θ φ : ℝ} {m : ℕ}

lemma fixed_curve (a : RealizesPair k p G) (u : j ≤ n) :
    Tendsto (fun i => curve (discrete k p n i) j) atTop (𝓝 (curve (row p G n) j)) :=
  ((fixed_row a (show j ≤ n+2 by omega)).sub
    ((fixed_row a (show j+1 ≤ n+2 by omega)).const_mul 2)).add
      (fixed_row a (show j+2 ≤ n+2 by omega))

lemma curve_entry (a : ∀ j ≤ n+2, discrete k p n i j = CutSpectra.moment s j) (u : j ≤ n) :
    curve (discrete k p n i) j = curve (CutSpectra.moment s) j := by
  rw [curve,curve,a _ (by omega),a _ (by omega),a _ (by omega)]

lemma fixed_nonneg (a : RealizesPair k p G) (u : j ≤ n) :
    0 ≤ curve (row p G n) j := by
  apply ge_of_tendsto (fixed_curve a u)
  filter_upwards with i
  obtain ⟨s,y⟩ := unit_moments k p n i
  rw [curve_entry y u]
  exact curve_positive _ _

theorem fixed_compare (a : RealizesPair k p G) (v : 0 < φ) (u : j+1 ≤ m) (e : m ≤ n) :
    curve (row p G n) (j+1) ≤ φ^j * curve (row p G n) 1 +
      φ^(j+1) * (curve (row p G n) m / φ^m) := by
  apply le_of_tendsto_of_tendsto (fixed_curve a (u.trans e))
    (((fixed_curve a (show 1 ≤ n by omega)).const_mul (φ^j)).add
      (((fixed_curve a e).div_const (φ^m)).const_mul (φ^(j+1))))
  filter_upwards with i
  obtain ⟨s,y⟩ := unit_moments k p n i
  rw [curve_entry y (u.trans e),curve_entry y (by omega),curve_entry y e]
  exact cut_list _ v u

end YMCS.Marked.TimeDifferences
end

end

-- CurveLate
section
/-! A late curvature test follows from a single late first difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeDifferences
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {s : ListSpectrum} {θ φ : ℝ} {m : ℕ}

def Triple (p : Label) (G : Samples 2 → ℂ) (μ : ℝ) :=
  ∃ (M : ℕ → ℕ) (C : ℝ), Tendsto M atTop atTop ∧ ∀ᶠ n in atTop, M n ≤ n ∧
    curve (row p G n) (M n) ≤ C * exp (-μ)^(M n)

lemma triple_of_drop (a : RealizesPair k p G) (d : Drop p G μ) : Triple p G μ := by
  obtain ⟨M,B,t,h⟩ := d
  refine ⟨M,B,t,?_⟩
  filter_upwards [h] with n s
  refine ⟨s.1,le_trans ?_ s.2⟩
  have u := a.decreasing (room (show M n+1 ≤ n+2 by omega))
    (room (show M n+2 ≤ n+2 by omega)) (by exact_mod_cast (show M n+1 ≤ M n+2 by omega))
  rw [curve,row,row,row,Nat.cast_add,Nat.cast_one]
  rw [Nat.cast_add (M n) 1,Nat.cast_one] at u
  linarith only [u]

lemma negligible (a : RealizesPair k p G) {M : ℕ → ℕ}
    (l : Tendsto M atTop atTop)
    (h : ∀ᶠ n in atTop, M n ≤ n ∧ curve (row p G n) (M n) ≤ C * exp (-μ)^(M n))
    (v : exp (-μ) < φ) :
    Tendsto (fun n => curve (row p G n) (M n) / φ^(M n)) atTop (𝓝 0) := by
  have r := (exp_pos _).trans v
  have y := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (exp_pos _).le r.le)
    ((div_lt_one r).mpr v)
  have z := (y.comp l).const_mul C
  rw [mul_zero] at z
  apply squeeze_zero' _ _ z
  · filter_upwards [h] with n b
    exact div_nonneg (fixed_nonneg a b.1) (by positivity)
  filter_upwards [h] with n b
  simpa only [Function.comp_apply,div_pow,mul_div_assoc] using
    div_le_div_of_nonneg_right b.2 (pow_nonneg r.le (M n))

end YMCS.Marked.TimeDifferences
end

end

-- CurveRate
section
/-! The exact exponent holds for limiting second differences without any bound at the origin. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeDifferences
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {s : ListSpectrum} {θ φ : ℝ} {m : ℕ}

def Curvatures (p : Label) (G : Samples 2 → ℂ) (F : ℕ → ℝ) :=
  ∀ j : ℕ, 0 < j → Tendsto (fun n => curve (row p G n) j) atTop (𝓝 (F j))

lemma relaxed (a : RealizesPair k p G) (b : Curvatures p G F) (d : Triple p G μ)
    (v : exp (-μ) < φ) (j : ℕ) :
    F (j+1) ≤ φ^j * F 1 := by
  obtain ⟨M,C,l,h⟩ := d
  have y := ((b _ one_pos).const_mul (φ^j)).add ((negligible a l h v).const_mul (φ^(j+1)))
  rw [mul_zero,add_zero] at y
  apply le_of_tendsto_of_tendsto (b _ (Nat.succ_pos j)) y
  filter_upwards [l.eventually (eventually_ge_atTop (j+1)),h] with n u e
  exact fixed_compare a ((exp_pos _).trans v) u e.1

theorem rate (a : RealizesPair k p G) (b : Curvatures p G F) (d : Triple p G μ) (j : ℕ) :
    F (j+1) ≤ exp (-μ)^j * F 1 := by
  have h : Continuous (fun x : ℝ => x^j * F 1) := by fun_prop
  apply ge_of_tendsto ((h.continuousWithinAt (s:=Set.Ioi (exp (-μ))) (x:=exp (-μ))).tendsto)
  filter_upwards [self_mem_nhdsWithin] with x l
  exact relaxed a b d l j

end YMCS.Marked.TimeDifferences
end

end

-- CurveAnswer
section
/-! The late triple is necessary as well as sufficient for exponential decay of the limiting curvature. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.TimeDifferences
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {s : ListSpectrum} {θ φ : ℝ} {m : ℕ}

theorem triple_iff (a : RealizesPair k p G) (b : Curvatures p G F) :
    Triple p G μ ↔ ∀ j : ℕ, F (j+1) ≤ exp (-μ)^j * F 1 := by
  refine ⟨rate a b,fun h => ?_⟩
  have y (j : ℕ) : ∀ᶠ n in atTop, j+1 ≤ n ∧
      curve (row p G n) (j+1) ≤ exp (-μ)^j * (F 1+1) := by
    have r := (h j).trans_lt (mul_lt_mul_of_pos_left (lt_add_one _) (pow_pos (exp_pos _) _))
    exact (eventually_ge_atTop _).and (((b _ (Nat.succ_pos j)).eventually
      (gt_mem_nhds r)).mono fun _ g => g.le)
  obtain ⟨N,r,z⟩ := select_slowly step_pos scale_limit y
  refine ⟨fun n => N n+1,(F 1+1)/exp (-μ),
    tendsto_atTop_mono (fun i => Nat.le_succ (N i)) r,?_⟩
  filter_upwards [z] with n e
  refine ⟨e.1,e.2.trans_eq ?_⟩
  rw [pow_succ]
  field_simp

theorem drop_of_limits (h : ∀ j : ℕ, 0 < j → Tendsto (fun n =>
    row p G n j - row p G n (j+1)) atTop (𝓝 (F j)))
    (w : ∀ j : ℕ, 0 < j → F j ≤ C * exp (-μ)^j) :
    Drop p G μ := by
  have y (j : ℕ) : ∀ᶠ n in atTop, j+1 ≤ n ∧
      row p G n (j+1) - row p G n (j+1+1) ≤ (C+1) * exp (-μ)^(j+1) := by
    have r := (w _ (Nat.succ_pos j)).trans_lt
      (mul_lt_mul_of_pos_right (lt_add_one _) (pow_pos (exp_pos _) _))
    exact (eventually_ge_atTop _).and (((h _ (Nat.succ_pos j)).eventually
      (gt_mem_nhds r)).mono fun _ g => g.le)
  obtain ⟨N,r,z⟩ := select_slowly step_pos scale_limit y
  refine ⟨fun n => N n+1,C+1,tendsto_atTop_mono (fun i => Nat.le_succ (N i)) r,?_⟩
  filter_upwards [z] with n e
  refine ⟨e.1,?_⟩
  simpa only [row,Nat.cast_add,Nat.cast_one] using e.2

end YMCS.Marked.TimeDifferences
end

end

-- JointOrbitFlow
section
/-! Symmetric contraction semigroups on a common complex inner product space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

structure Flow (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  T : ℝ≥0 → E →L[ℂ] E
  start : ∀ f, T 0 f = f
  law : ∀ s t f, T (s+t) f = T s (T t f)
  contract : ∀ s f, ‖T s f‖ ≤ ‖f‖
  symm : ∀ s f g, ⟪T s f,g⟫_ℂ = ⟪f,T s g⟫_ℂ

variable (A : Flow E)

def delta (x : E) := x - A.T 1 x

def invariant (x : E) := ∀ s, A.T s x = x

def excited (x : E) := ∀ y, invariant A y → ⟪y,x⟫_ℂ = 0

lemma delta_excited (x : E) : excited A (delta A x) := by
  intro y hy
  rw [delta,inner_sub_right,← A.symm,hy,sub_self]

lemma commute (s : ℝ≥0) (x : E) : delta A (A.T s x) = A.T s (delta A x) := by
  rw [delta,delta,map_sub,← A.law,← A.law,add_comm s]

lemma decreasing (w : s ≤ t) (x : E) : ‖A.T t x‖ ≤ ‖A.T s x‖ := by
  obtain ⟨u,rfl⟩ := exists_add_of_le w
  rw [add_comm,A.law]
  exact A.contract _ _

end YMCS.Marked.CommonTime
end

end

-- JointOrbitInvariant
section
/-! One unit of time detects the entire invariant subspace. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

lemma nat_fixed (p : A.T 1 x = x) (n : ℕ) : A.T n x = x := by
  induction n with
  | zero => rw [Nat.cast_zero,A.start]
  | succ n ih => rw [Nat.cast_succ,A.law,p,ih]

lemma norm_fixed (p : A.T 1 x = x) (s : ℝ≥0) : ‖A.T s x‖ = ‖x‖ := by
  refine le_antisymm (A.contract s x) ?_
  obtain ⟨n,b⟩ := exists_nat_ge s
  exact (congrArg norm (nat_fixed A p n)).symm.le.trans (decreasing A b x)

lemma invariant_of_one (p : A.T 1 x = x) : invariant A x := by
  intro s
  have e : ‖x - A.T s x‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ),norm_fixed A p]
    have h : ⟪x,A.T s x⟫_ℂ = ⟪A.T (s/2) x,A.T (s/2) x⟫_ℂ := by
      rw [A.symm,← A.law,add_halves]
    rw [h,inner_self_eq_norm_sq,norm_fixed A p]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))).symm

lemma fixed_of_perp (h : ∀ y, ⟪delta A y,x⟫_ℂ = 0) : invariant A x := by
  have d : ⟪delta A x,delta A x⟫_ℂ = 0 := by
    have r := h (delta A x)
    rw [delta,inner_sub_left,A.symm] at r
    rw [show ⟪delta A x,delta A x⟫_ℂ =
      ⟪delta A x,x⟫_ℂ - ⟪delta A x,A.T 1 x⟫_ℂ from inner_sub_right _ _ _]
    exact r
  exact invariant_of_one A (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp d)).symm

end YMCS.Marked.CommonTime
end

end

-- JointOrbitRate
section
/-! The doubling inequality removes all vector-dependent constants. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

def weight (μ : ℝ) (x : E) (s : ℝ≥0) := exp ((s:ℝ)*μ) * ‖A.T s x‖

lemma weight_double (μ : ℝ) (x : E) (s : ℝ≥0) :
    (weight A μ x s)^2 ≤ weight A μ x 0 * weight A μ x (s+s) := by
  have r : ‖A.T s x‖^2 ≤ ‖x‖ * ‖A.T (s+s) x‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),A.symm,← A.law]
    exact re_inner_le_norm _ _
  simp only [weight,NNReal.coe_zero,zero_mul,exp_zero,one_mul,A.start,NNReal.coe_add]
  rw [mul_pow,pow_two,← exp_add,add_mul,mul_left_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left r (exp_pos _).le

def sharp (μ : ℝ) (x : E) :=
  ∀ s : ℝ≥0, ‖A.T s x‖ ≤ exp (-(s:ℝ)*μ) * ‖x‖

lemma sharpen : (∃ C, ∀ s, weight A μ x s ≤ C) ↔ sharp A μ x := by
  have h (s : ℝ≥0) : weight A μ x s ≤ ‖x‖ ↔ ‖A.T s x‖ ≤ exp (-(s:ℝ)*μ) * ‖x‖ := by
    rw [weight,neg_mul,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  refine ⟨fun u s => (h s).mp ?_,fun p => ⟨‖x‖,fun s => (h s).mpr (p s)⟩⟩
  have e := Cutoff.Words.Reconstruct.doubling (weight A μ x)
    (fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _)) u (weight_double A μ x) s
  simpa only [weight,NNReal.coe_zero,zero_mul,exp_zero,one_mul,A.start] using e

end YMCS.Marked.CommonTime
end

end

-- JointOrbitLinear
section
/-! Addition and scalar multiplication preserve sharp decay. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

lemma bound (p : sharp A μ x) (s : ℝ≥0) : weight A μ x s ≤ ‖x‖ := by
  have h (t : ℝ≥0) : weight A μ x t ≤ ‖x‖ ↔ ‖A.T t x‖ ≤ exp (-(t:ℝ)*μ) * ‖x‖ := by
    rw [weight,neg_mul,exp_neg,le_inv_mul_iff₀ (exp_pos _)]
  exact (h s).mpr (p s)

lemma add_sharp (p : sharp A μ x) (q : sharp A μ y) : sharp A μ (x+y) := by
  apply (sharpen A).mp
  refine ⟨‖x‖+‖y‖,fun s => ?_⟩
  have g : weight A μ (x+y) s ≤ weight A μ x s + weight A μ y s := by
    rw [weight,weight,weight,map_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (exp_pos _).le
  exact g.trans (add_le_add (bound A p s) (bound A q s))

lemma smul_sharp (b : ℂ) (p : sharp A μ x) : sharp A μ (b • x) := by
  intro s
  rw [map_smul,norm_smul,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (p s) (norm_nonneg _)

lemma zero_sharp (μ : ℝ) : sharp A μ 0 := by
  intro s
  rw [map_zero,norm_zero,mul_zero]

end YMCS.Marked.CommonTime
end

end

-- JointOrbitClosed
section
/-! The exact decay bound defines a closed linear subspace stable under all time shifts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

def fast (μ : ℝ) : Submodule ℂ E where
  carrier := {x | sharp A μ x}
  zero_mem' := zero_sharp A μ
  add_mem' := add_sharp A
  smul_mem' := fun b {_} p => smul_sharp A b p

lemma fast_closed (μ : ℝ) : IsClosed (fast A μ : Set E) := by
  change IsClosed {x : E | ∀ s : ℝ≥0, ‖A.T s x‖ ≤ exp (-(s:ℝ)*μ) * ‖x‖}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun s => isClosed_le (A.T s).continuous.norm
    (continuous_const.mul continuous_norm)

lemma fast_shift (p : x ∈ fast A μ) (s : ℝ≥0) : A.T s x ∈ fast A μ := by
  change sharp A μ (A.T s x)
  change sharp A μ x at p
  apply (sharpen A).mp
  refine ⟨‖x‖,fun t => le_trans ?_ (bound A p t)⟩
  rw [weight,weight,← A.law,add_comm,A.law]
  exact mul_le_mul_of_nonneg_left (A.contract s _) (exp_pos _).le

end YMCS.Marked.CommonTime
end

end

-- JointOrbitDensity
section
/-! Control on the differences of a generating family suffices on the full orthogonal complement. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

def generates (u : I → E) :=
  (Submodule.span ℂ (Set.range (fun z : I × ℝ≥0 => A.T z.2 (u z.1)))).topologicalClosure = ⊤

def Gap (μ : ℝ) := ∀ x, excited A x → sharp A μ x

lemma all_deltas {u : I → E} (h : generates A u) (d : ∀ i, delta A (u i) ∈ fast A μ) :
    ∀ y, delta A y ∈ fast A μ := by
  let D : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - A.T 1
  let M := (fast A μ).comap D.toLinearMap
  have e : IsClosed (M : Set E) := (fast_closed A μ).preimage D.continuous
  have j : (⊤ : Submodule ℂ E) ≤ M := by
    rw [← h]
    refine Submodule.topologicalClosure_minimal _ ?_ e
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,s⟩,rfl⟩
    change delta A (A.T s (u i)) ∈ fast A μ
    rw [commute]
    exact fast_shift A (d i) s
  exact fun y => j (show y ∈ (⊤ : Submodule ℂ E) from trivial)

theorem transfer [CompleteSpace E] {u : I → E} (h : generates A u)
    (d : ∀ i, delta A (u i) ∈ fast A μ) : Gap A μ := by
  have l := all_deltas A h d
  intro x hx
  have p : x ∈ (fast A μ)ᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun y hy => hx y ?_
    apply fixed_of_perp A
    exact fun z => ((fast A μ).mem_orthogonal _).mp hy _ (l z)
  rw [Submodule.orthogonal_orthogonal_eq_closure] at p
  exact (fast A μ).topologicalClosure_minimal le_rfl (fast_closed A μ) p

end YMCS.Marked.CommonTime
end

end

-- JointOrbitEnergy
section
/-! Two successive diagonal drops give the time-difference energy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

def step (x : E) (j : ℕ) := (⟪x,A.T j (delta A x)⟫_ℂ).re

def energy (x : E) (j : ℕ) := (⟪delta A x,A.T j (delta A x)⟫_ℂ).re

lemma gradient (x : E) (j : ℕ) :
    step A x j = (⟪x,A.T j x⟫_ℂ).re - (⟪x,A.T (j+1:ℕ) x⟫_ℂ).re := by
  rw [step,delta,map_sub,inner_sub_right,Complex.sub_re,Nat.cast_succ,A.law]

lemma energy_step (x : E) (j : ℕ) : energy A x j = step A x j - step A x (j+1) := by
  unfold energy step
  have h (y : E) : ⟪delta A x,y⟫_ℂ = ⟪x,y⟫_ℂ - ⟪x,A.T 1 y⟫_ℂ := by
    rw [delta,inner_sub_left,A.symm]
  rw [h,← A.law,Complex.sub_re,Nat.cast_succ,add_comm (1:ℝ≥0)]

lemma energy_square (x : E) (j : ℕ) :
    energy A x (j+j) = ‖A.T j (delta A x)‖^2 := by
  rw [energy,Nat.cast_add,A.law,← A.symm]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

lemma bounded_step (g : Gap A μ) (x : E) (j : ℕ) :
    step A x j ≤ (‖x‖ * ‖delta A x‖) * exp (-μ)^j := by
  refine (re_inner_le_norm (𝕜 := ℂ) x (A.T j (delta A x))).trans ((mul_le_mul_of_nonneg_left
    (g _ (delta_excited A x) j) (norm_nonneg _)).trans_eq ?_)
  rw [NNReal.coe_natCast,← exp_nat_mul,mul_neg,neg_mul]
  ring

end YMCS.Marked.CommonTime
end

end

-- JointOrbitInteger
section
/-! A curvature bound controls the exponentially weighted orbit at every integer. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

def Rate (μ : ℝ) (x : E) :=
  ∀ j : ℕ, energy A x (j+1) ≤ exp (-μ)^j * energy A x 1

lemma nat_weight (r : Rate A μ x) (n : ℕ) :
    (weight A μ (delta A x) (n+1:ℕ))^2 ≤ exp μ * energy A x 1 := by
  have h := r (n+n+1)
  rw [show n+n+1+1=n+1+(n+1) by omega,energy_square] at h
  rw [weight,mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_assoc,pow_two,← exp_add,← exp_nat_mul,← exp_add,NNReal.coe_natCast]
  push_cast
  ring_nf

lemma integer_bound (r : Rate A μ x) :
    ∃ C, ∀ n : ℕ, weight A μ (delta A x) n ≤ C := by
  refine ⟨max ‖delta A x‖ √(exp μ * energy A x 1),fun n => ?_⟩
  cases n with
  | zero =>
    rw [Nat.cast_zero,weight,NNReal.coe_zero,zero_mul,exp_zero,one_mul,A.start]
    exact le_max_left _ _
  | succ n => exact (le_sqrt_of_sq_le (nat_weight A r n)).trans (le_max_right _ _)

end YMCS.Marked.CommonTime
end

end

-- JointOrbitContinuous
section
/-! Contraction fills in fractional times and doubling restores the exact norm bound. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

lemma floor_bound (v : 0 < μ) (s : ℝ≥0) (x : E) :
    weight A μ x s ≤ exp μ * weight A μ x ⌊(s:ℝ)⌋₊ := by
  let n := ⌊(s:ℝ)⌋₊
  have u : (n : ℝ≥0) ≤ s := by exact_mod_cast (Nat.floor_le s.coe_nonneg : (n:ℝ) ≤ s)
  have e : (s:ℝ) < (n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [weight,weight,← mul_assoc,← exp_add,NNReal.coe_natCast]
  refine mul_le_mul ?_ (decreasing A u x) (norm_nonneg _) (exp_pos _).le
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right e.le v.le]

theorem fast_delta (v : 0 < μ) (r : Rate A μ x) : delta A x ∈ fast A μ := by
  change sharp A μ (delta A x)
  apply (sharpen A).mp
  obtain ⟨C,h⟩ := integer_bound A r
  refine ⟨exp μ * C,fun s => ?_⟩
  exact (floor_bound A v s _).trans (mul_le_mul_of_nonneg_left (h _) (exp_pos _).le)

end YMCS.Marked.CommonTime
end

end

-- JointOrbitRead
section
/-! Match only unit drops of the signed continuum covariances to the common time evolution. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ}

def Reads (p : Label) (G : Samples 2 → ℂ) (x : E) :=
  ∀ j : ℕ, 0 < j → Tendsto (fun n => row p G n j - row p G n (j+1))
    atTop (𝓝 (step A x j))

lemma reads_of_values
    (h : CircleCubes.Values p G (fun j => (⟪x,A.T j x⟫_ℂ).re)) :
    Reads A p G x := by
  intro j v
  rw [gradient]
  exact (h j v).sub (h (j+1) (Nat.succ_pos _))

lemma read_energy (h : Reads A p G x) :
    Curvatures p G (energy A x) := by
  intro j u
  rw [energy_step]
  refine ((h j u).sub (h _ (Nat.succ_pos j))).congr fun n => ?_
  rw [curve]
  ring

lemma test_vector (v : 0 < μ) (a : RealizesPair k p G)
    (h : Reads A p G x) (d : Triple p G μ) : delta A x ∈ fast A μ :=
  fast_delta A v (TimeDifferences.rate a (read_energy A h) d)

lemma test_necessary (h : Reads A p G x) (b : Gap A μ) : Drop p G μ :=
  drop_of_limits h (fun j _ => bounded_step A b x j)

end YMCS.Marked.CommonTime
end

end

-- JointOrbitFamily
section
/-! Common rate with generator-dependent prefactors and independently chosen late times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ}

variable {u : I → E} {labels : I → Label} {fields : I → Samples 2 → ℂ}

theorem joint_triple [CompleteSpace E] (v : 0 < μ) (h : generates A u)
    (a : ∀ i, RealizesPair k (labels i) (fields i))
    (r : ∀ i, Reads A (labels i) (fields i) (u i)) :
    Gap A μ ↔ ∀ i, Triple (labels i) (fields i) μ :=
  ⟨fun b i => triple_of_drop (a i) (test_necessary A (r i) b),
   fun w => transfer A h (fun i => test_vector A v (a i) (r i) (w i))⟩

theorem joint_pair [CompleteSpace E] (v : 0 < μ) (h : generates A u)
    (a : ∀ i, RealizesPair k (labels i) (fields i))
    (r : ∀ i, Reads A (labels i) (fields i) (u i)) :
    Gap A μ ↔ ∀ i, Drop (labels i) (fields i) μ :=
  ⟨fun b i => test_necessary A (r i) b,
   fun w => (joint_triple A v h a r).mpr fun i => triple_of_drop (a i) (w i)⟩

theorem diagonal_rate [CompleteSpace E] (v : 0 < μ) (h : generates A u) :
    Gap A μ ↔ ∀ i, Rate A μ (u i) := by
  refine ⟨fun b i j => ?_,fun g => transfer A h (fun i => fast_delta A v (g i))⟩
  have y (n : ℕ) : energy A (u i) n = ‖A.T ((n:ℝ≥0)/2) (delta A (u i))‖^2 := by
    rw [energy,← inner_self_eq_norm_sq (𝕜 := ℂ),A.symm,← A.law,add_halves]
    rfl
  rw [y,y]
  have e := b _ (delta_excited A (A.T (1/2) (u i))) ((j:ℝ≥0)/2)
  rw [commute,← A.law,← add_div] at e
  have q := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,pow_two (exp _),← exp_add,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_ofNat] at q
  rw [Nat.cast_succ,Nat.cast_one,← exp_nat_mul]
  rwa [show -((j:ℝ)/2)*μ + -(j/2)*μ = j*(-μ) by ring] at q

end YMCS.Marked.CommonTime
end

end

-- JointOrbitSignal
section
/-! Positive curvature at time two detects the nonzero orthogonal complement under injective time evolution. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ}

variable {u : I → E}

def Active := ∃ x, excited A x ∧ x ≠ 0

lemma trivial_of_constant (h : generates A u) (d : ∀ i, delta A (u i) = 0) :
    ¬ Active A := by
  let D : E →L[ℂ] E := ContinuousLinearMap.id ℂ E - A.T 1
  have j : (⊤ : Submodule ℂ E) ≤ D.ker := by
    rw [← h]
    refine Submodule.topologicalClosure_minimal _ ?_ D.isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,s⟩,rfl⟩
    change delta A (A.T s (u i)) = 0
    rw [commute,d,map_zero]
  rintro ⟨x,g,e⟩
  have q : delta A x = 0 := j (show x ∈ (⊤ : Submodule ℂ E) from trivial)
  have f := invariant_of_one A (sub_eq_zero.mp q).symm
  exact e ((inner_self_eq_zero (𝕜 := ℂ)).mp (g x f))

theorem signal (h : generates A u) (e : Function.Injective (A.T 1)) :
    Active A ↔ ∃ i, 0 < energy A (u i) 2 := by
  have r (x : E) : energy A x 2 = ‖A.T 1 (delta A x)‖^2 := by
    simpa using energy_square A x 1
  constructor
  · intro l
    by_contra! w
    refine trivial_of_constant A h (fun i => e ?_) l
    have t := w i
    rw [r] at t
    rw [map_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm t (sq_nonneg _)))
  rintro ⟨i,z⟩
  refine ⟨_,delta_excited A (u i),fun q => ?_⟩
  rw [r,q,map_zero,norm_zero] at z
  norm_num at z

end YMCS.Marked.CommonTime
end

end

-- JointOrbitWitness
section
/-! One fixed triple and a late pair for each generator test nontriviality and the gap. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ}

variable {u : I → E} {labels : I → Label} {fields : I → Samples 2 → ℂ}

def Witness (labels : I → Label) (fields : I → Samples 2 → ℂ) :=
  ∃ i, ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => curve (row (labels i) (fields i) n) 2) atTop (𝓝 c)

theorem witness (h : generates A u) (e : Function.Injective (A.T 1))
    (r : ∀ i, Reads A (labels i) (fields i) (u i)) :
    Active A ↔ Witness labels fields := by
  rw [signal A h e]
  have y (i : I) := read_energy A (r i) 2 (by decide)
  constructor
  · rintro ⟨i,w⟩
    exact ⟨i,_,w,y i⟩
  rintro ⟨i,c,v,l⟩
  exact ⟨i,(tendsto_nhds_unique l (y i)) ▸ v⟩

theorem joint_criterion [CompleteSpace E] (v : 0 < μ) (h : generates A u)
    (e : Function.Injective (A.T 1)) (a : ∀ i, RealizesPair k (labels i) (fields i))
    (r : ∀ i, Reads A (labels i) (fields i) (u i)) :
    Active A ∧ Gap A μ ↔ Witness labels fields ∧ ∀ i, Drop (labels i) (fields i) μ := by
  rw [witness A h e r,joint_pair A v h a r]

end YMCS.Marked.CommonTime
end

end

-- JointOrbitOS
section
/-! Specialize the common evolution to the existing joint Osterwalder–Schrader reconstruction. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ}

open Cutoff.Words.Reconstruct

def reconstructed (B : Law) : Flow (Space B) where
  T := T
  start := T_zero
  law := T_add
  contract := T_contract
  symm := T_symmetric

lemma reconstructed_total (B : Law) :
    generates (reconstructed B) (origin B) := by
  let M := Submodule.span ℂ (Set.range (fun z : ℕ × ℝ≥0 => T z.2 (origin B z.1)))
  rw [generates,eq_top_iff]
  intro x _
  refine cyclic (P := fun y => y ∈ M.topologicalClosure) M.isClosed_topologicalClosure
    M.topologicalClosure.zero_mem (fun _ _ => M.topologicalClosure.add_mem)
    (fun b _ => M.topologicalClosure.smul_mem b) (fun i s => ?_) x
  exact M.le_topologicalClosure (Submodule.subset_span ⟨(i,s),rfl⟩)

lemma perp_iff {B : Law} (x : Space B) : excited (reconstructed B) x ↔ P x = 0 := by
  constructor
  · intro h
    have e := h (P x) (fun s => T_P s x)
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← P_symmetric,P_P,e]
  intro h y e
  rw [← (fixed_iff y).mpr e,P_symmetric,h,inner_zero_right]

lemma reconstructed_gap (B : Law) :
    Gap (reconstructed B) μ ↔ Cutoff.Words.Reconstruct.Gap B μ := by
  rw [gap_iff_ker]
  exact ⟨fun h t x e => h x ((perp_iff _).mpr e) t,
    fun h x e t => h t x ((perp_iff _).mp e)⟩

lemma reconstructed_active (B : Law) : Active (reconstructed B) ↔ Excited B := by
  simp only [Active,Excited,perp_iff,norm_pos_iff]

end YMCS.Marked.CommonTime
end

end

-- JointOrbitResult
section
/-! Diagonal differences alone test the joint reconstructed gap after identification of the generators. -/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical InnerProductSpace NNReal
namespace YMCS.Marked.CommonTime
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus 
open YMCS.Five.Exterior.Strip
open Real


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {I : Type*}
variable {μ C : ℝ} {x y : E} {s t : ℝ≥0}

variable (A : Flow E)

variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ}

open Cutoff.Words.Reconstruct
variable {labels : ℕ → Label} {fields : ℕ → Samples 2 → ℂ}

def Identifies (B : Law) (labels : ℕ → Label) (fields : ℕ → Samples 2 → ℂ) :=
  ∀ i j : ℕ, 0 < j → Tendsto (fun n =>
    row (labels i) (fields i) n j - row (labels i) (fields i) n (j+1))
    atTop (𝓝 ((B.data j i i).re - (B.data (j+1:ℕ) i i).re))

lemma read_os (B : Law) (h : Identifies B labels fields) (i : ℕ) :
    Reads (reconstructed B) (labels i) (fields i) (origin B i) := by
  intro j p
  rw [gradient]
  change Tendsto _ _ (𝓝 ((⟪origin B i,T (j:ℝ≥0) (origin B i)⟫_ℂ).re -
    (⟪origin B i,T ((j+1:ℕ):ℝ≥0) (origin B i)⟫_ℂ).re))
  rw [realize _ _ _ _ (by exact_mod_cast p),realize _ _ _ _ (by positivity),
    NNReal.coe_natCast,NNReal.coe_natCast]
  exact h i j p

theorem os_criterion (B : Law) (v : 0 < μ)
    (a : ∀ i, RealizesPair k (labels i) (fields i)) (h : Identifies B labels fields) :
    Excited B ∧ Cutoff.Words.Reconstruct.Gap B μ ↔
      Witness labels fields ∧ ∀ i, Drop (labels i) (fields i) μ := by
  rw [← reconstructed_active,← reconstructed_gap]
  exact joint_criterion _ v (reconstructed_total B) (T_injective B 1) a (read_os B h)

end YMCS.Marked.CommonTime
end

end

-- ClovDiffWeights
section
/-! Translate by one physical unit and insert the square of a unit difference in every moment weight. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

def changed (s : ListSpectrum) (d : ℕ) : ListSpectrum where
  size := s.size
  mode := s.mode
  positive := s.positive
  weight := fun i => s.weight i * s.mode i ^ d * (1 - s.mode i ^ d)^2
  charge := fun i => mul_nonneg (mul_nonneg (s.charge i)
    (pow_nonneg (s.positive i) _)) (sq_nonneg _)

lemma altered (s : ListSpectrum) (d j : ℕ) :
    CutSpectra.moment (changed s d) j =
      CutSpectra.moment s (j+d) - 2 * CutSpectra.moment s (j+d+d) +
        CutSpectra.moment s (j+d+d+d) := by
  simp only [CutSpectra.moment,changed,pow_add,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

lemma plus_one (i : ℕ) (h : 0 ≤ x) : atIndex i (x+1) = atIndex i x + resolution i := by
  rw [atIndex,atIndex,add_div,show 1 / spacingAt i = resolution i by
    rw [spacingAt,one_div,inv_inv]]
  exact Nat.floor_add_natCast (div_nonneg h (CircleCubes.step_pos _).le) _

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffData
section
/-! The reweighted lists approximate shifted second differences on the entire available interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

def diff (p : Label) (G : Samples 2 → ℂ) (n : ℕ) (x : ℝ) :=
  (covariance p G n (x+1)).re - 2*(covariance p G n (x+1+1)).re +
    (covariance p G n (x+1+1+1)).re

lemma on_integer (p : Label) (G : Samples 2 → ℂ) (n j : ℕ) :
    diff p G n j = curve (row p G n) (j+1) := by
  simp only [diff,curve,TimeDifferences.row,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rw [show (j:ℝ)+1+1+1 = j+1+2 by ring]

def Follows (p : Label) (G : Samples 2 → ℂ) (f : ℕ → ℕ) (S : ℕ → ListSpectrum) :=
  ∀ n x, 0 ≤ x → x+1+1+1 ≤ duration n →
    |CutSpectra.moment (S n) (atIndex (f n) x) - diff p G n x| ≤ 4 * CircleCubes.error 1 n

lemma approximates (a : Tracks k p G 1 f) (n : ℕ) :
    ∃ s : ListSpectrum, ∀ x : ℝ, 0 ≤ x → x+1+1+1 ≤ duration n →
      |CutSpectra.moment s (atIndex (f n) x) - diff p G n x| ≤ 4 * CircleCubes.error 1 n := by
  obtain ⟨s,e⟩ := path_measurement k (fits p n (f n))
  refine ⟨changed s (resolution (f n)),fun x l r => ?_⟩
  have h (y : ℝ) (g : 0 ≤ y) (m : y ≤ duration n) :
      |CutSpectra.moment s (atIndex (f n) y) - (covariance p G n y).re| ≤
        CircleCubes.error 1 n := by
    have b := a.real_error (n:=n) (x:=y) ⟨g,m⟩
    rw [CircleCubes.lattice,e _ ((atIndex_le (f n) (⟨y,g,m⟩ : Interval n)).trans
      (Nat.le_succ _)),Complex.ofReal_re] at b
    exact b
  rw [altered,← plus_one _ l,← plus_one _ (by positivity),← plus_one _ (by positivity),diff]
  have a₁ := abs_le.mp (h (x+1) (by positivity) (by linarith))
  have a₂ := abs_le.mp (h (x+1+1) (by positivity) (by linarith))
  have a₃ := abs_le.mp (h (x+1+1+1) (by positivity) r)
  apply abs_le.mpr
  constructor <;> linarith only [a₁,a₂,a₃]

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffSamples
section
/-! Recover every integer moment of the shifted time difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

def pitch (f : ℕ → ℕ) (n : ℕ) := spacingAt (f n)

lemma tick (f : ℕ → ℕ) (n j : ℕ) :
    (↑(atIndex (f n) j : ℕ):ℝ)*pitch f n = j := by
  have a : (↑(resolution (f n)*j:ℕ):ℝ)*spacingAt (f n) = j := by
    rw [Nat.cast_mul,mul_comm (resolution (f n):ℝ),mul_assoc,CircleCubes.scale,mul_one]
  rw [show atIndex (f n) j = resolution (f n)*j by
    exact a ▸ at_grid (f n) (resolution (f n)*j)]
  exact a

lemma vanishes : Tendsto (fun n => 4 * CircleCubes.error 1 n) atTop (𝓝 0) := by
  simpa only [mul_zero] using (error_zero zero_lt_one).const_mul 4

lemma Follows.samples (h : Follows p G f S) (b : Curvatures p G F) (j : ℕ) :
    Tendsto (fun n => CutSpectra.moment (S n) (atIndex (f n) j)) atTop (𝓝 (F (j+1))) := by
  have l : Tendsto (fun n => diff p G n j) atTop (𝓝 (F (j+1))) :=
    (b _ (Nat.succ_pos j)).congr fun n => (on_integer p G n j).symm
  apply l.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ vanishes
  filter_upwards [time_grows.eventually (eventually_ge_atTop ((j:ℝ)+1+1+1))] with n y
  rw [dist_comm,Real.dist_eq]
  exact h n j (by positivity) y

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffBound
section
/-! A uniform bound on the limiting integer curvatures controls all moving moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

lemma Follows.start (h : Follows p G f S) (b : Curvatures p G F) :
    ∀ᶠ n in atTop, CutSpectra.moment (S n) 0 ≤ F 1 + 1 := by
  have y := (h.samples b 0).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [y] with n v
  simpa only [atIndex,Nat.cast_zero,zero_div,Nat.floor_zero] using v.le

lemma Follows.limited (h : Follows p G f S) (b : Curvatures p G F)
    (g : ∀ j : ℕ, F (j+1) ≤ C) (l : (U : Filter ℕ) ≤ atTop) :
    Limited (U:Filter ℕ) (pitch f) S := by
  refine ⟨(F 1+1) + (C+1),fun J t e => ?_⟩
  obtain ⟨j,v⟩ := exists_nat_gt t
  have y := (h.samples b j).eventually (gt_mem_nhds ((g j).trans_lt (lt_add_one _)))
  filter_upwards [(h.start b).filter_mono l,y.filter_mono l,
    e.eventually (gt_mem_nhds v)] with n z w r
  have q : J n ≤ atIndex (f n) j := by
    have r' := r.le.trans (tick f n j).symm.le
    exact_mod_cast le_of_mul_le_mul_right r' (CircleCubes.step_pos (f n))
  exact (between (S n) q).trans (add_le_add z w.le)

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffWeak
section
/-! Every ultrafilter limit of the reweighted measures has the prescribed integer moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

lemma Follows.compact (h : Follows p G f S) (b : Curvatures p G F)
    (l : (U : Filter ℕ) ≤ atTop) :
    ∃ ν, Tendsto (Laws (pitch f) S) (U:Filter ℕ) (𝓝 ν) := by
  let B := (F 1+1).toNNReal
  have y : {ν : FiniteMeasure Heat | ν.mass ≤ B} ∈ U.map (Laws (pitch f) S) := by
    change ∀ᶠ i in (U : Filter ℕ), (Laws (pitch f) S i).mass ≤ B
    filter_upwards [(h.start b).filter_mono l] with i w
    rw [← original_mass (pitch f) S i,heat_zero] at w
    exact NNReal.coe_le_coe.mp (w.trans (Real.le_coe_toNNReal _))
  obtain ⟨ν,_,e⟩ := (isCompact_setOf_finiteMeasure_le_of_compactSpace Heat B).ultrafilter_le_nhds' _ y
  exact ⟨ν,e⟩

lemma Follows.powers (h : Follows p G f S) (b : Curvatures p G F)
    (g : ∀ j : ℕ, F (j+1) ≤ C) (l : (U : Filter ℕ) ≤ atTop)
    (w : Tendsto (Laws (pitch f) S) (U:Filter ℕ) (𝓝 ν)) :
    Determines (fun j => F (j+1)) ν := by
  intro j r
  have z : Tendsto (fun n => (atIndex (f n) j:ℝ)*pitch f n) (U:Filter ℕ) (𝓝 (j:ℝ)) := by
    simp only [tick]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ((h.samples b j).mono_left l)
    ((h.limited b g l).recover (fun _ => CircleCubes.step_pos _) w (Nat.cast_pos.mpr r) z)

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffMoves
section
/-! Recover the difference law at every strictly positive moving time on the growing continuum cubes. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

def Moving (p : Label) (G : Samples 2 → ℂ) (ν : FiniteMeasure Heat) :=
  ∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
    Tendsto (fun n => diff p G n (T n)) atTop (𝓝 (physical ν x))

lemma Follows.moves (h : Follows p G f S) (b : Curvatures p G F)
    (r : Tracks k p G 1 f) (g : ∀ j : ℕ, F (j+1) ≤ C)
    (e : Determines (fun j => F (j+1)) ν) :
    Moving p G ν := by
  intro x v T t
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U l
  obtain ⟨η,w⟩ := h.compact b l
  have y := h.powers b g l w
  have u : SamePowers ν η := fun j a => (e _ a).symm.trans (y _ a)
  have q := r.time (w:=id) (tendsto_id.mono_right l) v (t.mono_left l)
  simp only [id_eq,family,spacing_eq] at q
  have z := (h.limited b g l).recover (fun _ => CircleCubes.step_pos _) w v
    (J:=fun n => atIndex (f n) (T n)) q
  rw [u.unique v.le,← positive_time η v]
  apply z.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ (vanishes.mono_left l)
  filter_upwards [(t.eventually (lt_mem_nhds v)).filter_mono l,
    (t.eventually (gt_mem_nhds (lt_add_one x))).filter_mono l,
    (time_grows.eventually (eventually_ge_atTop (x+4))).filter_mono l] with n a c d
  rw [Real.dist_eq]
  exact h _ _ a.le (by linarith only [c,d])

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffConstruct
section
/-! Bounded limiting integer curvatures suffice for a full positive-time difference law. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

theorem build (a : RealizesPair k p G) (b : Curvatures p G F) (g : ∀ j : ℕ, F (j+1) ≤ C) :
    ∃ ν, Moving p G ν ∧ Determines (fun j => F (j+1)) ν := by
  obtain ⟨f,r⟩ := a.schedule 1
  choose S h using approximates r
  have c : Follows p G f S := h
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have l : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,w⟩ := c.compact b l
  have e := c.powers b g l w
  exact ⟨ν,c.moves b r g e,e⟩

lemma mass_bound (a : RealizesPair k p G) (b : Curvatures p G F) (d : Triple p G μ)
    (v : 0 < μ) (j : ℕ) : F (j+1) ≤ |F 1| := by
  have y := exp_lt_one_iff.mpr (neg_lt_zero.mpr v)
  have q := pow_le_one₀ (exp_pos _).le y.le (n:=j)
  exact (TimeDifferences.rate a b d j).trans
    ((mul_le_mul_of_nonneg_left (le_abs_self (F 1)) (by positivity)).trans
      (mul_le_of_le_one_left (abs_nonneg _) q))

lemma integer_eq (e : Determines (fun j => F (j+1)) ν) (n : ℕ) :
    physical ν (n+1) = F (n+1+1) := by
  have t := e _ (Nat.succ_pos n)
  rw [Nat.cast_succ,positive_time ν (by positivity)] at t
  exact t.symm

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffSupport
section
/-! The difference-sector measure has no invariant atom and no energy below the specified positive rate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

def Clean (ν : FiniteMeasure Heat) (μ : ℝ) :=
  (spectral ν : Measure ℝ) {0} = 0 ∧ (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0

lemma clean (v : 0 < μ) (h : ∀ n : ℕ, physical ν (n+1) ≤ exp (-(n:ℝ)*μ)*C) :
    Clean ν μ := by
  have w := spectral_laplace ν
  have q (n : ℕ) : physical ν (n+1) - (spectral ν : Measure ℝ).real {0} ≤
      exp (-(n:ℝ)*μ)*C := (sub_le_self _ measureReal_nonneg).trans (h n)
  constructor
  · apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    have z := ((exp_vanish v).comp tendsto_natCast_atTop_atTop).mul_const C
    rw [zero_mul] at z
    apply le_antisymm _ measureReal_nonneg
    apply ge_of_tendsto z
    filter_upwards with n
    have l := w.lower (by positivity : 0 ≤ (n:ℝ)+1) 0
    exact (sub_nonneg.mp ((mul_nonneg measureReal_nonneg (exp_pos _).le).trans l)).trans (h n)
  refine open_end fun α _ t => measure_mono_null Set.Ioo_subset_Ioc_self ?_
  exact Cutoff.Mixed.no_slice_const w q t

lemma support_of_rate (v : 0 < μ) (e : Determines (fun j => F (j+1)) ν)
    (r : ∀ j : ℕ, F (j+1) ≤ exp (-μ)^j * F 1) : Clean ν μ := by
  refine clean (C:=exp (-μ)*F 1) v fun n => ?_
  rw [integer_eq e]
  refine (r (n+1)).trans_eq ?_
  rw [pow_succ,← exp_nat_mul,mul_neg,neg_mul,mul_assoc]

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffInvariant
section
/-! In the difference sector the invariant projection vanishes on the entire cyclic space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

open TimeSector Cutoff.Words.Reconstruct
open scoped InnerProductSpace

lemma source_vanish (c : Clean ν μ) : P (source ν) = 0 := by
  have a : Tendsto (fun n : ℕ => (n:ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
  have b := (tendsto_P (source ν)).comp a
  have r : Tendsto (fun n : ℕ => ⟪source ν,orbit ν n⟫_ℂ) atTop
      (𝓝 ⟪source ν,P (source ν)⟫_ℂ) := tendsto_const_nhds.inner b
  have w := (spectral_laplace ν).vacuum
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr c.1] at w
  have t : Tendsto (fun n : ℕ => ⟪source ν,orbit ν n⟫_ℂ) atTop (𝓝 (0 : ℂ)) := by
    have y := (w.comp tendsto_natCast_atTop_atTop).ofReal
    rw [Complex.ofReal_zero] at y
    apply y.congr'
    filter_upwards [eventually_gt_atTop 0] with n q
    rw [TimeSector.response ν _ (by exact_mod_cast q),NNReal.coe_natCast]
    rfl
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [P_symmetric,P_P,tendsto_nhds_unique r t]

lemma no_fixed (c : Clean ν μ) (x : Space (model ν)) : P x = 0 := by
  refine cyclic (P := fun y => P y = 0)
    (isClosed_eq P.continuous continuous_const) (map_zero _)
    (fun f g a b => by rw [map_add,a,b,add_zero])
    (fun d f a => by rw [map_smul,a,smul_zero]) (fun i s => ?_) x
  rw [P_T,same_source,source_vanish c]

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffPalindrome
section
/-! Reweighting preserves midpoint symmetry, shifted by two probe widths. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

lemma whole_circle (k : ℤ) {P : SlowModes.Path n} (a : covers P h) :
    ∃ s : ListSpectrum, ∀ j ≤ 2*h, readings k P j = (CutSpectra.moment s j:ℂ) := by
  obtain ⟨r,u,w,e,t,b,v⟩ := a
  obtain ⟨s,m⟩ := clover_spectrum k P.labels e t b v
  refine ⟨powers s P.stride,fun j l => ?_⟩
  rw [powers_moment]
  exact m _ (by have := Nat.mul_le_mul_left P.stride l; rw [Nat.mul_left_comm] at this; omega)

lemma new_symmetry {s : ListSpectrum} {d : ℕ}
    (y : ∀ i j : ℕ, i+j = 2*h → CutSpectra.moment s i = CutSpectra.moment s j)
    (a : 2*d+1 ≤ h) :
    CutSpectra.moment (changed s d) (h-2*d-1) =
      CutSpectra.moment (changed s d) (h-2*d-1+2) := by
  let l := h-2*d-1
  rw [altered,altered]
  have b := y (l+d) (l+2+d+d+d) (by unfold l; omega)
  have c := y (l+d+d) (l+2+d+d) (by unfold l; omega)
  have e := y (l+d+d+d) (l+2+d) (by unfold l; omega)
  unfold l at *
  linarith only [b,c,e]

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffSlope
section
/-! Every time-slice word has decreasing second differences up to the shifted midpoint. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

def shifted (k : ℤ) (P : SlowModes.Path n) (d j : ℕ) : ℝ :=
  (readings k P (j+d)).re - 2 * (readings k P (j+d+d)).re +
    (readings k P (j+d+d+d)).re

theorem monotone {P : SlowModes.Path n} {d m : ℕ} (v : Centered P h) (a : covers P h)
    (k : ℤ) (g : 2*d+1 ≤ h) (l : j ≤ m) (t : m+2*d ≤ h) :
    shifted k P d m ≤ shifted k P d j := by
  obtain ⟨s,z⟩ := whole_circle k a
  have y (i j : ℕ) (e : i+j = 2*h) :
      CutSpectra.moment s i = CutSpectra.moment s j := by
    have p := palindrome v k e
    rw [z _ (by omega),z _ (by omega),Complex.ofReal_inj] at p
    exact p
  have w (i : ℕ) (r : i ≤ m) :
      shifted k P d i = CutSpectra.moment (changed s d) i := by
    rw [shifted,altered,z _ (by omega),z _ (by omega),z _ (by omega)]
    simp only [Complex.ofReal_re]
  rw [w m le_rfl,w j l]
  exact down _ (new_symmetry y g) l (by omega)

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffGrid
section
/-! The true clover second differences are decreasing on the integer window. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

lemma shifted_grid (k : ℤ) (p : Label) (n i j : ℕ) :
    shifted k (clover p n i) (resolution i) (resolution i*j) =
      curve (discrete k p n i) (j+1) := by
  have w (l : ℕ) : discrete k p n i l =
      (readings k (clover p n i) (resolution i*l)).re := by
    have t := unit_identity k p n l (fun _ => i)
    change (readings k (clover p n i) (Midpoint.width (family p (fun _ => i)) n * l)).re =
      discrete k p n i l at t
    rw [unit_count] at t
    exact t.symm
  rw [curve,w,w,w,shifted]
  rw [show j+1+2=j+1+1+1 by omega]
  simp only [Nat.mul_add,Nat.mul_one]

lemma grid_bound (k : ℤ) (p : Label) (i : ℕ) (u : j+1 ≤ n) :
    curve (discrete k p n i) (j+1) ≤ curve (discrete k p n i) 1 := by
  rw [← shifted_grid,← shifted_grid k p n i 0,Nat.mul_zero]
  have h := within_end (show j ≤ n by omega) (fun _ => i) p
  change Midpoint.width (family p (fun _ => i)) n * (j+2) ≤ span n i at h
  rw [unit_count] at h
  have t := subtract_three n i
  have r := res_pos i
  apply monotone (CircleCubes.centered _ _ _) (covers_less (fits p n i) (Nat.le_succ _)) _
    (by omega) (Nat.zero_le _)
  simpa only [Nat.mul_add,Nat.mul_comm 2] using h

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffAutomatic
section
/-! Integer curvature convergence alone suffices for the time-difference sector. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

lemma uniform (a : RealizesPair k p G) (b : Curvatures p G F) (j : ℕ) :
    F (j+1) ≤ F 1 := by
  apply le_of_tendsto_of_tendsto (b _ (Nat.succ_pos j)) (b _ one_pos)
  filter_upwards [eventually_ge_atTop (j+1)] with n t
  apply le_of_tendsto_of_tendsto (fixed_curve a t) (fixed_curve a (show 1 ≤ n by omega))
  exact .of_forall fun i => grid_bound _ _ _ t

theorem construct (a : RealizesPair k p G) (b : Curvatures p G F) :
    ∃ ν, Moving p G ν ∧ Determines (fun j => F (j+1)) ν :=
  build a b (uniform a b)

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffReverse
section
/-! Excluding zero and the open interval forces a late triple at precisely the stated rate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

lemma clean_bound (c : Clean ν μ) (j : ℕ) :
    physical ν (j+1) ≤ exp (-μ)^j * physical ν 1 := by
  have w := spectral_laplace ν
  have l := w.vacuum.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (g:=fun n => (n:ℝ)+1) (fun _ => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop)
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr c.1] at l
  have y := l.const_sub (physical ν (j+1))
  rw [sub_zero] at y
  rw [← exp_nat_mul,mul_neg,← neg_mul]
  apply le_of_tendsto y
  exact .of_forall fun i => w.samples c.2 j i

lemma necessary (b : Curvatures p G F) (e : Determines (fun j => F (j+1)) ν)
    (c : Clean ν μ) : Triple p G μ := by
  have r (j : ℕ) : ∀ᶠ n in atTop, j+1+1 ≤ n ∧
      curve (TimeDifferences.row p G n) (j+1+1) ≤ exp (-μ)^j * (physical ν 1+1) := by
    have q := (clean_bound c j).trans_lt (mul_lt_mul_of_pos_left (lt_add_one _) (pow_pos (exp_pos _) _))
    rw [integer_eq e] at q
    exact (eventually_ge_atTop _).and (((b _ (Nat.succ_pos _)).eventually
      (gt_mem_nhds q)).mono fun _ g => g.le)
  obtain ⟨N,y,z⟩ := select_slowly CircleCubes.step_pos scale_limit r
  refine ⟨fun n => N n+1+1,(physical ν 1+1)/exp (-μ)^2,
    tendsto_atTop_mono (fun i => by omega : ∀ i, N i ≤ N i+1+1) y,?_⟩
  filter_upwards [z] with n t
  refine ⟨t.1,t.2.trans_eq ?_⟩
  rw [pow_succ,pow_succ]
  field_simp
  ring

end YMCS.Marked.ClovDiff
end

end

-- ClovDiffResult
section
/-! A positive difference-sector construction with an exact test for vacuum-free decay. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.ClovDiff
open CutSpectra SlowModes ObservableGap TimeCluster IntegerTimes Midpoint CircleCubes
open Torus Torus.Rigid Cyclic Shell Shell.LocalPhase Refinement SiteRegularity
open Reversal Half LinkRP
open YMCS.Five.Exterior.Strip
open ThermalPair
open TimeDifferences
open scoped NNReal ENNReal


variable {i j r b h n : ℕ} {k : ℤ} {p : Label} {x y C μ : ℝ}
variable {N : Shape} {q : Mesh 1}

variable {G : Samples 2 → ℂ} {t : Interval n}

variable {f : ℕ → ℕ} {ν : FiniteMeasure Heat}

variable {ι : Type*} {H : Filter ι} {w : ι → ℕ} {T : ι → ℝ}

variable {F : ℕ → ℝ}
open Real

variable {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {a : ℕ → ℝ}

open TimeSector Cutoff.Words.Reconstruct
open scoped InnerProductSpace

lemma active (c : Clean ν μ) (e : Determines (fun j => F (j+1)) ν) :
    Excited (model ν) ↔ 0 < F 2 := by
  have h : physical ν 1 = F 2 := by simpa using integer_eq e 0
  rw [← h]
  constructor
  · rw [scalar_excited,(spectral_laplace ν).positive_iff zero_lt_one]
    exact fun w => (signal_nonneg (spectral_laplace ν) (by positivity)).trans_lt w
  intro v
  let s : ℝ≥0 := 1/2
  have q : ‖orbit ν s‖^2 = physical ν 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),orbit_inner _ _ _ (by unfold s; norm_num)]
    change physical ν ((s:ℝ)+s) = physical ν 1
    norm_num [s]
  exact ⟨_,no_fixed c (orbit ν s),lt_of_le_of_ne (norm_nonneg _) (fun a => by
    rw [← a,zero_pow (by decide : 2 ≠ 0)] at q
    exact v.ne q)⟩

theorem difference_sector (a : RealizesPair k p G) (b : Curvatures p G F) (v : 0 < μ) :
    ∃ ν, Moving p G ν ∧ Determines (fun j => F (j+1)) ν ∧
      (Clean ν μ ↔ Triple p G μ) ∧
      (Triple p G μ →
        (Excited (model ν) ↔ 0 < F 2) ∧
        ∀ s : ℝ≥0, ∀ x : Space (model ν), ‖Cutoff.Words.Reconstruct.T s x‖ ≤ exp (-(s:ℝ)*μ)*‖x‖) := by
  obtain ⟨ν,w,e⟩ := construct a b
  have h : Clean ν μ ↔ Triple p G μ :=
    ⟨necessary b e,fun t => support_of_rate v e (TimeDifferences.rate a b t)⟩
  refine ⟨ν,w,e,h,fun d => ⟨active (h.mpr d) e,fun s x => ?_⟩⟩
  exact gap_iff_ker.mp (scalar_gap.mpr (h.mpr d).2) s x (no_fixed (h.mpr d) x)

end YMCS.Marked.ClovDiff
end

end

-- OffsetYMUniform
section
/-! A late first difference also bounds every earlier curvature with a common constant. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

def loss (p : Label) (G : Samples 2 → ℂ) (n j : ℕ) := row p G n j - row p G n (j+1)

lemma next (p : Label) (G : Samples 2 → ℂ) (n j : ℕ) :
    loss p G n j - loss p G n (j+1) = curve (row p G n) j := by
  rw [loss,loss,curve]
  ring

lemma positive (a : RealizesPair k p G) (l : j ≤ n) : 0 ≤ loss p G n j := by
  rw [loss,sub_nonneg]
  exact a.decreasing (room (show j ≤ n+2 by omega)) (room (show j+1 ≤ n+2 by omega))
    (by exact_mod_cast (Nat.le_succ j))

lemma prior (a : RealizesPair k p G) (l : m ≤ n)
    (t : loss p G n m ≤ C * φ^m) (r : curve (row p G n) 1 ≤ B)
    (v : 0 < φ) (q : j+1 ≤ m) :
    curve (row p G n) (j+1) ≤ (B+φ*C) * φ^j := by
  have w := a.decreasing (room (show m+1 ≤ n+2 by omega))
    (room (show m+2 ≤ n+2 by omega)) (by exact_mod_cast (show m+1 ≤ m+2 by omega))
  have d : curve (row p G n) m / φ^m ≤ C := by
    apply (div_le_iff₀ (by positivity)).mpr
    change row p G n (m+2) ≤ row p G n (m+1) at w
    rw [curve]
    rw [loss] at t
    linarith only [w,t]
  refine (fixed_compare a v q l).trans ((add_le_add
    (mul_le_mul_of_nonneg_left r (pow_nonneg v.le j))
    (mul_le_mul_of_nonneg_left d (pow_nonneg v.le (j+1)))).trans_eq ?_)
  rw [pow_succ]
  ring

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMSum
section
/-! Telescoping through the terminal reading preserves the full rate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

lemma integrate (r : φ < 1)
    (h : ∀ i : ℕ, i+1 ≤ m → curve (row p G n) (i+1) ≤ B * φ^i)
    (l : j+1 ≤ m) :
    loss p G n (j+1) ≤ loss p G n m + B/(1-φ) * (φ^j - φ^(m-1)) := by
  induction l with
  | refl => simp
  | @step m le ih =>
    have w := ih (fun i y => h i (y.trans (Nat.le_succ _)))
    have y := h (m-1) (by omega)
    rw [Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le j)) le),← next] at y
    have e : B/(1-φ)*(φ^j - φ^(m+1-1)) =
        B/(1-φ)*(φ^j - φ^(m-1)) + B*φ^(m-1) := by
      rw [Nat.add_sub_cancel,show φ^m = φ^(m-1)*φ by
        rw [← pow_succ,Nat.sub_add_cancel (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le j)) le)]]
      have u := sub_pos.mpr r
      field_simp
      ring
    rw [e]
    linarith only [w,y]

lemma controlled (a : RealizesPair k p G) (l : m ≤ n)
    (t : loss p G n m ≤ C * φ^m) (z : curve (row p G n) 1 ≤ B)
    (v : 0 < φ) (r : φ < 1) (q : j+1 ≤ m) :
    loss p G n (j+1) ≤ (|C| + |(B+φ*C)/(1-φ)|) * φ^j := by
  have top : loss p G n m ≤ |C| * φ^j :=
    t.trans (mul_le_mul (le_abs_self _) (pow_le_pow_of_le_one v.le r.le (by omega : j ≤ m))
      (pow_nonneg v.le m) (abs_nonneg _))
  rw [add_mul]
  refine (integrate r (fun i u => prior a l t z v u) q).trans (add_le_add top ?_)
  exact mul_le_mul (le_abs_self _) (sub_le_self _ (by positivity))
    (sub_nonneg.mpr (pow_le_pow_of_le_one v.le r.le (by omega : j ≤ m-1))) (abs_nonneg _)

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMBound
section
/-! A single pair yields an exponential bound on an expanding interval of first differences. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

def Envelope (p : Label) (G : Samples 2 → ℂ) (μ C : ℝ) :=
  ∀ j : ℕ, ∀ᶠ n in atTop, 0 ≤ loss p G n (j+1) ∧ loss p G n (j+1) ≤ C * exp (-μ)^j

theorem uniform (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Drop p G μ) (v : 0 < μ) : ∃ C, Envelope p G μ C := by
  obtain ⟨M,C,l,h⟩ := d
  refine ⟨|C| + |(F 1+1+exp (-μ)*C)/(1-exp (-μ))|,fun j => ?_⟩
  filter_upwards [l.eventually (eventually_ge_atTop (j+1)),h,
    (b 1 one_pos).eventually (gt_mem_nhds (lt_add_one _))] with n y z w
  have t : loss p G n (M n) ≤ C * exp (-μ)^(M n) := by
    rw [loss,row,row,Nat.cast_add,Nat.cast_one]
    exact z.2
  exact ⟨positive a (y.trans z.1),controlled a z.1 t w.le (exp_pos _)
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr v)) y⟩

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMCompare
section
/-! Differences of two fixed unit drops are determined by a finite sum of curvatures. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

lemma relative (b : Curvatures p G F) (t : j ≤ m) :
    ∃ z, Tendsto (fun n => loss p G n (j+1) - loss p G n (m+1)) atTop (𝓝 z) := by
  induction t with
  | refl => simp only [sub_self]; exact ⟨0,tendsto_const_nhds⟩
  | @step u _ ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z + F (u+1),(h.add (b _ (Nat.succ_pos u))).congr fun n => ?_⟩
    rw [← next]
    ring

theorem recovery (b : Curvatures p G F) (e : Envelope p G μ C) (v : 0 < μ) (j : ℕ) :
    ∃ z, Tendsto (fun n => loss p G n (j+1)) atTop (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε q
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr v))).const_mul C
  rw [mul_zero] at h
  obtain ⟨m,u,y⟩ := ((eventually_ge_atTop j).and
    (h.eventually (gt_mem_nhds (by positivity : 0 < ε/4)))).exists
  obtain ⟨z,g⟩ := relative b u
  refine ⟨Set.Ioo (z-ε/2) (z+ε/2),?_,?_⟩
  · change ∀ᶠ n in atTop, loss p G n (j+1) ∈ Set.Ioo _ _
    filter_upwards [e m,Metric.tendsto_nhds.mp g (ε/4) (by positivity)] with n r s
    rw [Real.dist_eq,abs_lt] at s
    constructor <;> linarith only [y,r,s]
  intro x a y b
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMAnchor
section
/-! One absolute reading restores every integer covariance after difference convergence. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}

def Anchored (p : Label) (G : Samples 2 → ℂ) :=
  ∃ z, Tendsto (fun n => row p G n 1) atTop (𝓝 z)

theorem recovered (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Drop p G μ) (v : 0 < μ) :
    ∃ D : ℕ → ℝ, ∃ C : ℝ, ∀ j : ℕ,
      Tendsto (fun n => loss p G n (j+1)) atTop (𝓝 (D j)) ∧
      0 ≤ D j ∧ D j ≤ C * exp (-μ)^j := by
  obtain ⟨C,w⟩ := uniform a b d v
  choose D l using recovery b w v
  exact ⟨D,C,fun j => ⟨l j,ge_of_tendsto (l j) ((w j).mono fun _ t => t.1),
    le_of_tendsto (l j) ((w j).mono fun _ t => t.2)⟩⟩

theorem absolute (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Drop p G μ) (v : 0 < μ) (z : Anchored p G) :
    ∃ L, CircleCubes.Values p G L := by
  obtain ⟨D,C,w⟩ := recovered a b d v
  have h (j : ℕ) : ∃ x, Tendsto (fun n => row p G n (j+1)) atTop (𝓝 x) := by
    induction j with
    | zero => exact z
    | succ j ih =>
      obtain ⟨x,q⟩ := ih
      refine ⟨x-D j,(q.sub (w j).1).congr fun n => ?_⟩
      rw [loss,sub_sub_cancel]
  choose L r using h
  refine ⟨fun j => L (j-1),fun j u => ?_⟩
  have t := r (j-1)
  rwa [Nat.sub_add_cancel u] at t

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMShift
section
/-! An exact shift of one physical unit suffices to control the mass of the new lists. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

def offset (s : ListSpectrum) (d : ℕ) : ListSpectrum where
  size := s.size
  mode := s.mode
  positive := s.positive
  weight := fun i => s.weight i * s.mode i ^ d
  charge := fun i => mul_nonneg (s.charge i) (pow_nonneg (s.positive i) _)

lemma offset_value (s : ListSpectrum) (d j : ℕ) :
    CutSpectra.moment (offset s d) j = CutSpectra.moment s (j+d) := by
  simp only [CutSpectra.moment,offset,pow_add]
  exact sum_congr rfl fun i _ => by ring

def read (p : Label) (G : Samples 2 → ℂ) (n : ℕ) (x : ℝ) :=
  (covariance p G n (x+1)).re

def Shifts (p : Label) (G : Samples 2 → ℂ) (f : ℕ → ℕ) (S : ℕ → ListSpectrum) :=
  ∀ n x, 0 ≤ x → x+1 ≤ duration n →
    |CutSpectra.moment (S n) (atIndex (f n) x) - read p G n x| ≤ CircleCubes.error 1 n

lemma shifted (a : Tracks k p G 1 f) : ∃ S, Shifts p G f S := by
  choose s e using fun n => path_measurement k (fits p n (f n))
  refine ⟨fun n => offset (s n) (resolution (f n)),fun n x l r => ?_⟩
  have g : x+1 ∈ Set.Icc 0 (duration n) := ⟨by positivity,r⟩
  have y := a.real_error g
  rw [CircleCubes.lattice,e n _ ((atIndex_le (f n) (⟨x+1,g⟩ : Interval n)).trans
    (Nat.le_succ _)),Complex.ofReal_re] at y
  rw [offset_value,← plus_one _ l]
  exact y

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMTest
section
/-! The anchored mesh has bounded moving moments. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

lemma Shifts.samples (h : Shifts p G f S) (b : CircleCubes.Values p G F) (j : ℕ) :
    Tendsto (fun n => CutSpectra.moment (S n) (atIndex (f n) j)) atTop (𝓝 (F (j+1))) := by
  have l : Tendsto (fun n => read p G n j) atTop (𝓝 (F (j+1))) :=
    (b _ (Nat.succ_pos j)).congr fun n => by rw [read,Nat.cast_succ]
  apply l.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ (error_zero zero_lt_one)
  filter_upwards [time_grows.eventually (eventually_ge_atTop ((j:ℝ)+1))] with n y
  rw [dist_comm,Real.dist_eq]
  exact h n j (by positivity) y

lemma Shifts.start (h : Shifts p G f S) (b : CircleCubes.Values p G F) :
    ∀ᶠ n in atTop, CutSpectra.moment (S n) 0 ≤ F 1 + 1 := by
  have y := (h.samples b 0).eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [y] with n v
  simpa only [atIndex,Nat.cast_zero,zero_div,Nat.floor_zero] using v.le

lemma Shifts.limited (h : Shifts p G f S) (b : CircleCubes.Values p G F)
    (g : ∀ j : ℕ, F (j+1) ≤ C) (l : (U : Filter ℕ) ≤ atTop) :
    Limited (U:Filter ℕ) (pitch f) S := by
  refine ⟨(F 1+1) + (C+1),fun J t e => ?_⟩
  obtain ⟨j,v⟩ := exists_nat_gt t
  have y := (h.samples b j).eventually (gt_mem_nhds ((g j).trans_lt (lt_add_one _)))
  filter_upwards [(h.start b).filter_mono l,y.filter_mono l,
    e.eventually (gt_mem_nhds v)] with n z w r
  have q : J n ≤ atIndex (f n) j := by
    have r' := r.le.trans (tick f n j).symm.le
    exact_mod_cast le_of_mul_le_mul_right r' (CircleCubes.step_pos (f n))
  exact (between (S n) q).trans (add_le_add z w.le)

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMLaw
section
/-! Every positive-time cluster law is determined by the anchored readings. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

lemma Shifts.compact (h : Shifts p G f S) (b : CircleCubes.Values p G F)
    (l : (U : Filter ℕ) ≤ atTop) :
    ∃ ν, Tendsto (Laws (pitch f) S) (U:Filter ℕ) (𝓝 ν) := by
  let B := (F 1+1).toNNReal
  have y : {ν : FiniteMeasure Heat | ν.mass ≤ B} ∈ U.map (Laws (pitch f) S) := by
    change ∀ᶠ i in (U : Filter ℕ), (Laws (pitch f) S i).mass ≤ B
    filter_upwards [(h.start b).filter_mono l] with i w
    rw [← original_mass (pitch f) S i,heat_zero] at w
    exact NNReal.coe_le_coe.mp (w.trans (Real.le_coe_toNNReal _))
  obtain ⟨ν,_,e⟩ := (isCompact_setOf_finiteMeasure_le_of_compactSpace Heat B).ultrafilter_le_nhds' _ y
  exact ⟨ν,e⟩

lemma Shifts.powers (h : Shifts p G f S) (b : CircleCubes.Values p G F)
    (g : ∀ j : ℕ, F (j+1) ≤ C) (l : (U : Filter ℕ) ≤ atTop)
    (w : Tendsto (Laws (pitch f) S) (U:Filter ℕ) (𝓝 ν)) :
    Determines (fun j => F (j+1)) ν := by
  intro j r
  have z : Tendsto (fun n => (atIndex (f n) j:ℝ)*pitch f n) (U:Filter ℕ) (𝓝 (j:ℝ)) := by
    simp only [tick]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique ((h.samples b j).mono_left l)
    ((h.limited b g l).recover (fun _ => CircleCubes.step_pos _) w (Nat.cast_pos.mpr r) z)

def Beyond (p : Label) (G : Samples 2 → ℂ) (ν : FiniteMeasure Heat) :=
  ∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
    Tendsto (fun n => read p G n (T n)) atTop (𝓝 (physical ν x))

lemma Shifts.moves (h : Shifts p G f S) (b : CircleCubes.Values p G F)
    (r : Tracks k p G 1 f) (g : ∀ j : ℕ, F (j+1) ≤ C)
    (e : Determines (fun j => F (j+1)) ν) :
    Beyond p G ν := by
  intro x v T t
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro U l
  obtain ⟨η,w⟩ := h.compact b l
  have y := h.powers b g l w
  have u : SamePowers ν η := fun j a => (e _ a).symm.trans (y _ a)
  have q := r.time (w:=id) (tendsto_id.mono_right l) v (t.mono_left l)
  simp only [id_eq,family,spacing_eq] at q
  have z := (h.limited b g l).recover (fun _ => CircleCubes.step_pos _) w v
    (J:=fun n => atIndex (f n) (T n)) q
  rw [u.unique v.le,← positive_time η v]
  apply z.congr_dist
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ ((error_zero zero_lt_one).mono_left l)
  filter_upwards [(t.eventually (lt_mem_nhds v)).filter_mono l,
    (t.eventually (gt_mem_nhds (lt_add_one x))).filter_mono l,
    (time_grows.eventually (eventually_ge_atTop (x+4))).filter_mono l] with n a c d
  rw [Real.dist_eq]
  exact h _ _ a.le (by linarith only [c,d])

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMLong
section
/-! Obtain the full moving law beyond the anchor without any separate initial estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

lemma bounded (a : RealizesPair k p G) (b : CircleCubes.Values p G F) (j : ℕ) :
    F (j+1) ≤ F 1 := by
  apply le_of_tendsto_of_tendsto (b _ (Nat.succ_pos j)) (b _ one_pos)
  filter_upwards [eventually_ge_atTop (j+1)] with n h
  exact a.decreasing (room (show 1 ≤ n+2 by omega)) (room (show j+1 ≤ n+2 by omega))
    (by exact_mod_cast (show 1 ≤ j+1 by omega))

theorem beyond (a : RealizesPair k p G) (b : CircleCubes.Values p G F) :
    ∃ ν, Beyond p G ν ∧ Determines (fun j => F (j+1)) ν := by
  obtain ⟨f,r⟩ := a.schedule 1
  obtain ⟨S,c⟩ := shifted r
  let V := Ultrafilter.of (atTop : Filter ℕ)
  have l : (V : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨ν,w⟩ := c.compact b l
  have e := c.powers b (bounded a b) l w
  exact ⟨ν,c.moves b r (bounded a b) e,e⟩

lemma step_bound (b : CircleCubes.Values p G F) (w : Envelope p G μ C)
    (e : Determines (fun j => F (j+1)) ν) (j : ℕ) :
    physical ν (j+1) - physical ν (((j+1:ℕ):ℝ)+1) ≤ (C*exp (-μ)) * exp (-μ)^j := by
  rw [ClovDiff.integer_eq e,ClovDiff.integer_eq e,show C*exp (-μ)*exp (-μ)^j =
    C*exp (-μ)^(j+1) by rw [pow_succ]; ring]
  exact le_of_tendsto ((b _ (Nat.succ_pos (j+1))).sub (b _ (Nat.succ_pos (j+1+1))))
    ((w (j+1)).mono fun _ h => h.2)

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMGap
section
/-! A geometric bound on unit drops excludes the entire open low-energy interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

lemma series {Y : ℕ → ℝ} (v : φ < 1) (h : ∀ n, Y n - Y (n+1) ≤ C*φ^n)
    (u : j ≤ m) : Y j - Y m ≤ C/(1-φ) * (φ^j-φ^m) := by
  induction u with
  | refl => simp
  | @step m _ ih =>
    have w : C/(1-φ)*(φ^j - φ^(m+1)) = C/(1-φ)*(φ^j - φ^m) + C*φ^m := by
      have g := sub_pos.mpr v
      rw [pow_succ]
      field_simp
      ring
    rw [w]
    linarith only [h m,ih]

theorem exclusion (v : 0 < μ)
    (h : ∀ j : ℕ, physical ν (j+1) - physical ν (((j+1:ℕ):ℝ)+1) ≤ C * exp (-μ)^j) :
    (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 := by
  have w := spectral_laplace ν
  have t := exp_lt_one_iff.mpr (neg_lt_zero.mpr v)
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le t
  have l := w.vacuum.comp (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ))
    (g:=fun n => (n:ℝ)+1) (fun _ => le_add_of_nonneg_right one_pos.le) tendsto_natCast_atTop_atTop)
  have q (j : ℕ) : physical ν (j+1) - (spectral ν : Measure ℝ).real {0} ≤
      exp (-(j:ℝ)*μ) * (C/(1-exp (-μ))) := by
    have r := (z.const_sub (exp (-μ)^j)).const_mul (C/(1-exp (-μ)))
    rw [sub_zero,mul_comm _ (exp (-μ)^j)] at r
    rw [neg_mul,← mul_neg,exp_nat_mul]
    apply le_of_tendsto_of_tendsto (l.const_sub _) r
    filter_upwards [eventually_ge_atTop j] with m e
    exact series (Y:=fun n : ℕ => physical ν (n+1)) t h e
  exact Midpoint.open_end fun α _ r =>
    measure_mono_null Set.Ioo_subset_Ioc_self (Cutoff.Mixed.no_slice_const w q r)

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMSignal
section
/-! A strictly positive limiting curvature detects a nonconstant undifferenced covariance. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

lemma complex_limit (a : RealizesPair k p G) (w : Beyond p G ν)
    (x : ℝ) (u : 0 < x) (T : ℕ → ℝ) (l : Tendsto T atTop (𝓝 x)) :
    Tendsto (fun n => covariance p G n (T n+1)) atTop (𝓝 (physical ν x : ℂ)) := by
  apply (w x u T l).ofReal.congr'
  filter_upwards [eventually_inside (w:=id) tendsto_id (show 0 < x+1 by positivity)
    (l.add_const 1)] with n r
  exact (a.positive r).2

lemma signal (a : RealizesPair k p G) (b : Curvatures p G F) {L : ℕ → ℝ}
    (l : CircleCubes.Values p G L) (e : Determines (fun j => L (j+1)) ν)
    (r : 0 < F 2) : 0 < (spectral ν : Measure ℝ) (Set.Ioi 0) := by
  have q : F 2 = L 2 - 2*L 3 + L 4 := by
    apply tendsto_nhds_unique (b 2 (by decide))
    exact ((l 2 (by decide)).sub ((l 3 (by decide)).const_mul 2)).add (l 4 (by decide))
  have y : L 4 ≤ L 3 := by
    apply le_of_tendsto_of_tendsto (l 4 (by decide)) (l 3 (by decide))
    filter_upwards [eventually_ge_atTop 4] with n v
    exact a.decreasing (room (show 3 ≤ n+2 by omega)) (room (show 4 ≤ n+2 by omega))
      (by norm_num)
  rw [(spectral_laplace ν).positive_iff zero_lt_one,mul_one]
  have m : physical ν 1 = L 2 := by simpa using ClovDiff.integer_eq e 0
  have h : physical ν 2 = L 3 := by simpa [one_add_one_eq_two] using ClovDiff.integer_eq e 1
  rw [m,h]
  linarith only [r,y,q]

end YMCS.Marked.OffsetYM
end

end

-- OffsetYMResult
section
/-! Restore the signed covariance beyond one anchor and reconstruct the gapped cyclic space. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.OffsetYM
open ThermalPair TimeDifferences CircleCubes ObservableGap Torus


variable {p : Label} {G : Samples 2 → ℂ} {k : ℤ} {F : ℕ → ℝ}
variable {n j m : ℕ} {μ φ C B : ℝ} {M : ℕ → ℕ}
open MeasureTheory CutSpectra SlowModes TimeCluster IntegerTimes
open YMCS.Five.Exterior.Strip
open scoped NNReal ENNReal
open ClovDiff (pitch tick plus_one)
variable {f : ℕ → ℕ} {S : ℕ → ListSpectrum} {U : Ultrafilter ℕ} {ν : FiniteMeasure Heat}

theorem one_anchor (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Drop p G μ) (v : 0 < μ) (z : Anchored p G) :
    ∃ ν : FiniteMeasure Heat,
      (∀ x : ℝ, 0 < x → ∀ T : ℕ → ℝ, Tendsto T atTop (𝓝 x) →
        Tendsto (fun n => covariance p G n (T n+1)) atTop (𝓝 (physical ν x : ℂ))) ∧
      (spectral ν : Measure ℝ) (Set.Ioo 0 μ) = 0 ∧
      Cutoff.Words.Reconstruct.Gap (TimeSector.model ν) μ ∧
      (0 < F 2 → Cutoff.Words.Reconstruct.Excited (TimeSector.model ν)) := by
  obtain ⟨L,l⟩ := absolute a b d v z
  obtain ⟨ν,w,e⟩ := beyond a l
  obtain ⟨C,t⟩ := uniform a b d v
  have g := exclusion v (step_bound l t e)
  exact ⟨ν,complex_limit a w,g,TimeSector.scalar_gap.mpr g,fun r =>
    TimeSector.scalar_excited.mpr (signal a b l e r)⟩

theorem with_initial_bound (a : RealizesPair k p G) (b : Curvatures p G F)
    (d : Drop p G μ) (v : 0 < μ) (z : Anchored p G) (u : InitialBound p G) :
    Gapped p G μ :=
  (continuum_criterion a u v).mpr ⟨absolute a b d v z,d⟩

end YMCS.Marked.OffsetYM
end

end
