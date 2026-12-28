import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projection equations and bounds for low-degree fibres

The outer polynomial variable is the deformation parameter v in the norm calculation,
and the division variable y in the remainder calculation. The other variables stay in
the coefficient ring. All degree and coefficient estimates here are finite inequalities.
-/

noncomputable section
open Polynomial
open scoped Classical

namespace Proofs.Shared.SH_G3

section Projection
variable {R A σ : Type*} [CommRing R] [CommRing A]

/-- Substitute Y = y + vz, leaving the outer variable v free. -/
def along (f : R →+* A) (y z : A) : R[X][X] →+* A[X] :=
  eval₂RingHom ((eval₂RingHom C (C y + X * C z)).comp (mapRingHom f)) X

@[simp] theorem along_C (f : R →+* A) (y z : A) (P : R[X]) :
    along f y z (C P) = (P.map f).comp (C y + X * C z) := by
  simp only [along, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, coe_mapRingHom, comp]

@[simp] theorem along_X (f : R →+* A) (y z : A) : along f y z X = X := by
  simp [along]

theorem along_zero (f : R →+* A) (y z : A) (T : R[X][X]) :
    (along f y z T).eval 0 = (T.eval 0).eval₂ f y := by
  conv_lhs => rw [← divX_mul_X_add T]
  simp [eval_comp, eval_map, coeff_zero_eq_eval_zero]

/-- Negative v-derivative at the origin, over the entire coefficient ring. -/
def projectionG (T : R[X]) : R := -T.derivative.eval 0

theorem projectionG_eq (T : R[X]) : projectionG T = -T.coeff 1 := by
  simp [projectionG, ← coeff_zero_eq_eval_zero, coeff_derivative]

/-- The chain rule in A[v]. In particular no inverse of the rank or of F' is used. -/
theorem projection_norm_derivative_identity [Algebra R A] (F : R[X]) (T : R[X][X])
    (y z : A) (hF : T.eval 0 = F) (hT : along (algebraMap R A) y z T = 0) :
    F.derivative.eval₂ (algebraMap R A) y * z =
      -(T.derivative.eval 0).eval₂ (algebraMap R A) y := by
  have h := congrArg (fun p : A[X] => p.derivative.eval 0) hT
  rw [← divX_mul_X_add T, map_add, map_mul, along_X, along_C] at h
  simp only [derivative_add, derivative_mul, derivative_X, derivative_comp, derivative_C,
    eval_add, eval_mul, eval_X, eval_C, eval_comp, mul_zero, zero_add,
    add_zero, mul_one, one_mul, along_zero, derivative_map, eval_map] at h
  rw [← coeff_zero_eq_eval_zero, coeff_divX, coeff_zero_eq_eval_zero T, hF] at h
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simpa only [Nat.cast_zero, zero_add, mul_one, mul_comm z, eq_neg_iff_add_eq_zero,
    add_comm, map_zero, eval_zero, zero_mul, add_zero] using h

/-- Full total degree, including v. The other variables may include both x and Y. -/
theorem projectionG_totalDegree (T : Polynomial (MvPolynomial σ R)) :
    (projectionG T).totalDegree ≤
      ((MvPolynomial.optionEquivLeft R σ).symm T).totalDegree := by
  rw [projectionG_eq, MvPolynomial.totalDegree_neg]
  simpa using MvPolynomial.totalDegree_coeff_optionEquivLeft_le R σ
    ((MvPolynomial.optionEquivLeft R σ).symm T) 1

theorem projectionG_totalDegree_le (T : Polynomial (MvPolynomial σ R)) {e : ℕ}
    (h : ((MvPolynomial.optionEquivLeft R σ).symm T).totalDegree ≤ e) :
    (projectionG T).totalDegree ≤ e :=
  (projectionG_totalDegree T).trans h

/-- The sharper version needed when only x,Y are charged, coefficient by coefficient. -/
theorem projectionG_degree_of_coeff (T : Polynomial (MvPolynomial σ R)) {e : ℕ}
    (h : ∀ i, (T.coeff i).totalDegree ≤ e) : (projectionG T).totalDegree ≤ e := by
  rw [projectionG_eq, MvPolynomial.totalDegree_neg]
  exact h 1

variable {ι : Type*} [Fintype ι]

/-- Conjugate product over a splitting ring. The index may in particular be Fin e. -/
def splitNorm (y z : ι → R) : R[X][X] :=
  ∏ j, (C (X - C (y j)) - X * C (C (z j)))

theorem splitNorm_zero (y z : ι → R) :
    (splitNorm y z).eval 0 = ∏ j, (X - C (y j)) := by
  simp [splitNorm, eval_prod]

theorem splitNorm_root (y z : ι → R) (j : ι) :
    along (RingHom.id R) (y j) (z j) (splitNorm y z) = 0 := by
  rw [splitNorm, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [sub_eq_add_neg, add_assoc]

theorem splitNorm_bounds [Nontrivial R] (y z : ι → R) :
    (splitNorm y z).natDegree ≤ Fintype.card ι ∧
    ((splitNorm y z).eval 0).Monic ∧
    ((splitNorm y z).eval 0).natDegree = Fintype.card ι := by
  rw [splitNorm_zero]
  refine ⟨?_, monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (y i)), ?_⟩
  · refine (natDegree_prod_le _ _).trans ?_
    apply le_trans (b := ∑ _i : ι, 1) _ (by simp)
    refine Finset.sum_le_sum fun i _ => (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (natDegree_mul_le.trans (by simp))
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (y i))]
    simp

theorem splitNorm_derivative (y z : ι → R) (j : ι) :
    (∏ i, (X - C (y i))).derivative.eval (y j) * z j =
      (projectionG (splitNorm y z)).eval (y j) := by
  simpa [projectionG] using
    projection_norm_derivative_identity _ _ (y j) (z j) (splitNorm_zero y z)
      (splitNorm_root y z j)

end Projection

/-- At every scalar pair the conjugate product specializes to the field norm.
The polynomial identities above hold before specialization, even over finite fields. -/
theorem splitNorm_eval_eq_norm {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAlgClosed E] (y z : L) (u v : K) :
    ((splitNorm (fun j : L →ₐ[K] E => j y) (fun j => j z)).eval
      (C (algebraMap K E v))).eval (algebraMap K E u) =
    algebraMap K E (Algebra.norm K (algebraMap K L u - y - algebraMap K L v * z)) := by
  rw [Algebra.norm_eq_prod_embeddings K E]
  simp [splitNorm, eval_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [mul_comm]

section ProjectionDegrees
variable {R S σ ι : Type*} [CommRing R] [CommRing S]

theorem projectionG_map (f : R →+* S) (T : R[X]) :
    projectionG (T.map f) = f (projectionG T) := by
  simp only [projectionG_eq, coeff_map, map_neg]

/-- Flatten the inner variable Y while retaining v as the polynomial variable. -/
def inY (T : R[X][X]) : Polynomial (MvPolynomial Unit R) :=
  T.map (eval₂RingHom MvPolynomial.C (MvPolynomial.X ()))

/-- Each factor in the split product is affine in Y,v. This gives the true
two-variable total degree bound, also when evaluation at some roots coincides. -/
theorem splitNorm_totalDegree [Fintype ι] [Nontrivial R] (y z : ι → R) :
    ((MvPolynomial.optionEquivLeft R Unit).symm (inY (splitNorm y z))).totalDegree ≤
      Fintype.card ι := by
  simp only [inY, splitNorm, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, coe_eval₂RingHom, eval₂_X, eval₂_C,
    map_prod, map_sub, map_mul, MvPolynomial.optionEquivLeft_symm_X,
    MvPolynomial.optionEquivLeft_symm_C_C, MvPolynomial.optionEquivLeft_symm_C_X]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  apply le_trans (b := ∑ _i : ι, 1) _ (by simp)
  refine Finset.sum_le_sum fun i _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem splitNorm_G_degree [Fintype ι] [Nontrivial R] (y z : ι → R) :
    (eval₂RingHom MvPolynomial.C (MvPolynomial.X ()) (projectionG (splitNorm y z)) :
      MvPolynomial Unit R).totalDegree ≤ Fintype.card ι := by
  rw [← projectionG_map]
  exact projectionG_totalDegree_le _ (splitNorm_totalDegree y z)

end ProjectionDegrees

theorem separable_norm_degrees {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra K E] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAlgClosed E] (y z : L) :
    let T := splitNorm (fun j : L →ₐ[K] E => j y) (fun j => j z)
    T.natDegree ≤ Module.finrank K L ∧ (T.eval 0).Monic ∧
      (T.eval 0).natDegree = Module.finrank K L ∧
      ((MvPolynomial.optionEquivLeft E Unit).symm (inY T)).totalDegree ≤ Module.finrank K L := by
  dsimp only
  rw [← AlgHom.card K L E]
  obtain ⟨hv, hm, hd⟩ := splitNorm_bounds (fun j : L →ₐ[K] E => j y) (fun j => j z)
  exact ⟨hv, hm, hd, splitNorm_totalDegree _ _⟩

section Interpolation
variable {K σ : Type*} [Field K]

/-- Interpolate in v one x,Y-monomial at a time. A monomial of degree above e
has zero coefficient at all the samples, hence its coefficient polynomial is zero. -/
theorem coefficient_degree_by_interpolation (T : Polynomial (MvPolynomial σ K))
    (s : Finset K) {e : ℕ} (hn : T.natDegree < s.card)
    (hs : ∀ t ∈ s, (T.eval (MvPolynomial.C t)).totalDegree ≤ e) (i : ℕ) :
    (T.coeff i).totalDegree ≤ e := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro b hb
  by_contra! h
  let p : K[X] := ∑ j ∈ Finset.range (T.natDegree + 1),
    monomial j ((T.coeff j).coeff b)
  have hp (j : ℕ) : p.coeff j = (T.coeff j).coeff b := by
    by_cases hj : j ≤ T.natDegree
    · simp [p, finsetSum_coeff, coeff_monomial, Nat.lt_succ_of_le hj]
    · simp [p, finsetSum_coeff, coeff_monomial,
        coeff_eq_zero_of_natDegree_lt (Nat.not_le.mp hj), hj]
  have hd : p.natDegree ≤ T.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    simp [hp, coeff_eq_zero_of_natDegree_lt hj]
  have hz : p = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s ?_ (hd.trans_lt hn)
    intro t ht
    have hzero : (T.eval (MvPolynomial.C t)).coeff b = 0 :=
      MvPolynomial.coeff_eq_zero_of_totalDegree_lt ((hs t ht).trans_lt h)
    rw [← hzero, eval_eq_sum_range' (Nat.lt_succ_of_le hd), eval_eq_sum_range,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp, ← map_pow, mul_comm (T.coeff j), MvPolynomial.coeff_C_mul, mul_comm]
  apply MvPolynomial.mem_support_iff.mp hb
  rw [← hp, hz, coeff_zero]

/-- Use the same T for interpolation and formal differentiation. Here `none` is Y
and σ indexes x. This is the x,Y-degree bound used in both projection lemmas. -/
theorem projection_from_samples {A : Type*} [CommRing A] [Algebra (MvPolynomial σ K) A]
    (T : Polynomial (MvPolynomial (Option σ) K)) (s : Finset K) {e : ℕ}
    (hn : T.natDegree < s.card) (hs : ∀ t ∈ s, (T.eval (MvPolynomial.C t)).totalDegree ≤ e)
    (y z : A)
    (ht : along (algebraMap (MvPolynomial σ K) A) y z
      (T.map (MvPolynomial.optionEquivLeft K σ).toRingEquiv.toRingHom) = 0) :
    (projectionG T).totalDegree ≤ e ∧
    (MvPolynomial.optionEquivLeft K σ (T.eval 0)).derivative.eval₂
        (algebraMap (MvPolynomial σ K) A) y * z =
      (MvPolynomial.optionEquivLeft K σ (projectionG T)).eval₂
        (algebraMap (MvPolynomial σ K) A) y := by
  refine ⟨projectionG_degree_of_coeff T (coefficient_degree_by_interpolation T s hn hs), ?_⟩
  let f := (MvPolynomial.optionEquivLeft K σ).toRingEquiv.toRingHom
  have he : (T.map f).eval 0 = MvPolynomial.optionEquivLeft K σ (T.eval 0) :=
    eval_zero_map f T
  have h := projection_norm_derivative_identity _ _ y z he ht
  change _ = (f (projectionG T)).eval₂ _ _
  rw [← projectionG_map, projectionG, eval₂_neg]
  exact h

end Interpolation

section Division

/-- Sum of the absolute values of *all* integral coefficients. -/
def l1Norm {σ : Type*} (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ p.support, (p.coeff a).natAbs

/-- Sum over the y-coefficients, with their own coefficient norm. -/
def polyL1 {R : Type*} [CommRing R] (w : R → ℕ) (p : R[X]) : ℕ :=
  ∑ i ∈ p.support, w (p.coeff i)

private lemma sum_support_bound {ι : Type*} (f : ι → ℕ) (s t : Finset ι)
    (hz : ∀ i, i ∉ t → f i = 0) : ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
  calc
    _ ≤ ∑ i ∈ t ∪ s, f i := Finset.sum_le_sum_of_subset Finset.subset_union_right
    _ = _ := (Finset.sum_subset Finset.subset_union_left (fun i _ hi => hz i hi)).symm

private lemma sum_triangle {R ι : Type*} [AddCommGroup R] (w : R → ℕ)
    (hz : w 0 = 0) (hs : ∀ a b, w (a - b) ≤ w a + w b)
    (s : Finset ι) (f : ι → R) : w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | @insert i s hi ih =>
    have hn (x : R) : w (-x) ≤ w x := by simpa [hz] using hs 0 x
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← sub_neg_eq_add]
    exact (hs _ _).trans (Nat.add_le_add_left ((hn _).trans ih) _)

variable {σ : Type*}

@[simp] theorem l1Norm_zero : l1Norm (0 : MvPolynomial σ ℤ) = 0 := by simp [l1Norm]

theorem l1Norm_sub (p q : MvPolynomial σ ℤ) : l1Norm (p - q) ≤ l1Norm p + l1Norm q := by
  have aux (a : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) :
      ∑ i ∈ s, (a.coeff i).natAbs ≤ l1Norm a := by
    apply sum_support_bound
    intro i hi
    simp [not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr hi)]
  refine le_trans ?_ (Nat.add_le_add (aux p (p-q).support) (aux q (p-q).support))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [MvPolynomial.coeff_sub]
  omega

@[simp] theorem l1Norm_monomial (d : σ →₀ ℕ) (a : ℤ) :
    l1Norm (MvPolynomial.monomial d a) = a.natAbs := by
  by_cases h : a = 0
  · simp [h]
  · simp [l1Norm, MvPolynomial.support_monomial, h]

theorem l1Norm_mul (p q : MvPolynomial σ ℤ) :
    l1Norm (p * q) ≤ l1Norm p * l1Norm q := by
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
  refine (sum_triangle l1Norm l1Norm_zero l1Norm_sub _ _).trans ?_
  unfold l1Norm at *
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (sum_triangle l1Norm l1Norm_zero l1Norm_sub _ _).trans ?_
  exact Finset.sum_le_sum fun j _ => by
    rw [MvPolynomial.monomial_mul_monomial, l1Norm_monomial, Int.natAbs_mul]

/-- The two filtrations used by monic division. The zero functions allow either
estimate to be used alone over a general coefficient ring. -/
structure CoeffBounds (R : Type*) [CommRing R] where
  deg : R → ℕ
  deg_zero : deg 0 = 0
  deg_sub : ∀ a b, deg (a - b) ≤ max (deg a) (deg b)
  deg_mul : ∀ a b, deg (a * b) ≤ deg a + deg b
  size : R → ℕ
  size_zero : size 0 = 0
  size_sub : ∀ a b, size (a - b) ≤ size a + size b
  size_mul : ∀ a b, size (a * b) ≤ size a * size b

def integralBounds (σ : Type*) : CoeffBounds (MvPolynomial σ ℤ) where
  deg := MvPolynomial.totalDegree
  deg_zero := MvPolynomial.totalDegree_zero
  deg_sub := MvPolynomial.totalDegree_sub
  deg_mul := MvPolynomial.totalDegree_mul
  size := l1Norm
  size_zero := l1Norm_zero
  size_sub := l1Norm_sub
  size_mul := l1Norm_mul

variable {R : Type*} [CommRing R] (w : CoeffBounds R)

theorem polyL1_coeff (p : R[X]) (i : ℕ) : w.size (p.coeff i) ≤ polyL1 w.size p := by
  by_cases h : p.coeff i = 0
  · simp [h, w.size_zero]
  exact Finset.single_le_sum (f := fun j => w.size (p.coeff j))
    (fun _ _ => Nat.zero_le _) (mem_support_iff.mpr h)

theorem polyL1_sub (p q : R[X]) :
    polyL1 w.size (p - q) ≤ polyL1 w.size p + polyL1 w.size q := by
  have aux (a : R[X]) (s : Finset ℕ) : ∑ i ∈ s, w.size (a.coeff i) ≤ polyL1 w.size a := by
    apply sum_support_bound
    intro i hi
    rw [not_ne_iff.mp (mt mem_support_iff.mpr hi), w.size_zero]
  refine le_trans ?_ (Nat.add_le_add (aux p (p-q).support) (aux q (p-q).support))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by rw [coeff_sub]; exact w.size_sub _ _

theorem polyL1_shift (p : R[X]) (c : R) (k : ℕ) :
    polyL1 w.size (p * (C c * X ^ k)) ≤ polyL1 w.size p * w.size c := by
  have hz : polyL1 w.size 0 = 0 := by simp [polyL1]
  have hm (n : ℕ) (a : R) : polyL1 w.size (monomial n a) = w.size a := by
    by_cases ha : a = 0
    · simp [ha, hz, w.size_zero]
    · simp [polyL1, support_monomial n ha]
  conv_lhs => rw [p.as_sum_support, C_mul_X_pow_eq_monomial, Finset.sum_mul]
  refine (sum_triangle _ hz (polyL1_sub w) _ _).trans ?_
  rw [show polyL1 w.size p = ∑ i ∈ p.support, w.size (p.coeff i) from rfl, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by rw [monomial_mul_monomial, hm]; exact w.size_mul _ _

/-- The degree and norm cost of deleting one leading term. -/
private theorem step_bounds (p F : R[X]) {b d : ℕ}
    (hp : ∀ i, w.deg (p.coeff i) ≤ b) (hF : ∀ i, w.deg (F.coeff i) ≤ d) (k : ℕ) :
    let q := p - F * (C p.leadingCoeff * X ^ k)
    (∀ i, w.deg (q.coeff i) ≤ b + d) ∧
      polyL1 w.size q ≤ polyL1 w.size p * (1 + polyL1 w.size F) := by
  constructor
  · intro i
    rw [coeff_sub, ← mul_assoc, coeff_mul_X_pow']
    refine (w.deg_sub _ _).trans (max_le ((hp i).trans (Nat.le_add_right ..)) ?_)
    split
    · rw [coeff_mul_C, add_comm b]
      exact (w.deg_mul _ _).trans (Nat.add_le_add (hF _) (hp _))
    · simp [w.deg_zero]
  · refine (polyL1_sub w _ _).trans ?_
    rw [mul_add, mul_one, mul_comm (polyL1 w.size p) (polyL1 w.size F)]
    exact Nat.add_le_add_left ((polyL1_shift w _ _ _).trans
      (Nat.mul_le_mul_left _ (polyL1_coeff w p p.natDegree))) _

private theorem division_steps [Nontrivial R] (F : R[X]) (hF : F.Monic)
    (he : 0 < F.natDegree) {d : ℕ} (hdeg : ∀ i, w.deg (F.coeff i) ≤ d)
    (n : ℕ) (p : R[X]) {b : ℕ} (hp : ∀ i, w.deg (p.coeff i) ≤ b)
    (hn : p.natDegree < F.natDegree + n) :
    (∀ i, w.deg ((p %ₘ F).coeff i) ≤ b + n * d) ∧
    polyL1 w.size (p %ₘ F) ≤ polyL1 w.size p * (1 + polyL1 w.size F) ^ n := by
  induction n generalizing p b with
  | zero =>
    rw [(modByMonic_eq_self_iff hF).mpr (degree_lt_degree (by omega))]
    simpa using hp
  | succ n ih =>
    by_cases h : p.natDegree < F.natDegree
    · rw [(modByMonic_eq_self_iff hF).mpr (degree_lt_degree h)]
      exact ⟨fun i => (hp i).trans (Nat.le_add_right ..),
        Nat.le_mul_of_pos_right _ (by positivity)⟩
    have hne : p ≠ 0 := by intro hz; simp [hz, he] at h
    have hle : F.degree ≤ p.degree := by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hne]
      exact_mod_cast le_of_not_gt h
    let k := p.natDegree - F.natDegree
    let q := p - F * (C p.leadingCoeff * X ^ k)
    have hlt : q.degree < p.degree := div_wf_lemma ⟨hle, hne⟩ hF
    have hq : q.natDegree < F.natDegree + n := by
      by_cases hz : q = 0
      · rw [hz, natDegree_zero]; omega
      have := natDegree_lt_natDegree hz hlt
      omega
    have hm : q %ₘ F = p %ₘ F := by
      unfold q
      rw [sub_modByMonic, (modByMonic_eq_zero_iff_dvd hF).mpr (dvd_mul_right _ _), sub_zero]
    obtain ⟨hqd, hqs⟩ := step_bounds w p F hp hdeg k
    obtain ⟨hd, hs⟩ := ih q hqd hq
    rw [← hm]
    constructor
    · intro i
      rw [Nat.succ_mul]
      exact (hd i).trans (by omega)
    · exact hs.trans ((Nat.mul_le_mul_right _ hqs).trans_eq (by rw [mul_assoc, ← pow_succ']))

/-- Monic division with simultaneous uniform coefficient-degree and integral norm bounds.
The exponent uses truncated subtraction after adding one, so it is zero for D < e. -/
theorem monic_y_division_degree_and_norm_bound (F B : R[X]) {e D b d : ℕ}
    (hF : F.Monic) (he : F.natDegree = e) (hepos : 1 ≤ e) (hB : B.natDegree ≤ D)
    (hdF : ∀ i, w.deg (F.coeff i) ≤ d) (hdB : ∀ i, w.deg (B.coeff i) ≤ b) :
    B = (B /ₘ F) * F + B %ₘ F ∧ (B %ₘ F).natDegree < e ∧
    (∀ i, w.deg ((B %ₘ F).coeff i) ≤ b + (D + 1 - e) * d) ∧
    polyL1 w.size (B %ₘ F) ≤ polyL1 w.size B * (1 + polyL1 w.size F) ^ (D + 1 - e) := by
  have : Nontrivial R := by
    cases subsingleton_or_nontrivial R with
    | inl h => simp [Subsingleton.elim F 0] at he; omega
    | inr h => exact h
  have h₁ : F ≠ 1 := by intro h; rw [h, natDegree_one] at he; omega
  refine ⟨?_, (natDegree_modByMonic_lt B hF h₁).trans_eq he,
    division_steps w F hF (by omega) hdF _ B hdB (by omega)⟩
  rw [mul_comm, add_comm, modByMonic_add_div]

/-- The concrete bound for the integral parameter equations, including every coordinate
among the indeterminates when taking the coefficient sum. -/
theorem integral_remainder_bounds (F B : Polynomial (MvPolynomial σ ℤ)) {e D b d : ℕ}
    (hF : F.Monic) (he : F.natDegree = e) (hepos : 1 ≤ e) (hB : B.natDegree ≤ D)
    (hdF : ∀ i, (F.coeff i).totalDegree ≤ d) (hdB : ∀ i, (B.coeff i).totalDegree ≤ b) :
    (∀ i, ((B %ₘ F).coeff i).totalDegree ≤ b + (D + 1 - e) * d) ∧
    polyL1 l1Norm (B %ₘ F) ≤ polyL1 l1Norm B * (1 + polyL1 l1Norm F) ^ (D + 1 - e) :=
  (monic_y_division_degree_and_norm_bound (integralBounds σ) F B hF he hepos hB hdF hdB).2.2

/-- Paper H, after clearing denominators in the Hᵢ and family equations. -/
theorem parameter_remainder_degree (F B : Polynomial (MvPolynomial σ R)) {d A : ℕ}
    (hF : F.Monic) (he : F.natDegree = d) (hd : 1 ≤ d)
    (hB : B.natDegree ≤ max (d^2) (A*d))
    (hdF : ∀ i, (F.coeff i).totalDegree ≤ 1)
    (hdB : ∀ i, (B.coeff i).totalDegree ≤ max (d+1) (3*A)) (i : ℕ) :
    ((B %ₘ F).coeff i).totalDegree ≤ (A + d + 2)^2 := by
  let v : CoeffBounds (MvPolynomial σ R) :=
    ⟨MvPolynomial.totalDegree, MvPolynomial.totalDegree_zero, MvPolynomial.totalDegree_sub,
      MvPolynomial.totalDegree_mul, fun _ => 0, rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩
  refine ((monic_y_division_degree_and_norm_bound v F B hF he hd hB hdF hdB).2.2.1 i).trans ?_
  have ha : max (d+1) (3*A) ≤ d + 1 + 3*A := by omega
  have hb : max (d^2) (A*d) + 1 - d ≤ d^2 + A*d + 1 := by omega
  rw [mul_one]
  exact (Nat.add_le_add ha hb).trans (by nlinarith)

/-- The sum of absolute coefficients for a univariate integral polynomial. -/
def integerBounds : CoeffBounds ℤ where
  deg := fun _ => 0
  deg_zero := rfl
  deg_sub := fun _ _ => le_rfl
  deg_mul := fun _ _ => le_rfl
  size := Int.natAbs
  size_zero := rfl
  size_sub := by intros; omega
  size_mul := fun a b => (Int.natAbs_mul a b).le

/-- The norm bound does not need input parameter degrees. -/
theorem remainder_l1_le (F B : R[X]) {e D : ℕ}
    (hF : F.Monic) (he : F.natDegree = e) (hepos : 1 ≤ e) (hB : B.natDegree ≤ D) :
    polyL1 w.size (B %ₘ F) ≤ polyL1 w.size B * (1 + polyL1 w.size F) ^ (D + 1 - e) := by
  let v : CoeffBounds R :=
    ⟨fun _ => 0, rfl, fun _ _ => le_rfl, fun _ _ => le_rfl,
      w.size, w.size_zero, w.size_sub, w.size_mul⟩
  exact (monic_y_division_degree_and_norm_bound v F B hF he hepos hB
    (d := 0) (b := 0) (fun _ => le_rfl) (fun _ => le_rfl)).2.2.2

/-- Paper I's logarithmic estimate with explicit constants. The hypotheses give
the pre-division bounds. Adding one makes the height well-defined also for zero. -/
theorem log_remainder_bound (F B : R[X]) {e c : ℕ}
    (hF : F.Monic) (he : F.natDegree = e) (hepos : 1 ≤ e)
    (hB : B.natDegree ≤ c * e^2)
    (hsF : 1 + polyL1 w.size F ≤ (2*e)^c)
    (hsB : 1 + polyL1 w.size B ≤ (2*e)^(c*e)) :
    Real.log (1 + (polyL1 w.size (B %ₘ F) : ℝ)) ≤
      ((c : ℝ) + c*c) * (e : ℝ)^2 * Real.log (2*e) := by
  let n := c * e^2 + 1 - e
  have hn : n ≤ c * e^2 := by unfold n; omega
  have hpow : c*e + c*n ≤ (c+c*c)*e^2 := by
    have he2 : e ≤ e^2 := by nlinarith
    rw [add_mul, mul_assoc c c]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ he2) (Nat.mul_le_mul_left _ hn)
  have h : 1 + polyL1 w.size (B %ₘ F) ≤ (2*e)^((c+c*c)*e^2) := by
    calc
      _ ≤ (1 + polyL1 w.size B) * (1 + polyL1 w.size F)^n := by
        rw [add_mul, one_mul]
        exact Nat.add_le_add (Nat.succ_le_of_lt (by positivity))
          (remainder_l1_le w F B hF he hepos hB)
      _ ≤ (2*e)^(c*e) * ((2*e)^c)^n :=
        Nat.mul_le_mul hsB (Nat.pow_le_pow_left hsF _)
      _ ≤ _ := by
        rw [← pow_mul, ← pow_add]
        exact Nat.pow_le_pow_right (by omega) hpow
  have hr : 1 + (polyL1 w.size (B %ₘ F) : ℝ) ≤ (2*(e : ℝ))^((c+c*c)*e^2) := by
    exact_mod_cast h
  have hl := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hl
  push_cast at hl
  exact hl

end Division

section Parameters

/-- F, the Gᵢ, and the Hᵢ, respectively. -/
abbrev FormLabel (r : ℕ) := Option (Fin r ⊕ Fin r)

/-- Monomials of degree d on k+2 homogeneous coordinates. The exponent of the
homogenizing coordinate supplies the slack for an affine degree at most d. -/
abbrev FormSlot (k d : ℕ) := Sym (Fin (k + 2)) d

/-- Coordinates on the ambient affine parameter space, before imposing equations. -/
abbrev ParamIndex (m N k r d : ℕ) :=
  (Fin m ⊕ (Fin (N+1) × Fin (N+1))) ⊕ (FormLabel r × FormSlot k d)

def paramCount (m N k r d : ℕ) := Fintype.card (ParamIndex m N k r d)

theorem paramCount_eq (m N k r d : ℕ) :
    paramCount m N k r d =
      m + (N + 1)^2 + (2*r + 1) * Nat.choose (d + k + 1) (k + 1) := by
  have h : (k + 2 + d - 1).choose d = (d+k+1).choose (k+1) := by
    rw [show k + 2 + d - 1 = d + k + 1 by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
  simp only [paramCount, ParamIndex, FormLabel, FormSlot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_option, Sym.card_sym_eq_choose, h]
  ring

def paramConstant (m N k r : ℕ) := m + (N+1)^2 + (2*r+1) * (k+1)^(k+1)

theorem paramCount_le (m N k r d : ℕ) :
    paramCount m N k r d ≤ paramConstant m N k r * (d+1)^(k+1) := by
  have h : Nat.choose (d+k+1) (k+1) ≤ (k+1)^(k+1) * (d+1)^(k+1) := by
    rw [← mul_pow]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by nlinarith) _)
  rw [paramCount_eq, paramConstant, add_mul (m + (N+1)^2), mul_assoc (2*r+1)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ h)

variable {K : Type*} [CommRing K] {m N k r d : ℕ}

def formExponent (s : FormSlot k d) : Fin (k+2) →₀ ℕ :=
  (Sym.equivNatSum _ d s).val

theorem formExponent_degree (s : FormSlot k d) : (formExponent s).degree = d :=
  (Sym.equivNatSum _ d s).property

/-- Read a homogeneous projection equation from its parameter coordinates. -/
def projectionForm (a : ParamIndex m N k r d → K) (j : FormLabel r) :
    MvPolynomial (Fin (k+2)) K :=
  ∑ s : FormSlot k d, MvPolynomial.monomial (formExponent s) (a (.inr (j,s)))

theorem projectionForm_homogeneous (a : ParamIndex m N k r d → K) (j : FormLabel r) :
    (projectionForm a j).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ =>
    MvPolynomial.isHomogeneous_monomial _ (formExponent_degree s)

/-- Every list of forms occurs, with independently prescribed base and matrix entries. -/
theorem projectionForm_surjective
    (u : Fin m ⊕ (Fin (N+1) × Fin (N+1)) → K)
    (P : FormLabel r → MvPolynomial (Fin (k+2)) K)
    (h : ∀ j, (P j).IsHomogeneous d) :
    ∃ a : ParamIndex m N k r d → K, (∀ i, a (.inl i) = u i) ∧ ∀ j, projectionForm a j = P j := by
  refine ⟨Sum.elim u (fun js => (P js.1).coeff (formExponent js.2)), fun _ => rfl, ?_⟩
  intro j
  ext b
  rw [projectionForm, MvPolynomial.coeff_sum]
  by_cases hb : b.degree = d
  · let s : FormSlot k d := (Sym.equivNatSum _ d).symm ⟨b, hb⟩
    have hs : formExponent s = b := by simp [formExponent, s]
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · simp [hs]
    · intro t _ hts
      have ht : formExponent t ≠ b := by
        intro ht
        exact hts ((Sym.equivNatSum _ d).injective (Subtype.ext (ht.trans hs.symm)))
      simp [ht]
  · rw [(h j).coeff_eq_zero hb]
    exact Finset.sum_eq_zero fun t _ => by
      have ht : formExponent t ≠ b := fun htb => hb (htb ▸ formExponent_degree t)
      simp [ht]

/-- At the center all terms except the pure last-variable power vanish.
The distinguished variable is index 0 of the homogeneous form. -/
theorem homogeneous_center_eval (F : MvPolynomial (Fin (k+2)) K)
    (hF : F.IsHomogeneous d) (hm : (MvPolynomial.finSuccEquiv K (k+1) F).coeff d = 1)
    (y : K) : MvPolynomial.eval (Fin.cons y (0 : Fin (k+1) → K)) F = y^d := by
  have hdeg : (MvPolynomial.finSuccEquiv K (k+1) F).natDegree ≤ d := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans hF.totalDegree_le
  have aux : ∀ i ∈ Finset.range d,
      MvPolynomial.constantCoeff ((MvPolynomial.finSuccEquiv K (k+1) F).coeff i) = 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    apply (hF.finSuccEquiv_coeff_isHomogeneous i (d - i) (by omega)).coeff_eq_zero
    rw [map_zero]
    omega
  rw [MvPolynomial.eval_eq_eval_mv_eval',
    eval_eq_sum_range' (n := d+1) (Nat.lt_succ_of_le (natDegree_map_le.trans hdeg)),
    Finset.sum_range_succ]
  have hz : ∀ i ∈ Finset.range d,
      ((MvPolynomial.finSuccEquiv K (k+1) F).map (MvPolynomial.eval 0)).coeff i * y^i = 0 := by
    intro i hi
    rw [coeff_map, MvPolynomial.eval_zero, aux i hi, zero_mul]
  rw [Finset.sum_eq_zero hz, zero_add, coeff_map, hm, map_one, one_mul]

theorem homog_center_miss [IsReduced K] (F : MvPolynomial (Fin (k+2)) K)
    (H : Fin r → MvPolynomial (Fin (k+2)) K)
    (hF : F.IsHomogeneous d) (hm : (MvPolynomial.finSuccEquiv K (k+1) F).coeff d = 1)
    (hH : ∀ i, (H i).IsHomogeneous d)
    (hM : ∀ i, (MvPolynomial.finSuccEquiv K (k+1) (H i)).coeff d = 1)
    (x : Fin (k+1) → K) (y : K) (z : Fin r → K)
    (hy : MvPolynomial.eval (Fin.cons y x) F = 0)
    (hz : ∀ i, MvPolynomial.eval (Fin.cons (z i) x) (H i) = 0)
    (hx : ∀ i, x i = 0) : y = 0 ∧ ∀ i, z i = 0 := by
  have hx' : x = 0 := funext hx
  subst x
  exact ⟨IsReduced.eq_zero _ ⟨d, (homogeneous_center_eval F hF hm y).symm.trans hy⟩,
    fun i => IsReduced.eq_zero _ ⟨d,
      (homogeneous_center_eval (H i) (hH i) (hM i) (z i)).symm.trans (hz i)⟩⟩

/-- In particular no nonzero representative in the common zero locus lies in the
center. This applies to any closure contained in that locus. -/
theorem param_count_and_homog_center_miss [IsReduced K] (m N : ℕ)
    (F : MvPolynomial (Fin (k+2)) K) (H : Fin r → MvPolynomial (Fin (k+2)) K)
    (hF : F.IsHomogeneous d) (hm : (MvPolynomial.finSuccEquiv K (k+1) F).coeff d = 1)
    (hH : ∀ i, (H i).IsHomogeneous d)
    (hM : ∀ i, (MvPolynomial.finSuccEquiv K (k+1) (H i)).coeff d = 1)
    (x : Fin (k+1) → K) (y : K) (z : Fin r → K)
    (hy : MvPolynomial.eval (Fin.cons y x) F = 0)
    (hz : ∀ i, MvPolynomial.eval (Fin.cons (z i) x) (H i) = 0) :
    paramCount m N k r d = m + (N + 1)^2 + (2*r+1) * Nat.choose (d+k+1) (k+1) ∧
    paramCount m N k r d ≤ paramConstant m N k r * (d+1)^(k+1) ∧
    ((∀ i, x i = 0) → y = 0 ∧ ∀ i, z i = 0) :=
  ⟨paramCount_eq .., paramCount_le .., homog_center_miss F H hF hm hH hM x y z hy hz⟩

end Parameters


section Graph

variable {K ι β : Type*} [Field K] {m N k r d : ℕ}

/-- Coefficient variables x₀,...,xₖ. Taking x₀ = 1 gives the first affine chart. -/
abbrev BasePoly (k : ℕ) (K : Type*) [Field K] := MvPolynomial (Fin (k+1)) K

abbrev ChartPoly (k : ℕ) (K : Type*) [Field K] := Polynomial (BasePoly k K)

def chartForm (a : ParamIndex m N k r d → K) (j : FormLabel r) : ChartPoly k K :=
  MvPolynomial.finSuccEquiv K (k+1) (projectionForm a j)

theorem chartForm_monic (a : ParamIndex m N k r d → K) (j : FormLabel r)
    (h : (chartForm a j).coeff d = 1) :
    (chartForm a j).Monic ∧ (chartForm a j).natDegree = d := by
  have hd : (chartForm a j).natDegree = d := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [h]; exact one_ne_zero))
    rw [chartForm, MvPolynomial.natDegree_finSuccEquiv]
    exact (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      (projectionForm_homogeneous a j).totalDegree_le
  exact ⟨show (chartForm a j).coeff (chartForm a j).natDegree = 1 by rw [hd, h], hd⟩

def basePoint (a : ParamIndex m N k r d → K) (i : Fin m) := a (.inl (.inl i))

def frame (a : ParamIndex m N k r d → K) : Matrix (Fin (N+1)) (Fin (N+1)) K :=
  fun i j => a (.inl (.inr (i,j)))

/-- Coordinates of (D x, D y, G) with D = F_y. -/
def clearedVector (a : ParamIndex m N k r d → K) :
    Fin (k+1) ⊕ Option (Fin r) → ChartPoly k K
  | .inl i => (chartForm a none).derivative * C (MvPolynomial.X i)
  | .inr none => (chartForm a none).derivative * X
  | .inr (some i) => chartForm a (some (.inl i))

def clearedH (a : ParamIndex m N k r d → K) (i : Fin r) : Fin (k+2) → ChartPoly k K :=
  Fin.cons (clearedVector a (.inr (some i))) (fun j => clearedVector a (.inl j))

/-- The coordinate ordering records N = k + 1 + r. -/
abbrev OrderingOfCoords (N k r : ℕ) := Fin (N+1) ≃ (Fin (k+1) ⊕ Option (Fin r))

def clearedFamily (a : ParamIndex m N k r d → K) (ord : OrderingOfCoords N k r)
    (i : Fin (N+1)) : ChartPoly k K :=
  ∑ j, C (MvPolynomial.C (frame a i j)) * clearedVector a (ord j)

def clearAt (V : ι → ChartPoly k K) (P : MvPolynomial ι K) : ChartPoly k K :=
  MvPolynomial.eval₂ (C.comp MvPolynomial.C) V P

/-- Geometric points of the projection parameter locus, with base S and the
homogeneous family equations supplied by the presentation. Over an algebraically
closed field the irreducibility test is geometric. All remainders are identities
in the x,y polynomial ring, before evaluating at any point. -/
structure InProjectionLocus (S : Set (Fin m → K))
    (family : (Fin m → K) → β → MvPolynomial (Fin (N+1)) K)
    (ord : OrderingOfCoords N k r) (a : ParamIndex m N k r d → K) : Prop where
  base : basePoint a ∈ S
  invertible : IsUnit (frame a).det
  monicF : (chartForm a none).coeff d = 1
  monicH : ∀ i, (chartForm a (some (.inr i))).coeff d = 1
  irreducible : Irreducible (projectionForm a none)
  separableChart : (chartForm a none).derivative ≠ 0
  remH : ∀ i, clearAt (clearedH a i) (projectionForm a (some (.inr i))) %ₘ
    chartForm a none = 0
  remFamily : ∀ b, clearAt (clearedFamily a ord) (family (basePoint a) b) %ₘ
    chartForm a none = 0

def P_d (d : ℕ) (S : Set (Fin m → K))
    (family : (Fin m → K) → β → MvPolynomial (Fin (N+1)) K)
    (ord : OrderingOfCoords N k r) : Set (ParamIndex m N k r d → K) :=
  {a | InProjectionLocus S family ord a}

private theorem eval_scaled {P : MvPolynomial ι K} {n : ℕ} (hp : P.IsHomogeneous n)
    (c : K) (v : ι → K) :
    MvPolynomial.eval (fun i => c * v i) P = c^n * MvPolynomial.eval v P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hd : b.degree = n := by
    by_contra h
    exact MvPolynomial.mem_support_iff.mp hb (hp.coeff_eq_zero h)
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finsupp.degree_apply, hd]
  ring

/-- Vanishing of a cleared remainder implies the original equation along the graph. -/
theorem eval_of_cleared_remainder (F : ChartPoly k K) (V : ι → ChartPoly k K)
    (P : MvPolynomial ι K) {n : ℕ} (hp : P.IsHomogeneous n)
    (hrem : clearAt V P %ₘ F = 0) (x : Fin (k+1) → K) (y : K)
    (hf : F.eval₂ (MvPolynomial.eval x) y = 0)
    (D : K) (hD : D ≠ 0) (v : ι → K)
    (hV : ∀ i, (V i).eval₂ (MvPolynomial.eval x) y = D * v i) :
    MvPolynomial.eval v P = 0 := by
  let φ := eval₂RingHom (MvPolynomial.eval x) y
  have hz : φ (clearAt V P) = 0 := by
    rw [show φ (clearAt V P) = φ (clearAt V P %ₘ F) from
      (eval₂_modByMonic_eq_self_of_root hf).symm, hrem, map_zero]
  have hφ : φ.comp (C.comp MvPolynomial.C) = RingHom.id K := by
    apply RingHom.ext
    intro t
    simp [φ]
  have hv : φ ∘ V = fun i => D * v i := funext hV
  rw [clearAt, MvPolynomial.eval₂_comp_left, hφ, hv,
    MvPolynomial.eval₂_id, eval_scaled hp] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hD)

def graphVector (x : Fin (k+1) → K) (y : K) (z : Fin r → K) :
    Fin (k+1) ⊕ Option (Fin r) → K
  | .inl i => x i
  | .inr none => y
  | .inr (some i) => z i

/-- The graph zᵢ = Gᵢ/F_y satisfies all Hᵢ and all family equations in the
original projective coordinates M(x,y,z). -/
theorem projection_graph {S : Set (Fin m → K)}
    {family : (Fin m → K) → β → MvPolynomial (Fin (N+1)) K}
    {ord : OrderingOfCoords N k r} {a : ParamIndex m N k r d → K}
    (ha : a ∈ P_d d S family ord)
    (hh : ∀ b, ∃ n, (family (basePoint a) b).IsHomogeneous n)
    (x : Fin (k+1) → K) (y : K)
    (hf : (chartForm a none).eval₂ (MvPolynomial.eval x) y = 0)
    (hD : (chartForm a none).derivative.eval₂ (MvPolynomial.eval x) y ≠ 0) :
    let D := (chartForm a none).derivative.eval₂ (MvPolynomial.eval x) y
    let z := fun i => (chartForm a (some (.inl i))).eval₂ (MvPolynomial.eval x) y / D
    (∀ i, MvPolynomial.eval (Fin.cons (z i) x) (projectionForm a (some (.inr i))) = 0) ∧
    ∀ b, MvPolynomial.eval ((frame a).mulVec (graphVector x y z ∘ ord))
      (family (basePoint a) b) = 0 := by
  change InProjectionLocus S family ord a at ha
  intro D z
  have hv (j) : (clearedVector a j).eval₂ (MvPolynomial.eval x) y = D * graphVector x y z j := by
    rcases j with i | (_ | i)
    · simp [clearedVector, graphVector, eval₂_mul, D]
    · simp [clearedVector, graphVector, eval₂_mul, D]
    · exact (mul_div_cancel₀ _ hD).symm
  constructor
  · intro i
    refine eval_of_cleared_remainder _ _ _ (projectionForm_homogeneous _ _)
      (ha.remH i) x y hf D hD _ ?_
    intro j
    cases j using Fin.cases with
    | zero => simpa only [clearedH, Fin.cons_zero, graphVector] using hv (.inr (some i))
    | succ j => simpa only [clearedH, Fin.cons_succ, graphVector] using hv (.inl j)
  · intro b
    obtain ⟨n, hn⟩ := hh b
    refine eval_of_cleared_remainder _ _ _ hn (ha.remFamily b) x y hf D hD _ ?_
    intro i
    rw [clearedFamily, eval₂_finsetSum, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval₂_mul, eval₂_C, MvPolynomial.eval_C, hv, Function.comp_apply]
    ring

/-- The common homogeneous equations already exclude the entire projection
center, so any projective closure on which they vanish does too. -/
theorem P_d_center_miss {S : Set (Fin m → K)}
    {family : (Fin m → K) → β → MvPolynomial (Fin (N+1)) K}
    {ord : OrderingOfCoords N k r} {a : ParamIndex m N k r d → K}
    (ha : a ∈ P_d d S family ord) (x : Fin (k+1) → K) (y : K) (z : Fin r → K)
    (hf : MvPolynomial.eval (Fin.cons y x) (projectionForm a none) = 0)
    (hh : ∀ i, MvPolynomial.eval (Fin.cons (z i) x) (projectionForm a (some (.inr i))) = 0)
    (hne : ¬(x = 0 ∧ y = 0 ∧ z = 0)) : x ≠ 0 := by
  change InProjectionLocus S family ord a at ha
  intro hx
  obtain ⟨hy, hz⟩ := homog_center_miss (projectionForm a none)
    (fun i => projectionForm a (some (.inr i))) (projectionForm_homogeneous _ _) ha.monicF
    (fun _ => projectionForm_homogeneous _ _) ha.monicH x y z hf hh (by simp [hx])
  exact hne ⟨hx, hy, funext hz⟩

end Graph

section Degrees
variable {α W : Type*} [CommSemiring W] [PartialOrder W] [IsOrderedRing W]

/-- Each child is charged to one parent, including a component retained without
cutting. The refined one-cut inequality is the geometric input. -/
structure Cuts (α W : Type*) [CommSemiring W] [PartialOrder W] (q : ℕ) (δ : W) where
  layer : ℕ → Finset α
  weight : α → W
  nonneg : ∀ a, 0 ≤ weight a
  initial : ∑ a ∈ layer 0, weight a ≤ 1
  parent : ℕ → α → α
  maps : ∀ j < q, ∀ a ∈ layer (j+1), parent j a ∈ layer j
  refined : ∀ j < q, ∀ b ∈ layer j, ∃ t : W, t ≤ δ ∧
    ∑ a ∈ (layer (j+1)).filter (fun a => parent j a = b), weight a ≤ t * weight b

/-- Total weight of the components after q cuts, allowing a different degree bound
for each parent. The weight may take values in any ordered commutative semiring. -/
theorem bezout_weight_sum {q : ℕ} {δ : W} (hδ : 0 ≤ δ) (c : Cuts α W q δ) :
    ∑ a ∈ c.layer q, c.weight a ≤ δ^q := by
  suffices h : ∀ n ≤ q, ∑ a ∈ c.layer n, c.weight a ≤ δ^n from h q le_rfl
  intro n
  induction n with
  | zero => intro _; simpa using c.initial
  | succ n ih =>
    intro hn
    rw [← Finset.sum_fiberwise_of_maps_to (c.maps n hn) c.weight, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) hδ)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨t, ht, hw⟩ := c.refined n hn b hb
    exact hw.trans (mul_le_mul_of_nonneg_right ht (c.nonneg b))

/-- The dimension-weighted version of a proper cut in the proof of Theorem 1.1.
Retaining a finished piece leaves this weight unchanged. -/
theorem bezout_dimension_weight {δ D n : ℕ} (hδ : 1 ≤ δ) (s : Finset α)
    (deg dim : α → ℕ) (hdeg : ∑ a ∈ s, deg a ≤ δ * D)
    (hdim : ∀ a ∈ s, dim a ≤ n) :
    ∑ a ∈ s, deg a * δ^(dim a) ≤ D * δ^(n+1) := by
  calc
    _ ≤ ∑ a ∈ s, deg a * δ^n := Finset.sum_le_sum fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hδ (hdim a ha))
    _ = (∑ a ∈ s, deg a) * δ^n := (Finset.sum_mul ..).symm
    _ ≤ δ * D * δ^n := Nat.mul_le_mul_right _ hdeg
    _ = _ := by rw [pow_succ]; ring

variable {X Y : Type*}

/-- A complementary general section downstairs and the finite section obtained
upstairs after cutting its fibres. Surjectivity records a point over each image point. -/
structure ProjectionSection (X Y : Type*) (sourceDegree imageDegree : ℕ) where
  proj : X → Y
  upstairs : Finset X
  downstairs : Finset Y
  covers : Set.SurjOn proj (↑upstairs) (↑downstairs)
  complementary : downstairs.card = imageDegree
  linearCuts : upstairs.card ≤ sourceDegree

theorem linear_proj_deg_le {e f : ℕ} (s : ProjectionSection X Y e f) : f ≤ e := by
  rw [← s.complementary]
  exact (Finset.card_le_card_of_surjOn s.proj s.covers).trans s.linearCuts

/-- Restricting to an open, discarding dominant components, and projecting each
remaining component costs no additional degree. -/
theorem affine_bezout_and_linear_proj_deg {δ q : ℕ} (c : Cuts α ℕ q δ)
    (keep : Finset α) (hk : keep ⊆ c.layer q) (imDeg : α → ℕ)
    (sections : ∀ a ∈ keep, ProjectionSection X Y (c.weight a) (imDeg a)) :
    (∀ a ∈ keep, imDeg a ≤ c.weight a) ∧ ∑ a ∈ keep, imDeg a ≤ δ^q := by
  have h : ∀ a ∈ keep, imDeg a ≤ c.weight a := fun a ha => linear_proj_deg_le (sections a ha)
  exact ⟨h, (Finset.sum_le_sum h).trans
    ((Finset.sum_le_sum_of_subset hk).trans (bezout_weight_sum (Nat.zero_le _) c))⟩

/-- The exceptional degree budget, with d running from 1 through D. -/
def B (m N k r A D : ℕ) :=
  ∑ d ∈ Finset.Icc 1 D, (A+d+2)^(2 * paramCount m N k r d)

theorem exceptional_degree_le_B (m N k r A D : ℕ)
    (c : ∀ d, Cuts α ℕ (paramCount m N k r d) ((A+d+2)^2))
    (keep : ℕ → Finset α) (hk : ∀ d, keep d ⊆ (c d).layer (paramCount m N k r d))
    (imDeg : ℕ → α → ℕ)
    (sections : ∀ d, ∀ a ∈ keep d, ProjectionSection X Y ((c d).weight a) (imDeg d a)) :
    ∑ d ∈ Finset.Icc 1 D, ∑ a ∈ keep d, imDeg d a ≤ B m N k r A D := by
  refine Finset.sum_le_sum fun d _ => ?_
  rw [pow_mul]
  exact (affine_bezout_and_linear_proj_deg (c d) (keep d) (hk d) (imDeg d) (sections d)).2

end Degrees

section PointCount

variable {α ι K : Type*} [Field K] [Fintype K]

/-- Data for the dimension induction on geometric components. One coordinate is
selected separately on each positive-dimensional piece. Its parallel sections
may be reducible and the covering components need not be disjoint. -/
structure AffineSlices (α ι K : Type*) [Field K] [Fintype K] where
  points : α → Finset (ι → K)
  deg : α → ℕ
  dim : α → ℕ
  finiteSection : ∀ a, dim a = 0 → (points a).card ≤ deg a
  slice : ∀ a, 0 < dim a → ∃ (i : ι) (pieces : K → Finset α),
    (∀ x ∈ points a, ∃ b ∈ pieces (x i), x ∈ points b) ∧
    (∀ t, ∑ b ∈ pieces t, deg b ≤ deg a) ∧
    (∀ t, ∀ b ∈ pieces t, dim b < dim a)

/-- Hyperplane induction over a finite field, with no irreducibility assumption
on a slice. -/
theorem affine_point_count (s : AffineSlices α ι K) (n : ℕ) (a : α) (ha : s.dim a ≤ n) :
    (s.points a).card ≤ s.deg a * Fintype.card K ^ n := by
  induction n generalizing a with
  | zero => simpa using s.finiteSection a (by omega)
  | succ n ih =>
    by_cases h : s.dim a = 0
    · exact (s.finiteSection a h).trans (Nat.le_mul_of_pos_right _ (by positivity))
    obtain ⟨i, pieces, hcov, hdeg, hdim⟩ := s.slice a (by omega)
    let fibre (t : K) := (pieces t).biUnion s.points
    have hsub : s.points a ⊆ Finset.univ.biUnion fibre := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := hcov x hx
      exact Finset.mem_biUnion.mpr ⟨x i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨b, hb, hxb⟩⟩
    have hf (t : K) : (fibre t).card ≤ s.deg a * Fintype.card K ^ n := by
      refine Finset.card_biUnion_le.trans ?_
      apply le_trans (b := ∑ b ∈ pieces t, s.deg b * Fintype.card K ^ n)
      · exact Finset.sum_le_sum fun b hb => ih b (by have := hdim t b hb; omega)
      · rw [← Finset.sum_mul]
        exact Nat.mul_le_mul_right _ (hdeg t)
    calc
      _ ≤ (Finset.univ.biUnion fibre).card := Finset.card_le_card hsub
      _ ≤ ∑ t, (fibre t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : K, s.deg a * Fintype.card K ^ n := Finset.sum_le_sum fun t _ => hf t
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pow_succ]; ring

theorem affine_union_point_count (s : AffineSlices α ι K) (S : Finset α) {n e : ℕ}
    (hdim : ∀ a ∈ S, s.dim a ≤ n) (hdeg : ∑ a ∈ S, s.deg a ≤ e) :
    (S.biUnion s.points).card ≤ e * Fintype.card K ^ n := by
  refine Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun a ha => affine_point_count s n a (hdim a ha)).trans ?_
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ hdeg

end PointCount

end Proofs.Shared.SH_G3

end
