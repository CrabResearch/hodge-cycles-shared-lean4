import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent

/-!
# Shared Definitions for the Schoen Surface Integral Lattice (Paper A, Sections 2–4)

Matches `papers/weil-ranks/paper.tex` lines 67–149.
Pure `ℤ`- and `ℚ`-linear algebra over Mathlib (zero `sorry`).
-/

open scoped TensorProduct commutatorElement

noncomputable section

namespace Specs.SchoenLattice

/-- `U = H¹(J, ℤ) = H¹(C, ℤ) = ℤ⁴` with standard symplectic basis `e₀, e₁, e₂, e₃`. -/
abbrev U := Fin 4 → ℤ

/-- Standard basis vector of `U`. -/
def eU (i : Fin 4) : U := Pi.single i 1

/-- Standard symplectic pairing on `U`: `ω(e₀, e₁) = ω(e₂, e₃) = 1`. -/
def sympU : U →ₗ[ℤ] U →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ
    (fun x y => x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2)
    (fun x₁ x₂ y => by simp; ring)
    (fun c x y => by simp [smul_eq_mul]; ring)
    (fun x y₁ y₂ => by simp; ring)
    (fun c x y => by simp [smul_eq_mul]; ring)

/-- Wedge of two vectors in `⋀²_ℤ M`. -/
def wedge2 {M : Type*} [AddCommGroup M] [Module ℤ M] (x y : M) : ⋀[ℤ]^2 M :=
  exteriorPower.ιMulti ℤ 2 ![x, y]

private lemma coe_wedge2 {M : Type*} [AddCommGroup M] [Module ℤ M] (x y : M) :
    (wedge2 x y : ExteriorAlgebra ℤ M) = ExteriorAlgebra.ι ℤ x * ExteriorAlgebra.ι ℤ y := by
  simp [wedge2, exteriorPower.ιMulti_apply_coe, List.prod_ofFn, Fin.prod_univ_two]

private lemma wedge2_add_left {M : Type*} [AddCommGroup M] [Module ℤ M] (x₁ x₂ y : M) :
    wedge2 (x₁ + x₂) y = wedge2 x₁ y + wedge2 x₂ y := by
  apply Subtype.ext
  change (wedge2 (x₁ + x₂) y : ExteriorAlgebra ℤ M) =
    (wedge2 x₁ y : ExteriorAlgebra ℤ M) + (wedge2 x₂ y : ExteriorAlgebra ℤ M)
  simp [coe_wedge2, map_add, add_mul]

private lemma wedge2_add_right {M : Type*} [AddCommGroup M] [Module ℤ M] (x y₁ y₂ : M) :
    wedge2 x (y₁ + y₂) = wedge2 x y₁ + wedge2 x y₂ := by
  apply Subtype.ext
  change (wedge2 x (y₁ + y₂) : ExteriorAlgebra ℤ M) =
    (wedge2 x y₁ : ExteriorAlgebra ℤ M) + (wedge2 x y₂ : ExteriorAlgebra ℤ M)
  simp [coe_wedge2, map_add, mul_add]

private lemma wedge2_smul_left {M : Type*} [AddCommGroup M] [Module ℤ M] (c : ℤ) (x y : M) :
    wedge2 (c • x) y = c • wedge2 x y := by
  apply Subtype.ext
  change (wedge2 (c • x) y : ExteriorAlgebra ℤ M) = c • (wedge2 x y : ExteriorAlgebra ℤ M)
  rw [coe_wedge2, coe_wedge2, map_zsmul (ExteriorAlgebra.ι ℤ) c x]
  exact smul_mul_assoc c (ExteriorAlgebra.ι ℤ x) (ExteriorAlgebra.ι ℤ y)

private lemma wedge2_smul_right {M : Type*} [AddCommGroup M] [Module ℤ M] (c : ℤ) (x y : M) :
    wedge2 x (c • y) = c • wedge2 x y := by
  apply Subtype.ext
  change (wedge2 x (c • y) : ExteriorAlgebra ℤ M) = c • (wedge2 x y : ExteriorAlgebra ℤ M)
  rw [coe_wedge2, coe_wedge2, map_zsmul (ExteriorAlgebra.ι ℤ) c y]
  exact mul_smul_comm c (ExteriorAlgebra.ι ℤ x) (ExteriorAlgebra.ι ℤ y)

/-- Principal polarization `θ = e₀ ∧ e₁ + e₂ ∧ e₃ ∈ ⋀²_ℤ U`. -/
def theta : ⋀[ℤ]^2 U :=
  wedge2 (eU 0) (eU 1) + wedge2 (eU 2) (eU 3)

/-- Exterior multiplication `α : U ⊗_ℤ U →ₗ[ℤ] ⋀²_ℤ U`. -/
def alpha : U ⊗[ℤ] U →ₗ[ℤ] ⋀[ℤ]^2 U :=
  TensorProduct.lift (LinearMap.mk₂ ℤ wedge2
    wedge2_add_left wedge2_smul_left wedge2_add_right wedge2_smul_right)

/-- 4×4 determinant pairing of four vectors in `U`. -/
def det4 (x y z w : U) : ℤ :=
  (Matrix.of ![x, y, z, w]).det

private lemma det4_add_2 (x y z₁ z₂ w : U) : det4 x y (z₁ + z₂) w = det4 x y z₁ w + det4 x y z₂ w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y, z₁, w]
  have h1 : Matrix.of ![x, y, z₁ + z₂, w] = M.updateRow 2 (z₁ + z₂) := by
    ext r c; fin_cases r <;> simp [M]
  have h2 : Matrix.of ![x, y, z₂, w] = M.updateRow 2 z₂ := by
    ext r c; fin_cases r <;> simp [M]
  have h3 : M.updateRow 2 z₁ = M := by
    ext r c; fin_cases r <;> simp [M]
  rw [det4, det4, det4, h1, h2, Matrix.det_updateRow_add, h3]

private lemma det4_add_3 (x y z w₁ w₂ : U) : det4 x y z (w₁ + w₂) = det4 x y z w₁ + det4 x y z w₂ := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y, z, w₁]
  have h1 : Matrix.of ![x, y, z, w₁ + w₂] = M.updateRow 3 (w₁ + w₂) := by
    ext r c; fin_cases r <;> simp [M]
  have h2 : Matrix.of ![x, y, z, w₂] = M.updateRow 3 w₂ := by
    ext r c; fin_cases r <;> simp [M]
  have h3 : M.updateRow 3 w₁ = M := by
    ext r c; fin_cases r <;> simp [M]
  rw [det4, det4, det4, h1, h2, Matrix.det_updateRow_add, h3]

private lemma det4_add_0 (x₁ x₂ y z w : U) : det4 (x₁ + x₂) y z w = det4 x₁ y z w + det4 x₂ y z w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x₁, y, z, w]
  have h1 : Matrix.of ![x₁ + x₂, y, z, w] = M.updateRow 0 (x₁ + x₂) := by
    ext r c; fin_cases r <;> simp [M]
  have h2 : Matrix.of ![x₂, y, z, w] = M.updateRow 0 x₂ := by
    ext r c; fin_cases r <;> simp [M]
  have h3 : M.updateRow 0 x₁ = M := by
    ext r c; fin_cases r <;> simp [M]
  rw [det4, det4, det4, h1, h2, Matrix.det_updateRow_add, h3]

private lemma det4_add_1 (x y₁ y₂ z w : U) : det4 x (y₁ + y₂) z w = det4 x y₁ z w + det4 x y₂ z w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y₁, z, w]
  have h1 : Matrix.of ![x, y₁ + y₂, z, w] = M.updateRow 1 (y₁ + y₂) := by
    ext r c; fin_cases r <;> simp [M]
  have h2 : Matrix.of ![x, y₂, z, w] = M.updateRow 1 y₂ := by
    ext r c; fin_cases r <;> simp [M]
  have h3 : M.updateRow 1 y₁ = M := by
    ext r c; fin_cases r <;> simp [M]
  rw [det4, det4, det4, h1, h2, Matrix.det_updateRow_add, h3]

private lemma det4_smul_0 (c : ℤ) (x y z w : U) : det4 (c • x) y z w = c * det4 x y z w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y, z, w]
  have h1 : Matrix.of ![c • x, y, z, w] = M.updateRow 0 (c • x) := by
    ext r j; fin_cases r <;> simp [M]
  have h3 : M.updateRow 0 x = M := by ext r j; fin_cases r <;> simp [M]
  rw [det4, det4, h1, Matrix.det_updateRow_smul, h3]

private lemma det4_smul_1 (c : ℤ) (x y z w : U) : det4 x (c • y) z w = c * det4 x y z w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y, z, w]
  have h1 : Matrix.of ![x, c • y, z, w] = M.updateRow 1 (c • y) := by
    ext r j; fin_cases r <;> simp [M]
  have h3 : M.updateRow 1 y = M := by ext r j; fin_cases r <;> simp [M]
  rw [det4, det4, h1, Matrix.det_updateRow_smul, h3]

private lemma det4_smul_2 (c : ℤ) (x y z w : U) : det4 x y (c • z) w = c * det4 x y z w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y, z, w]
  have h1 : Matrix.of ![x, y, c • z, w] = M.updateRow 2 (c • z) := by
    ext r j; fin_cases r <;> simp [M]
  have h3 : M.updateRow 2 z = M := by ext r j; fin_cases r <;> simp [M]
  rw [det4, det4, h1, Matrix.det_updateRow_smul, h3]

private lemma det4_smul_3 (c : ℤ) (x y z w : U) : det4 x y z (c • w) = c * det4 x y z w := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![x, y, z, w]
  have h1 : Matrix.of ![x, y, z, c • w] = M.updateRow 3 (c • w) := by
    ext r j; fin_cases r <;> simp [M]
  have h3 : M.updateRow 3 w = M := by ext r j; fin_cases r <;> simp [M]
  rw [det4, det4, h1, Matrix.det_updateRow_smul, h3]

/-- Inner linear functional `b ↦ ∫_J (x ∧ y) ∧ b`. -/
def pairJInner (x y : U) : ⋀[ℤ]^2 U →ₗ[ℤ] ℤ :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun w => det4 x y (w 0) (w 1)
      map_update_add' := by
        intro _ w i a b
        fin_cases i
        · simpa using det4_add_2 x y a b (w 1)
        · simpa using det4_add_3 x y (w 0) a b
      map_update_smul' := by
        intro _ w i c a
        fin_cases i
        · simpa [smul_eq_mul] using det4_smul_2 c x y a (w 1)
        · simpa [smul_eq_mul] using det4_smul_3 c x y (w 0) a
      map_eq_zero_of_eq' := by
        intro w i j hw hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · have hw' : w 0 = w 1 := by simpa using hw
          exact Matrix.det_zero_of_row_eq (show (2 : Fin 4) ≠ 3 by decide) hw'
        · have hw' : w 1 = w 0 := by simpa using hw
          exact Matrix.det_zero_of_row_eq (show (3 : Fin 4) ≠ 2 by decide) hw'
        · exact absurd rfl hij }

/-- Intersection pairing `pairJ : ⋀²_ℤ U →ₗ[ℤ] ⋀²_ℤ U →ₗ[ℤ] ℤ` via the 4×4 determinant. -/
def pairJ : ⋀[ℤ]^2 U →ₗ[ℤ] ⋀[ℤ]^2 U →ₗ[ℤ] ℤ :=
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v => pairJInner (v 0) (v 1)
      map_update_add' := by
        intro _ v i a b
        apply LinearMap.ext_on (exteriorPower.ιMulti_span ℤ 2 U)
        rintro _ ⟨w, rfl⟩
        simp only [LinearMap.add_apply, pairJInner,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
          AlternatingMap.coe_mk, MultilinearMap.coe_mk]
        fin_cases i
        · simpa using det4_add_0 a b (v 1) (w 0) (w 1)
        · simpa using det4_add_1 (v 0) a b (w 0) (w 1)
      map_update_smul' := by
        intro _ v i c a
        apply LinearMap.ext_on (exteriorPower.ιMulti_span ℤ 2 U)
        rintro _ ⟨w, rfl⟩
        simp only [LinearMap.smul_apply, pairJInner,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
          AlternatingMap.coe_mk, MultilinearMap.coe_mk]
        fin_cases i
        · simpa [smul_eq_mul] using det4_smul_0 c a (v 1) (w 0) (w 1)
        · simpa [smul_eq_mul] using det4_smul_1 c (v 0) a (w 0) (w 1)
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        apply LinearMap.ext_on (exteriorPower.ιMulti_span ℤ 2 U)
        rintro _ ⟨w, rfl⟩
        simp only [LinearMap.zero_apply, pairJInner,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
          AlternatingMap.coe_mk, MultilinearMap.coe_mk]
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · have hv' : v 0 = v 1 := by simpa using hv
          exact Matrix.det_zero_of_row_eq (show (0 : Fin 4) ≠ 1 by decide) hv'
        · have hv' : v 1 = v 0 := by simpa using hv
          exact Matrix.det_zero_of_row_eq (show (1 : Fin 4) ≠ 0 by decide) hv'
        · exact absurd rfl hij }

/-- Polarization linear functional `P(a) = ∫_J a ∧ θ`. -/
def polP : ⋀[ℤ]^2 U →ₗ[ℤ] ℤ :=
  pairJ.flip theta

/-- Inner pairing for `pairMixed`. -/
def pairMixedInner (x₁ y₁ : U) : U ⊗[ℤ] U →ₗ[ℤ] ℤ :=
  TensorProduct.lift <| LinearMap.mk₂ ℤ
    (fun x₂ y₂ => -(sympU x₁ x₂ * sympU y₁ y₂))
    (fun a b y => by simp [map_add]; ring)
    (fun c a y => by
      change -(sympU x₁ (c • a) * sympU y₁ y) = c • (-(sympU x₁ a * sympU y₁ y))
      rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring)
    (fun x a b => by simp [map_add]; ring)
    (fun c x a => by
      change -(sympU x₁ x * sympU y₁ (c • a)) = c • (-(sympU x₁ x * sympU y₁ a))
      rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring)

/-- Mixed intersection pairing on `U ⊗_ℤ U`: `-(ω ⊗ ω)`. -/
def pairMixed : U ⊗[ℤ] U →ₗ[ℤ] U ⊗[ℤ] U →ₗ[ℤ] ℤ :=
  TensorProduct.lift <| LinearMap.mk₂ ℤ pairMixedInner
    (fun a b y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      change -(sympU (a + b) x₂ * sympU y₁ y₂) =
        -(sympU a x₂ * sympU y₁ y₂) + -(sympU b x₂ * sympU y₁ y₂)
      rw [map_add, LinearMap.add_apply]; ring)
    (fun c a y₁ => by
      apply TensorProduct.ext'; intro x₂ y₂
      change -(sympU (c • a) x₂ * sympU y₁ y₂) = c • (-(sympU a x₂ * sympU y₁ y₂))
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
    (fun x₁ a b => by
      apply TensorProduct.ext'; intro x₂ y₂
      change -(sympU x₁ x₂ * sympU (a + b) y₂) =
        -(sympU x₁ x₂ * sympU a y₂) + -(sympU x₁ x₂ * sympU b y₂)
      rw [map_add, LinearMap.add_apply]; ring)
    (fun c x₁ a => by
      apply TensorProduct.ext'; intro x₂ y₂
      change -(sympU x₁ x₂ * sympU (c • a) y₂) = c • (-(sympU x₁ x₂ * sympU a y₂))
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring)

/-- `H²(C × C, ℤ) = ℤ h₁ ⊕ (U ⊗_ℤ U) ⊕ ℤ h₂` (rank 18). -/
abbrev H2CC := ℤ × (U ⊗[ℤ] U) × ℤ

/-- Intersection pairing on `H²(C × C, ℤ)`. -/
def pairCC : H2CC →ₗ[ℤ] H2CC →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ
    (fun x y => x.1 * y.2.2 + x.2.2 * y.1 + pairMixed x.2.1 y.2.1)
    (fun x₁ x₂ y => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul, smul_eq_mul]
      ring)

/-- Mixed part `T = -e₀⊗e₁ + e₁⊗e₀ - e₂⊗e₃ + e₃⊗e₂` of `[Δ_C]`. -/
def diagMixed : U ⊗[ℤ] U :=
  -(eU 0 ⊗ₜ[ℤ] eU 1) + eU 1 ⊗ₜ[ℤ] eU 0 - eU 2 ⊗ₜ[ℤ] eU 3 + eU 3 ⊗ₜ[ℤ] eU 2

/-- Diagonal class `[Δ_C] = h₁ + T + h₂ ∈ H²(C × C, ℤ)`. -/
def diagC : H2CC := (1, diagMixed, 1)

/-- The rank-24 lattice `L = H²(J, ℤ) ⊕ H²(C × C, ℤ)`. -/
abbrev L := ⋀[ℤ]^2 U × H2CC

/-- Sum intersection pairing on `L`. -/
def pairL : L →ₗ[ℤ] L →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ
    (fun x y => pairJ x.1 y.1 + pairCC x.2 y.2)
    (fun x₁ x₂ y => by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul, smul_eq_mul]
      ring)

/-- The primitive isotropic vector `r = (θ, -[Δ_C]) ∈ L`. -/
def vecR : L := (theta, -diagC)

/-- Künneth decomposition of `H²(J × J, ℤ)`: `(a, m, b) ∈ ⋀²U ⊕ (U⊗U) ⊕ ⋀²U`. -/
abbrev H2A := ⋀[ℤ]^2 U × (U ⊗[ℤ] U) × ⋀[ℤ]^2 U

/-- Restriction map `res : H²(A, ℤ) →ₗ[ℤ] L` to the two components `Δ_J` and `C × C`. -/
def resMap : H2A →ₗ[ℤ] L where
  toFun x := (x.1 + x.2.2 + alpha x.2.1, (polP x.1, x.2.1, polP x.2.2))
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [map_add] <;> abel
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · dsimp only [Prod.smul_fst, Prod.smul_snd]
      rw [map_smul]
      change c • x.1 + c • x.2.2 + c • alpha x.2.1 = c • (x.1 + x.2.2 + alpha x.2.1)
      rw [smul_add, smul_add]
    · exact map_smul polP c x.1
    · rfl
    · exact map_smul polP c x.2.2

/-- Induced degenerate bilinear form `B(x, y) = pairL (resMap x) (resMap y)` on `H²(A, ℤ)`. -/
def formB : H2A →ₗ[ℤ] H2A →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ
    (fun x y => pairL (resMap x) (resMap y))
    (fun x₁ x₂ y => by simp [map_add])
    (fun c x y => by simp [map_smul])
    (fun x y₁ y₂ => by simp [map_add])
    (fun c x y => by simp [map_smul])

/-- Orthogonal complement `r^⊥ ⊂ L`. -/
def rPerp : Submodule ℤ L where
  carrier := {v | pairL v vecR = 0}
  add_mem' {a b} ha hb := by
    change pairL (a + b) vecR = 0
    rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by
    change pairL (c • v) vecR = 0
    rw [map_smul, LinearMap.smul_apply, hv, smul_zero]

/-- `ℤ r ⊂ L`. -/
def spanR : Submodule ℤ L := Submodule.span ℤ {vecR}

/-- Radical of `formB` on `H²(A, ℤ)`. -/
def radicalB : Submodule ℤ H2A where
  carrier := {x | ∀ y : H2A, formB x y = 0}
  add_mem' {a b} ha hb y := by
    change formB (a + b) y = 0
    rw [map_add, LinearMap.add_apply, ha y, hb y, add_zero]
  zero_mem' y := by simp
  smul_mem' c {x} hx y := by
    change formB (c • x) y = 0
    rw [map_smul, LinearMap.smul_apply, hx y, smul_zero]

/-- `H = H¹(A, ℤ) = ℤ⁸`, indexed `0..3` on first factor, `4..7` on second factor. -/
abbrev H8 := Fin 8 → ℤ

/-- Standard basis vector `e_i ∈ H8`. -/
def e8 (i : Fin 8) : H8 := Pi.single i 1

/-- Basis 2-form `e_i ∧ e_j ∈ ⋀²_ℤ H8`. -/
def eij (i j : Fin 8) : ⋀[ℤ]^2 H8 := wedge2 (e8 i) (e8 j)

/-- Mixed diagonal 2-form `T = -05 + 14 - 27 + 36 ∈ ⋀²_ℤ H8`. -/
def T8 : ⋀[ℤ]^2 H8 := -eij 0 5 + eij 1 4 - eij 2 7 + eij 3 6

/-- The six explicit relation 2-forms `k₀, …, k₅ ∈ ⋀²_ℤ H8` (`paper.tex` line 95). -/
def kVec : Fin 6 → ⋀[ℤ]^2 H8
  | 0 => eij 2 3 + eij 4 5 + T8
  | 1 => eij 4 6 - eij 0 2
  | 2 => eij 4 7 - eij 0 3
  | 3 => eij 5 6 - eij 1 2
  | 4 => eij 5 7 - eij 1 3
  | 5 => eij 0 1 + eij 6 7 + T8

/-- Canonical identification `H2A →ₗ[ℤ] ⋀²_ℤ H8` via the Künneth decomposition of `H¹(J × J, ℤ)`. -/
def kunnethToWedge2 : H2A →ₗ[ℤ] ⋀[ℤ]^2 H8 :=
  let incl1 : U →ₗ[ℤ] H8 :=
    { toFun := fun u i => if h : i.val < 4 then u ⟨i.val, h⟩ else 0
      map_add' := fun u v => by funext i; by_cases h : i.val < 4 <;> simp [h]
      map_smul' := fun c u => by funext i; by_cases h : i.val < 4 <;> simp [h] }
  let incl2 : U →ₗ[ℤ] H8 :=
    { toFun := fun u i => if h : 4 ≤ i.val then u ⟨i.val - 4, by omega⟩ else 0
      map_add' := fun u v => by funext i; by_cases h : 4 ≤ i.val <;> simp [h]
      map_smul' := fun c u => by funext i; by_cases h : 4 ≤ i.val <;> simp [h] }
  let mid : U ⊗[ℤ] U →ₗ[ℤ] ⋀[ℤ]^2 H8 :=
    TensorProduct.lift (LinearMap.mk₂ ℤ (fun x y => wedge2 (incl1 x) (incl2 y))
      (fun x₁ x₂ y => by rw [map_add, wedge2_add_left])
      (fun c x y => by rw [map_smul, wedge2_smul_left])
      (fun x y₁ y₂ => by rw [map_add, wedge2_add_right])
      (fun c x y => by rw [map_smul, wedge2_smul_right]))
  { toFun := fun x => exteriorPower.map 2 incl1 x.1 + mid x.2.1 + exteriorPower.map 2 incl2 x.2.2
    map_add' := fun x y => by simp [map_add]; abel
    map_smul' := fun c x => by
      dsimp only [Prod.smul_fst, Prod.smul_snd]
      rw [map_smul, map_smul, map_smul, smul_add, smul_add]
      rfl }

/-- Relation submodule `K = resMap⁻¹(ℤ r) ⊂ H2A`. -/
def KSub : Submodule ℤ H2A := spanR.comap resMap

/-- Exterior multiplication `k ∧ v : ⋀²_ℤ H8 × H8 → ⋀³_ℤ H8`. -/
def wedge21 (k : ⋀[ℤ]^2 H8) (v : H8) : ⋀[ℤ]^3 H8 :=
  ⟨(k : ExteriorAlgebra ℤ H8) * ExteriorAlgebra.ι ℤ v, by
    have hv : ExteriorAlgebra.ι ℤ v ∈ ⋀[ℤ]^1 H8 := by
      have := (exteriorPower.ιMulti ℤ 1 ![v]).2
      simpa [exteriorPower.ιMulti_apply_coe] using this
    exact SetLike.mul_mem_graded k.2 hv⟩

/-- Exterior multiplication `w : (⋀²_ℤ H8) ⊗_ℤ H8 →ₗ[ℤ] ⋀³_ℤ H8` sending `k ⊗ v ↦ k ∧ v`. -/
def wMap : (⋀[ℤ]^2 H8) ⊗[ℤ] H8 →ₗ[ℤ] ⋀[ℤ]^3 H8 :=
  TensorProduct.lift (LinearMap.mk₂ ℤ wedge21
    (fun k₁ k₂ v => Subtype.ext (by simp [wedge21, add_mul]))
    (fun c k v => Subtype.ext (show (c • (k : ExteriorAlgebra ℤ H8)) * ExteriorAlgebra.ι ℤ v =
        c • ((k : ExteriorAlgebra ℤ H8) * ExteriorAlgebra.ι ℤ v) from smul_mul_assoc c _ _))
    (fun k v₁ v₂ => Subtype.ext (by simp [wedge21, map_add, mul_add]))
    (fun c k v => Subtype.ext (show (k : ExteriorAlgebra ℤ H8) * ExteriorAlgebra.ι ℤ (c • v) =
        c • ((k : ExteriorAlgebra ℤ H8) * ExteriorAlgebra.ι ℤ v) by
      rw [map_smul]; exact mul_smul_comm c _ _)))

/-- `w` restricted to `KSub ⊗_ℤ H8`. -/
def wOnK : KSub ⊗[ℤ] H8 →ₗ[ℤ] ⋀[ℤ]^3 H8 :=
  wMap.comp (TensorProduct.map (kunnethToWedge2.comp KSub.subtype) LinearMap.id)

/-- Unimodularity of a symmetric bilinear form on a free `ℤ`-module of rank `d`. -/
def IsUnimodular {M : Type*} [AddCommGroup M] [Module ℤ M]
    (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (d : ℕ) : Prop :=
  Module.Free ℤ M ∧ Module.Finite ℤ M ∧ Module.finrank ℤ M = d ∧
    Function.Bijective B

/-- Lower central series subgroup `G_j` (1-indexed: `G_1 = G`, `G_{j+1} = [G_j, G]`). -/
def lcs (G : Type*) [Group G] (j : ℕ) : Subgroup G :=
  match j with
  | 0 => ⊤
  | n + 1 => (⊤ : Subgroup G).lowerCentralSeries n

theorem lcs_succ_le (G : Type*) [Group G] (j : ℕ) : lcs G (j + 1) ≤ lcs G j := by
  cases j with
  | zero => exact le_top
  | succ n =>
    change (⊤ : Subgroup G).lowerCentralSeries (n + 1) ≤ (⊤ : Subgroup G).lowerCentralSeries n
    exact Subgroup.lowerCentralSeries_antitone ⊤ (Nat.le_succ n)

instance lcs_normal (G : Type*) [Group G] (j : ℕ) : (lcs G j).Normal := by
  cases j with
  | zero => change (⊤ : Subgroup G).Normal; infer_instance
  | succ n =>
    change ((⊤ : Subgroup G).lowerCentralSeries n).Normal
    infer_instance

instance lcs_quot_normal (G : Type*) [Group G] (j : ℕ) :
    ((lcs G (j + 1)).subgroupOf (lcs G j)).Normal :=
  Subgroup.normal_subgroupOf

instance lcs_quot_commGroup (G : Type*) [Group G] (j : ℕ) :
    CommGroup (lcs G j ⧸ (lcs G (j + 1)).subgroupOf (lcs G j)) where
  mul_comm a b := by
    refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
    apply QuotientGroup.eq.mpr
    change (x.1 * y.1)⁻¹ * (y.1 * x.1) ∈ lcs G (j + 1)
    cases j with
    | zero => exact Subgroup.mem_top _
    | succ n =>
      have hcomm : ⁅y.1⁻¹, x.1⁻¹⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator (inv_mem y.2) (Subgroup.mem_top x.1⁻¹)
      have heq : (x.1 * y.1)⁻¹ * (y.1 * x.1) = ⁅y.1⁻¹, x.1⁻¹⁆ := by
        simp [commutatorElement_def, mul_assoc]
      rw [heq]
      exact hcomm

/-- Graded piece `gr_j(G) ⊗_ℤ ℚ` for `j ≥ 1`. -/
abbrev lcsGradQ (G : Type*) [Group G] (j : ℕ) : Type _ :=
  ℚ ⊗[ℤ] Additive (lcs G j ⧸ (lcs G (j + 1)).subgroupOf (lcs G j))

/-- Canonical image of an element of `G_j` in `gr_j(G) ⊗_ℤ ℚ`. -/
def lcsGradMk (G : Type*) [Group G] (j : ℕ) (x : lcs G j) : lcsGradQ G j :=
  (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (QuotientGroup.mk x)

/-- Alternating evaluation pairing `(α ∧ β)(η)` on `ℚ ⊗_ℤ ⋀²_ℤ H8`. -/
def evalWedge2 (α β : Module.Dual ℚ (ℚ ⊗[ℤ] H8)) :
    (ℚ ⊗[ℤ] ⋀[ℤ]^2 H8) →ₗ[ℚ] ℚ :=
  let altZ : H8 [⋀^Fin 2]→ₗ[ℤ] ℚ :=
    { toFun := fun v =>
        α ((1 : ℚ) ⊗ₜ[ℤ] v 0) * β ((1 : ℚ) ⊗ₜ[ℤ] v 1) -
        α ((1 : ℚ) ⊗ₜ[ℤ] v 1) * β ((1 : ℚ) ⊗ₜ[ℤ] v 0)
      map_update_add' := by
        intro _ v i x y
        fin_cases i <;> simp [TensorProduct.tmul_add, map_add] <;> ring
      map_update_smul' := by
        intro _ v i c x
        have htm : (1 : ℚ) ⊗ₜ[ℤ] (c • x) = (c : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
          rw [TensorProduct.tmul_smul]; simp [Algebra.smul_def, TensorProduct.smul_tmul']
        fin_cases i
        · have hne : (1 : Fin 2) ≠ 0 := by intro h; cases h
          simp only [Fin.zero_eta, Fin.isValue, Function.update_self, Function.update_of_ne hne]
          change α ((1 : ℚ) ⊗ₜ[ℤ] (c • x)) * β ((1 : ℚ) ⊗ₜ[ℤ] v 1) -
              α ((1 : ℚ) ⊗ₜ[ℤ] v 1) * β ((1 : ℚ) ⊗ₜ[ℤ] (c • x)) =
            (c : ℚ) * (α ((1 : ℚ) ⊗ₜ[ℤ] x) * β ((1 : ℚ) ⊗ₜ[ℤ] v 1) -
              α ((1 : ℚ) ⊗ₜ[ℤ] v 1) * β ((1 : ℚ) ⊗ₜ[ℤ] x))
          rw [htm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
        · have hne : (0 : Fin 2) ≠ 1 := by intro h; cases h
          simp only [Fin.mk_one, Fin.isValue, Function.update_self, Function.update_of_ne hne]
          change α ((1 : ℚ) ⊗ₜ[ℤ] v 0) * β ((1 : ℚ) ⊗ₜ[ℤ] (c • x)) -
              α ((1 : ℚ) ⊗ₜ[ℤ] (c • x)) * β ((1 : ℚ) ⊗ₜ[ℤ] v 0) =
            (c : ℚ) * (α ((1 : ℚ) ⊗ₜ[ℤ] v 0) * β ((1 : ℚ) ⊗ₜ[ℤ] x) -
              α ((1 : ℚ) ⊗ₜ[ℤ] x) * β ((1 : ℚ) ⊗ₜ[ℤ] v 0))
          rw [htm, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      map_eq_zero_of_eq' := by
        intro v i j hv hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change α ((1 : ℚ) ⊗ₜ[ℤ] v 0) * β ((1 : ℚ) ⊗ₜ[ℤ] v 1) -
            α ((1 : ℚ) ⊗ₜ[ℤ] v 1) * β ((1 : ℚ) ⊗ₜ[ℤ] v 0) = 0
          rw [show v 0 = v 1 from hv]; ring
        · change α ((1 : ℚ) ⊗ₜ[ℤ] v 0) * β ((1 : ℚ) ⊗ₜ[ℤ] v 1) -
            α ((1 : ℚ) ⊗ₜ[ℤ] v 1) * β ((1 : ℚ) ⊗ₜ[ℤ] v 0) = 0
          rw [show v 0 = v 1 from hv.symm]; ring
        · exact absurd rfl hij }
  let fZ : ⋀[ℤ]^2 H8 →ₗ[ℤ] ℚ :=
    exteriorPower.alternatingMapLinearEquiv altZ
  let fBil : ℚ →ₗ[ℤ] (⋀[ℤ]^2 H8 →ₗ[ℤ] ℚ) :=
    { toFun := fun q =>
        { toFun := fun (η : ⋀[ℤ]^2 H8) => q * fZ η
          map_add' := fun η₁ η₂ => by simp [map_add, mul_add]
          map_smul' := fun c η => by
            change q * fZ (c • η) = (c : ℚ) * (q * fZ η)
            rw [map_smul]; change q * ((c : ℚ) * fZ η) = (c : ℚ) * (q * fZ η); ring }
      map_add' := fun q₁ q₂ => by apply LinearMap.ext; intro η; simp [add_mul]
      map_smul' := fun c q => by
        apply LinearMap.ext; intro η
        change (c : ℚ) * q * fZ η = (c : ℚ) * (q * fZ η)
        ring }
  let gZ : (ℚ ⊗[ℤ] ⋀[ℤ]^2 H8) →ₗ[ℤ] ℚ := TensorProduct.lift fBil
  { toFun := gZ
    map_add' := gZ.map_add
    map_smul' := fun q x => by
      induction x using TensorProduct.inductionOn with
      | tmul r η =>
        change (q * r) * fZ η = q * (r * fZ η)
        ring
      | add x y hx hy =>
        simp only [smul_add, map_add, RingHom.id_apply, smul_eq_mul, mul_add]
        exact congrArg₂ (· + ·) hx hy }

end Specs.SchoenLattice
