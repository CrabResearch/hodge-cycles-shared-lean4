import OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomology
import HodgeLean.Foundations.Symplectic

/-!
# Shared Definitions for Weil-Type Abelian Varieties (Paper A, Section 5)

Anchors directly on `OAI`'s genuine complex abelian variety type
`OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM.AbelianVariety`,
its singular rational cohomology `A.variety.rationalCohomology k`, and its
canonical singular cup product `singularCohomologyCup`.
-/

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicTopology.Products.CupCohomology
open OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open HodgeLean.Foundations

noncomputable section

namespace Specs.WeilType

abbrev AbVar := CMAbelianVariety.CM.AbelianVariety

/-- An imaginary quadratic field presentation via its nontrivial Galois involution. -/
structure ImaginaryQuadField (E : Type) [Field E] [Algebra ℚ E] where
  conj : E ≃ₐ[ℚ] E
  conj_invol : ∀ x : E, conj (conj x) = x
  conj_nontrivial : ∃ x : E, conj x ≠ x
  finrank_eq_two : Module.finrank ℚ E = 2
  fixed_iff_rat : ∀ x : E, conj x = x ↔ ∃ q : ℚ, algebraMap ℚ E q = x
  /-- Imaginary condition: there exists a nonzero element with `conj α = -α` and negative square
  (i.e. `α^2 = -d` for a positive rational `d`). -/
  exists_neg_sq : ∃ (α : E) (d : ℚ), 0 < d ∧ conj α = -α ∧ α ^ 2 = algebraMap ℚ E (-d)

/-- Scalar extension of a rational vector space to `E`, viewed as an `E`-vector space. -/
abbrev ExtE (E V : Type*) [Field E] [Algebra ℚ E] [AddCommGroup V] [Module ℚ V] :=
  E ⊗[ℚ] V

/-- The `E`-linear operator on `E ⊗[ℚ] V` induced by `a : E` acting on `V`. -/
def actOnRight {E V : Type*} [Field E] [Algebra ℚ E]
    [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V] (a : E) :
    ExtE E V →ₗ[E] ExtE E V :=
  (WeightOne.CM.scalarEndomorphism (U := V) E a).baseChange E

/-- The `+`-eigenspace `U ⊂ E ⊗[ℚ] V` where the field action agrees with left multiplication. -/
def eigU (E V : Type*) [Field E] [Algebra ℚ E]
    [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V] :
    Submodule E (ExtE E V) where
  carrier := {v | ∀ a : E, actOnRight a v = a • v}
  add_mem' ha hb a := by rw [map_add, ha a, hb a, smul_add]
  zero_mem' a := by simp
  smul_mem' c v hv a := by
    rw [map_smul, hv a, smul_comm]

/-- The conjugate eigenspace `Ū ⊂ E ⊗[ℚ] V` where the field action equals `conj`. -/
def eigUbar {E : Type} [Field E] [Algebra ℚ E] (I : ImaginaryQuadField E)
    (V : Type*) [AddCommGroup V] [Module ℚ V] [Module E V] [IsScalarTower ℚ E V] :
    Submodule E (ExtE E V) where
  carrier := {v | ∀ a : E, actOnRight a v = I.conj a • v}
  add_mem' ha hb a := by rw [map_add, ha a, hb a, smul_add]
  zero_mem' a := by simp
  smul_mem' c v hv a := by
    rw [map_smul, hv a, smul_comm]

/-- Coefficientwise conjugation `conj ⊗ id` on `E ⊗[ℚ] V`. -/
def conjVec {E : Type} [Field E] [Algebra ℚ E] (I : ImaginaryQuadField E)
    (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ExtE E V →ₗ[ℚ] ExtE E V :=
  TensorProduct.map I.conj.toLinearMap LinearMap.id

@[simp]
theorem conjVec_tmul {E : Type} [Field E] [Algebra ℚ E] (I : ImaginaryQuadField E)
    {V : Type*} [AddCommGroup V] [Module ℚ V] (c : E) (v : V) :
    conjVec I V (c ⊗ₜ[ℚ] v) = I.conj c ⊗ₜ[ℚ] v := rfl

/-- Canonical scalar extension map `⋀[ℚ]^k V →ₗ[ℚ] ⋀[E]^k (E ⊗[ℚ] V)`. -/
def extWedgeBaseChange (E V : Type*) [Field E] [Algebra ℚ E]
    [AddCommGroup V] [Module ℚ V] (k : ℕ) :
    ⋀[ℚ]^k V →ₗ[ℚ] ⋀[E]^k (ExtE E V) :=
  exteriorPower.alternatingMapLinearEquiv
    (({ toMultilinearMap := (exteriorPower.ιMulti E k).toMultilinearMap.restrictScalars ℚ
        map_eq_zero_of_eq' := (exteriorPower.ιMulti E k).map_eq_zero_of_eq' } :
        (ExtE E V) [⋀^Fin k]→ₗ[ℚ] ⋀[E]^k (ExtE E V)).compLinearMap
      (TensorProduct.mk ℚ E V 1))

/-- The rational linear map `z ∪ - : H^n(A, ℚ) →ₗ[ℚ] H^{3n}(A, ℚ)` for `z ∈ H^{2n}(A, ℚ)`. -/
def middleCupMap (A : AbVar) (n : ℕ) (z : A.variety.rationalCohomology (2 * n)) :
    A.variety.rationalCohomology n →ₗ[ℚ] A.variety.rationalCohomology (3 * n) :=
  let X := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace A.toOver
  let castMap : A.variety.rationalCohomology (2 * n + n) →ₗ[ℚ] A.variety.rationalCohomology (3 * n) :=
    cohomologyCast (TopCat.toSSet.obj X) (ModuleCat.of ℚ ℚ) (by omega : 2 * n + n = 3 * n)
  castMap.comp (singularCohomologyCup X (2 * n) n z)

/-- A polarized complex abelian variety of dimension `2n` (`n ≥ 2`) of Weil type for an
imaginary quadratic field `E`, with a Rosati-compatible polarization `θ ∈ H²(A, ℚ)`. -/
structure WeilTypeDatum (n : ℕ) where
  hn : 2 ≤ n
  A : AbVar
  dim_eq : A.variety.complexDimension = 2 * n
  H : WeightOne.CM.WeightOneHodgeStructure (A.variety.rationalCohomology 1)
  h_hol : H.holomorphic = A.h1Holomorphic
  h_antihol : H.antiholomorphic = A.h1Antiholomorphic
  E : Type
  [fieldE : Field E]
  [algE : Algebra ℚ E]
  quad : ImaginaryQuadField E
  [modE : Module E (A.variety.rationalCohomology 1)]
  [towerE : IsScalarTower ℚ E (A.variety.rationalCohomology 1)]
  hodge_action : ∀ a : E,
    WeightOne.CM.IsHodgeMap H H (WeightOne.CM.scalarEndomorphism E a)
  /-- Both complex embeddings of `E` have multiplicity `n` on `H^{1,0}`. -/
  embed : E →+* ℂ
  mul_pos_eq :
    Module.finrank ℂ ↥(H.holomorphic ⊓
      { carrier := {x | ∀ a : E,
          (WeightOne.CM.scalarEndomorphism (U := A.variety.rationalCohomology 1) E a).baseChange ℂ x =
            embed a • x}
        add_mem' := fun ha hb a => by rw [map_add, ha a, hb a, smul_add]
        zero_mem' := fun a => by simp
        smul_mem' := fun c x hx a => by rw [map_smul, hx a, smul_comm] }) = n
  mul_conj_eq :
    Module.finrank ℂ ↥(H.holomorphic ⊓
      { carrier := {x | ∀ a : E,
          (WeightOne.CM.scalarEndomorphism (U := A.variety.rationalCohomology 1) E a).baseChange ℂ x =
            star (embed a) • x}
        add_mem' := fun ha hb a => by rw [map_add, ha a, hb a, smul_add]
        zero_mem' := fun a => by simp
        smul_mem' := fun c x hx a => by rw [map_smul, hx a, smul_comm] }) = n
  /-- Canonical exterior comparison of `A` (produced unconditionally by
  `OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomology.CM.abelian_exterior_cohomology`). -/
  extComp : KnownExteriorCohomology.CM.AbelianExteriorComparison A H
  /-- Polarization class `θ ∈ H²(A, ℚ)`. -/
  pol : A.variety.rationalCohomology 2
  /-- Nondegeneracy of `θ` as a 2-vector in `⋀² H¹(A, ℚ)`. -/
  pol_nondeg : Symplectic.IsNondegenerate ((extComp.rational 2).symm pol)
  /-- Rosati compatibility: `E(ax, y) = E(x, conj(a)y)` on the dual alternating pairing
  induced by `Symplectic.contract`. -/
  rosati_compat : ∀ (a : E) (φ ψ : Module.Dual ℚ (A.variety.rationalCohomology 1)),
    ψ (Symplectic.contract ((extComp.rational 2).symm pol)
        ((WeightOne.CM.scalarEndomorphism E a).dualMap φ)) =
      ((WeightOne.CM.scalarEndomorphism E (quad.conj a)).dualMap ψ)
        (Symplectic.contract ((extComp.rational 2).symm pol) φ)

attribute [instance] WeilTypeDatum.fieldE WeilTypeDatum.algE WeilTypeDatum.modE WeilTypeDatum.towerE

namespace WeilTypeDatum

variable {n : ℕ} (W : WeilTypeDatum n)

/-- The exterior preimage `ω ∈ ⋀² H¹(A, ℚ)` of the polarization class `θ`. -/
def omegaQ : ⋀[ℚ]^2 (W.A.variety.rationalCohomology 1) :=
  (W.extComp.rational 2).symm W.pol

/-- The scalar extension `θ_E ∈ ⋀²_E (E ⊗[ℚ] H¹(A, ℚ))` of the polarization class. -/
def omegaE : ⋀[W.E]^2 (ExtE W.E (W.A.variety.rationalCohomology 1)) :=
  extWedgeBaseChange W.E (W.A.variety.rationalCohomology 1) 2 W.omegaQ

end WeilTypeDatum

/-- Conjugate diagonalizing basis `(e, f, h)` for `θ_E = ∑ h_j (e_j ∧ f_j)` with `h_j ≠ 0`,
`conj(h_j) = -h_j`, and `f_j = conj(e_j)`. -/
structure WeilDiagonalBasis {n : ℕ} (W : WeilTypeDatum n) where
  e : Module.Basis (Fin (2 * n)) W.E ↥(eigU W.E (W.A.variety.rationalCohomology 1))
  h : Fin (2 * n) → W.E
  h_ne_zero : ∀ j, h j ≠ 0
  h_skew : ∀ j, W.quad.conj (h j) = -h j
  omegaE_eq :
    W.omegaE =
      ∑ j : Fin (2 * n),
        h j • exteriorPower.ιMulti W.E 2
          ![(e j : ExtE W.E (W.A.variety.rationalCohomology 1)),
            conjVec W.quad (W.A.variety.rationalCohomology 1)
              (e j : ExtE W.E (W.A.variety.rationalCohomology 1))]

namespace WeilDiagonalBasis

variable {n : ℕ} {W : WeilTypeDatum n} (B : WeilDiagonalBasis W)

/-- The discriminant product `Δ = ∏_{j} h_j ∈ E`. -/
def delta : W.E := ∏ j : Fin (2 * n), B.h j

/-- The top exterior power `e_* = e_0 ∧ … ∧ e_{2n-1}` in `⋀^{2n}_E (E ⊗[ℚ] H¹)`. -/
def eVol : ⋀[W.E]^(2 * n) (ExtE W.E (W.A.variety.rationalCohomology 1)) :=
  exteriorPower.ιMulti W.E (2 * n)
    (fun j => (B.e j : ExtE W.E (W.A.variety.rationalCohomology 1)))

/-- The conjugate top exterior power `f_* = f_0 ∧ … ∧ f_{2n-1}`. -/
def fVol : ⋀[W.E]^(2 * n) (ExtE W.E (W.A.variety.rationalCohomology 1)) :=
  exteriorPower.ιMulti W.E (2 * n)
    (fun j => conjVec W.quad (W.A.variety.rationalCohomology 1)
      (B.e j : ExtE W.E (W.A.variety.rationalCohomology 1)))

/-- The `E`-valued Weil-combination class `a θ^n / n! + b e_* + conj(b) f_*`. -/
def combinationE (a : ℚ) (b : W.E) :
    ⋀[W.E]^(2 * n) (ExtE W.E (W.A.variety.rationalCohomology 1)) :=
  (algebraMap ℚ W.E (a / (Nat.factorial n : ℚ))) • Symplectic.wedgePow W.omegaE n +
    b • B.eVol + W.quad.conj b • B.fVol

/-- `z ∈ H^{2n}(A, ℚ)` represents the Weil combination `(a, b)` in basis `B`. -/
def Represents (a : ℚ) (b : W.E) (z : W.A.variety.rationalCohomology (2 * n)) : Prop :=
  extWedgeBaseChange W.E (W.A.variety.rationalCohomology 1) (2 * n)
      ((W.extComp.rational (2 * n)).symm z) = B.combinationE a b

end WeilDiagonalBasis

/-- Rational Betti number `b_k(Y) = dim_ℚ H^k(Y, ℚ)`. -/
def bettiNumber (Y : OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety)
    (k : ℕ) : ℕ :=
  Module.finrank ℚ (Y.rationalCohomology k)

end Specs.WeilType
