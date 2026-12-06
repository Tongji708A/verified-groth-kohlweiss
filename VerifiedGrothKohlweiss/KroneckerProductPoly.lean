import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

namespace VerifiedGrothKohlweiss.KroneckerProductPoly

variable {R : Type*} [CommRing R]

/-- Select the response `f` or its GK15 complement `x - f`. -/
def selFactor (b : Bool) (f x : R) : R :=
  if b then f else x - f

/-- Leading coefficient of one Kronecker factor: `1` exactly on the secret bit. -/
def leadBit (k ℓ : Bool) : R :=
  if k == ℓ then 1 else 0

/-- Constant term of one Kronecker factor: `a` or `-a` according to the response bit. -/
def constBit (k : Bool) (a : R) : R :=
  if k then a else -a

/-- Every pair of complementary factors sums to the challenge. -/
theorem selFactor_complement_sum (b : Bool) (f x : R) :
    selFactor b f x + selFactor (!b) f x = x := by
  cases b <;> simp [selFactor]

/-- Two-bit Kronecker sum: the four tensor factors multiply to `x ^ 2`. -/
theorem gk_two_bit_sum_all_four (f1 f2 x : R) :
    (x - f1) * (x - f2) + (x - f1) * f2 + f1 * (x - f2) + f1 * f2 = x ^ 2 := by
  ring

/-- Three-bit Kronecker sum: the eight tensor factors multiply to `x ^ 3`. -/
theorem gk_three_bit_sum_all_eight (f1 f2 f3 x : R) :
    (x - f1) * (x - f2) * (x - f3) +
        (x - f1) * (x - f2) * f3 +
        (x - f1) * f2 * (x - f3) +
        (x - f1) * f2 * f3 +
        f1 * (x - f2) * (x - f3) +
        f1 * (x - f2) * f3 +
        f1 * f2 * (x - f3) +
        f1 * f2 * f3 =
      x ^ 3 := by
  ring

/-- Honest bit response `f = ℓ · x + a` splits into `leadBit` and `constBit`. -/
theorem selFactor_linear (k ℓ : Bool) (a x : R) :
    selFactor k ((if ℓ then (1 : R) else 0) * x + a) x =
      leadBit k ℓ * x + constBit k a := by
  cases k <;> cases ℓ <;> simp [selFactor, leadBit, constBit]
  all_goals ring

/-- Product of two leading indicators is the joint equality indicator. -/
theorem leadBit_mul (k1 ℓ1 k2 ℓ2 : Bool) :
    leadBit k1 ℓ1 * leadBit k2 ℓ2 =
      if k1 == ℓ1 && k2 == ℓ2 then (1 : R) else 0 := by
  cases k1 <;> cases ℓ1 <;> cases k2 <;> cases ℓ2 <;> simp [leadBit]

/-- An equality indicator times one more `leadBit` extends the conjunction. -/
theorem indicator_mul_lead (b k ℓ : Bool) :
    (if b then (1 : R) else 0) * leadBit k ℓ =
      if b && (k == ℓ) then (1 : R) else 0 := by
  cases b <;> cases k <;> cases ℓ <;> simp [leadBit]

/-- Product of three leading indicators is the joint equality indicator. -/
theorem leadBit_mul3 (k1 ℓ1 k2 ℓ2 k3 ℓ3 : Bool) :
    leadBit k1 ℓ1 * leadBit k2 ℓ2 * leadBit k3 ℓ3 =
      if k1 == ℓ1 && k2 == ℓ2 && k3 == ℓ3 then (1 : R) else 0 := by
  rw [leadBit_mul, indicator_mul_lead]

/-- Two secret bits: only the matching Kronecker index has `x ^ 2` coefficient `1`. -/
theorem gk_two_bit_kronecker_degree2 (ℓ1 ℓ2 k1 k2 : Bool) (a1 a2 x : R) :
    ∃ p1 p0 : R,
      selFactor k1 ((if ℓ1 then (1 : R) else 0) * x + a1) x *
          selFactor k2 ((if ℓ2 then (1 : R) else 0) * x + a2) x =
        (if k1 == ℓ1 && k2 == ℓ2 then (1 : R) else 0) * x ^ 2 + p1 * x + p0 := by
  refine ⟨leadBit k1 ℓ1 * constBit k2 a2 + constBit k1 a1 * leadBit k2 ℓ2,
      constBit k1 a1 * constBit k2 a2, ?_⟩
  rw [selFactor_linear, selFactor_linear]
  conv_rhs => rw [← leadBit_mul]
  ring

/-- Three secret bits: only the matching index has `x ^ 3` coefficient `1`; the rest has degree `≤ 2`. -/
theorem gk_three_bit_kronecker_degree3 (ℓ1 ℓ2 ℓ3 k1 k2 k3 : Bool) (a1 a2 a3 x : R) :
    ∃ p2 p1 p0 : R,
      selFactor k1 ((if ℓ1 then (1 : R) else 0) * x + a1) x *
          selFactor k2 ((if ℓ2 then (1 : R) else 0) * x + a2) x *
          selFactor k3 ((if ℓ3 then (1 : R) else 0) * x + a3) x =
        (if k1 == ℓ1 && k2 == ℓ2 && k3 == ℓ3 then (1 : R) else 0) * x ^ 3 +
          p2 * x ^ 2 + p1 * x + p0 := by
  refine ⟨
      leadBit k1 ℓ1 * leadBit k2 ℓ2 * constBit k3 a3 +
        leadBit k1 ℓ1 * constBit k2 a2 * leadBit k3 ℓ3 +
        constBit k1 a1 * leadBit k2 ℓ2 * leadBit k3 ℓ3,
      leadBit k1 ℓ1 * constBit k2 a2 * constBit k3 a3 +
        constBit k1 a1 * leadBit k2 ℓ2 * constBit k3 a3 +
        constBit k1 a1 * constBit k2 a2 * leadBit k3 ℓ3,
      constBit k1 a1 * constBit k2 a2 * constBit k3 a3, ?_⟩
  rw [selFactor_linear, selFactor_linear, selFactor_linear]
  conv_rhs => rw [← leadBit_mul3]
  ring

end VerifiedGrothKohlweiss.KroneckerProductPoly
