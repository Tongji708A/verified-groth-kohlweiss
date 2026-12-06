import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

namespace VerifiedGrothKohlweiss.BitSigmaConstraint

variable {R : Type*} [CommRing R]

/-- Binary Σ-protocol response `f = b · x + a` from Groth–Kohlweiss (EUROCRYPT 2015). -/
def bitResp (b a x : R) : R :=
  b * x + a

/-- Expanding `f · (x - f)` produces a quadratic with leading coefficient `b · (1 - b)`. -/
theorem bitResp_quad_identity (b a x : R) :
    bitResp b a x * (x - bitResp b a x) =
      b * (1 - b) * x ^ 2 + a * (1 - 2 * b) * x - a ^ 2 := by
  unfold bitResp
  ring

/-- Honest bit `b = 0`: the `x ^ 2` term drops and the product is `a · x - a ^ 2`. -/
theorem bitResp_quad_of_zero (a x : R) :
    bitResp 0 a x * (x - bitResp 0 a x) = a * x - a ^ 2 := by
  unfold bitResp
  ring

/-- Honest bit `b = 1`: the `x ^ 2` term drops and the product is `-a · x - a ^ 2`. -/
theorem bitResp_quad_of_one (a x : R) :
    bitResp 1 a x * (x - bitResp 1 a x) = -a * x - a ^ 2 := by
  unfold bitResp
  ring

/-- On both honest bits the leading coefficient of the response polynomial is zero. -/
theorem bit_quad_coeff_of_bit (b : R) (hb : b = 0 ∨ b = 1) : b * (1 - b) = 0 := by
  rcases hb with rfl | rfl <;> ring

/-- Complement optimization of GK15: `f_{j,0} := x - f_{j,1}` still sums to the challenge. -/
theorem bitResp_complement_sum (b a x : R) : (x - bitResp b a x) + bitResp b a x = x := by
  unfold bitResp
  ring

/-- A quadratic vanishing at three challenges with invertible gaps has leading coefficient `0`. -/
theorem bit_sigma_three_challenge_extract (c2 c1 c0 x0 x1 x2 u01 u02 u12 : R)
    (h0 : c2 * x0 ^ 2 + c1 * x0 + c0 = 0) (h1 : c2 * x1 ^ 2 + c1 * x1 + c0 = 0)
    (h2 : c2 * x2 ^ 2 + c1 * x2 + c0 = 0) (hu01 : u01 * (x1 - x0) = 1)
    (hu02 : u02 * (x2 - x0) = 1) (hu12 : u12 * (x2 - x1) = 1) : c2 = 0 := by
  have cancel (x y u : R) (hx : c2 * x ^ 2 + c1 * x + c0 = 0)
      (hy : c2 * y ^ 2 + c1 * y + c0 = 0) (hu : u * (x - y) = 1) :
      c2 * (x + y) + c1 = 0 := by
    have hsub : (c2 * x ^ 2 + c1 * x + c0) - (c2 * y ^ 2 + c1 * y + c0) = 0 := by
      rw [hx, hy]
      ring
    have hfac :
        (c2 * x ^ 2 + c1 * x + c0) - (c2 * y ^ 2 + c1 * y + c0) =
          (x - y) * (c2 * (x + y) + c1) := by
      ring
    have hdiff : (x - y) * (c2 * (x + y) + c1) = 0 := by
      rw [← hfac]
      exact hsub
    have hmul := congrArg (fun t => u * t) hdiff
    rw [mul_zero, ← mul_assoc, hu, one_mul] at hmul
    exact hmul
  have sum10 : c2 * (x1 + x0) + c1 = 0 := cancel x1 x0 u01 h1 h0 hu01
  have sum20 : c2 * (x2 + x0) + c1 = 0 := cancel x2 x0 u02 h2 h0 hu02
  have hcross : c2 * (x1 - x2) = 0 := by
    have hlin : c2 * (x1 + x0) = c2 * (x2 + x0) := by
      rw [eq_neg_of_add_eq_zero_left sum10, eq_neg_of_add_eq_zero_left sum20]
    have hsub : c2 * (x1 + x0) - c2 * (x2 + x0) = 0 := by
      rw [hlin]
      ring
    rw [show c2 * (x1 + x0) - c2 * (x2 + x0) = c2 * (x1 - x2) by ring] at hsub
    exact hsub
  have hneg : u12 * (x1 - x2) = -1 := by
    rw [show x1 - x2 = -(x2 - x1) by ring, mul_neg, hu12]
  calc
    c2 = c2 * -(u12 * (x1 - x2)) := by rw [hneg]; ring
    _ = -(u12 * (c2 * (x1 - x2))) := by ring
    _ = -(u12 * 0) := by rw [hcross]
    _ = 0 := by ring

/-- Vanishing of `b · (1 - b)` is the idempotent law `b = b ^ 2`. -/
theorem bit_idempotent_of_mul_complement (b : R) (hb : b * (1 - b) = 0) : b = b ^ 2 := by
  apply eq_of_sub_eq_zero
  rw [show b - b ^ 2 = b * (1 - b) by ring, hb]

/-- Three accepting challenges force `b · (1 - b) = 0`, hence `b = b ^ 2`. -/
theorem bit_square_of_three_challenges (b a x0 x1 x2 u01 u02 u12 : R)
    (h0 : bitResp b a x0 * (x0 - bitResp b a x0) = 0)
    (h1 : bitResp b a x1 * (x1 - bitResp b a x1) = 0)
    (h2 : bitResp b a x2 * (x2 - bitResp b a x2) = 0)
    (hu01 : u01 * (x1 - x0) = 1) (hu02 : u02 * (x2 - x0) = 1)
    (hu12 : u12 * (x2 - x1) = 1) : b * (1 - b) = 0 ∧ b = b ^ 2 := by
  have eval (x : R) (hx : bitResp b a x * (x - bitResp b a x) = 0) :
      b * (1 - b) * x ^ 2 + (a * (1 - 2 * b)) * x + -(a ^ 2) = 0 := by
    have hid := bitResp_quad_identity b a x
    rw [hx] at hid
    rw [show b * (1 - b) * x ^ 2 + (a * (1 - 2 * b)) * x + -(a ^ 2) =
        b * (1 - b) * x ^ 2 + a * (1 - 2 * b) * x - a ^ 2 by ring]
    exact hid.symm
  have hc2 : b * (1 - b) = 0 :=
    bit_sigma_three_challenge_extract (b * (1 - b)) (a * (1 - 2 * b)) (-(a ^ 2)) x0 x1 x2
      u01 u02 u12 (eval x0 h0) (eval x1 h1) (eval x2 h2) hu01 hu02 hu12
  exact ⟨hc2, bit_idempotent_of_mul_complement b hc2⟩

end VerifiedGrothKohlweiss.BitSigmaConstraint
