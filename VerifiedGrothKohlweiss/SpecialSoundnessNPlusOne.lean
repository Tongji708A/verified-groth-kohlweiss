import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

namespace VerifiedGrothKohlweiss.SpecialSoundnessNPlusOne

variable {R : Type*} [CommRing R]

private lemma inv_mul_eq (u d a h w : R) (hu : u * d = 1) (hd : d * a = h * w) :
    a = h * (u * w) := by
  calc
    a = (u * d) * a := by rw [hu]; ring
    _ = u * (d * a) := by ring
    _ = u * (h * w) := by rw [hd]
    _ = h * (u * w) := by ring

/-- Two accepting challenges with a unit gap extract the opening of `C_target` to `0`. -/
theorem gk_n1_two_challenge_extract (x0 x1 C_target D0 h z0 z1 u01 : R)
    (h0 : x0 * C_target - D0 = h * z0) (h1 : x1 * C_target - D0 = h * z1)
    (hu : u01 * (x1 - x0) = 1) : C_target = h * (u01 * (z1 - z0)) := by
  have hdiff : (x1 - x0) * C_target = h * (z1 - z0) := by
    have hsub : (x1 * C_target - D0) - (x0 * C_target - D0) = h * z1 - h * z0 := by rw [h1, h0]
    convert hsub using 1 <;> ring
  exact inv_mul_eq u01 (x1 - x0) C_target h (z1 - z0) hu hdiff

/-- Three accepting challenges; the randomness is the second divided difference. -/
theorem gk_n2_three_challenge_extract (x0 x1 x2 C_target D1 D0 h z0 z1 z2 u01 u02 u12 : R)
    (e0 : x0 ^ 2 * C_target - x0 * D1 - D0 = h * z0)
    (e1 : x1 ^ 2 * C_target - x1 * D1 - D0 = h * z1)
    (e2 : x2 ^ 2 * C_target - x2 * D1 - D0 = h * z2)
    (hu01 : u01 * (x1 - x0) = 1) (hu02 : u02 * (x2 - x0) = 1) (hu12 : u12 * (x2 - x1) = 1) :
    C_target = h * (u12 * (u02 * (z2 - z0) - u01 * (z1 - z0))) := by
  have reduce (x z u : R) (e : x ^ 2 * C_target - x * D1 - D0 = h * z) (hu : u * (x - x0) = 1) :
      (x + x0) * C_target - D1 = h * (u * (z - z0)) := by
    have hfac : (x - x0) * ((x + x0) * C_target - D1) = h * (z - z0) := by
      have hsub : (x ^ 2 * C_target - x * D1 - D0) - (x0 ^ 2 * C_target - x0 * D1 - D0) =
          h * z - h * z0 := by rw [e, e0]
      convert hsub using 1 <;> ring
    exact inv_mul_eq u (x - x0) ((x + x0) * C_target - D1) h (z - z0) hu hfac
  have s1 := reduce x1 z1 u01 e1 hu01
  have s2 := reduce x2 z2 u02 e2 hu02
  have hsub : (x2 - x1) * C_target = h * (u02 * (z2 - z0) - u01 * (z1 - z0)) := by
    have hgap : ((x2 + x0) * C_target - D1) - ((x1 + x0) * C_target - D1) =
        h * (u02 * (z2 - z0)) - h * (u01 * (z1 - z0)) := by rw [s2, s1]
    convert hgap using 1 <;> ring
  exact inv_mul_eq u12 (x2 - x1) C_target h (u02 * (z2 - z0) - u01 * (z1 - z0)) hu12 hsub

private lemma cubic_shift (x x0 C D2 D1 D0 : R) :
    x ^ 3 * C - x ^ 2 * D2 - x * D1 - D0 =
      (x - x0) ^ 3 * C + (x - x0) ^ 2 * (3 * x0 * C - D2) +
        (x - x0) * (3 * x0 ^ 2 * C - 2 * x0 * D2 - D1) +
        (x0 ^ 3 * C - x0 ^ 2 * D2 - x0 * D1 - D0) := by ring

/-- Four challenges reduce, after the shift `d = x - x0`, to the three-challenge extractor. -/
theorem gk_n3_four_challenge_extract
    (x0 x1 x2 x3 C_target D2 D1 D0 h z0 z1 z2 z3 u01 u02 u03 u12 u13 u23 : R)
    (e0 : x0 ^ 3 * C_target - x0 ^ 2 * D2 - x0 * D1 - D0 = h * z0)
    (e1 : x1 ^ 3 * C_target - x1 ^ 2 * D2 - x1 * D1 - D0 = h * z1)
    (e2 : x2 ^ 3 * C_target - x2 ^ 2 * D2 - x2 * D1 - D0 = h * z2)
    (e3 : x3 ^ 3 * C_target - x3 ^ 2 * D2 - x3 * D1 - D0 = h * z3)
    (hu01 : u01 * (x1 - x0) = 1) (hu02 : u02 * (x2 - x0) = 1) (hu03 : u03 * (x3 - x0) = 1)
    (hu12 : u12 * (x2 - x1) = 1) (hu13 : u13 * (x3 - x1) = 1) (hu23 : u23 * (x3 - x2) = 1) :
    ∃ r_ext : R, C_target = h * r_ext := by
  let E2 : R := 3 * x0 * C_target - D2
  let E1 : R := 3 * x0 ^ 2 * C_target - 2 * x0 * D2 - D1
  let E0 : R := x0 ^ 3 * C_target - x0 ^ 2 * D2 - x0 * D1 - D0
  have hE0 : E0 = h * z0 := by simpa [E0] using e0
  have descend (x z u : R) (e : x ^ 3 * C_target - x ^ 2 * D2 - x * D1 - D0 = h * z)
      (hu : u * (x - x0) = 1) :
      (x - x0) ^ 2 * C_target - (x - x0) * (-E2) - (-E1) = h * (u * (z - z0)) := by
    have hfac : (x - x0) * ((x - x0) ^ 2 * C_target + (x - x0) * E2 + E1) = h * (z - z0) := by
      have hsum : (x - x0) ^ 3 * C_target + (x - x0) ^ 2 * E2 + (x - x0) * E1 + E0 = h * z := by
        simpa [E2, E1, E0] using (e.symm.trans (cubic_shift x x0 C_target D2 D1 D0)).symm
      have hkill : ((x - x0) ^ 3 * C_target + (x - x0) ^ 2 * E2 + (x - x0) * E1 + E0) - E0 =
          h * z - h * z0 := by rw [hsum, hE0]
      convert hkill using 1 <;> ring
    have hdiv := inv_mul_eq u (x - x0) ((x - x0) ^ 2 * C_target + (x - x0) * E2 + E1) h
      (z - z0) hu hfac
    convert hdiv using 1; ring
  exact ⟨_, gk_n2_three_challenge_extract (x1 - x0) (x2 - x0) (x3 - x0) C_target (-E2) (-E1) h
      (u01 * (z1 - z0)) (u02 * (z2 - z0)) (u03 * (z3 - z0)) u12 u13 u23
      (descend x1 z1 u01 e1 hu01) (descend x2 z2 u02 e2 hu02) (descend x3 z3 u03 e3 hu03)
      (by simpa [sub_sub_sub_cancel_right] using hu12)
      (by simpa [sub_sub_sub_cancel_right] using hu13)
      (by simpa [sub_sub_sub_cancel_right] using hu23)⟩

/-- A non-unit challenge gap in `ℤ × ℤ` accepts while slot 2 of `C_target` stays unopened. -/
theorem gk_nonunit_challenge_soundness_witness :
    ∃ x0 x1 C_target D0 h z0 z1 : ℤ × ℤ,
      x1 - x0 = (1, 0) ∧ x0 * C_target - D0 = h * z0 ∧ x1 * C_target - D0 = h * z1 ∧
        ∀ r : ℤ × ℤ, ¬ C_target = h * r := by
  refine ⟨(0, 0), (1, 0), (0, 1), (0, 0), (1, 0), (0, 0), (0, 0), rfl, rfl, rfl, ?_⟩
  intro r hr
  have hsnd := congrArg Prod.snd hr
  simp [Prod.snd_mul] at hsnd

end VerifiedGrothKohlweiss.SpecialSoundnessNPlusOne
