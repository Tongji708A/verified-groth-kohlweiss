import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

namespace VerifiedGrothKohlweiss.CommitmentCancellation

open Finset BigOperators

variable {R : Type*} [CommRing R]

def pedCom (g h m r : R) : R :=
  g * m + h * r

theorem pedCom_add (g h m1 m2 r1 r2 : R) :
    pedCom g h (m1 + m2) (r1 + r2) = pedCom g h m1 r1 + pedCom g h m2 r2 := by
  unfold pedCom; ring

theorem pedCom_smul (g h c m r : R) :
    c * pedCom g h m r = pedCom g h (c * m) (c * r) := by
  unfold pedCom; ring

theorem gk_zero_commitment_blind_hom (g h r1 r2 : R) :
    pedCom g h 0 r1 - pedCom g h 0 r2 = pedCom g h 0 (r1 - r2) := by
  unfold pedCom; ring

lemma sum_mul_const {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) (c : R) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_mul, ih]
lemma mul_sum_const {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : R) (f : ι → R) :
    c * ∑ i ∈ s, f i = ∑ i ∈ s, c * f i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, mul_add, ih]
lemma sum_sum_comm {ι κ : Type*} [DecidableEq ι] (s : Finset ι) (t : Finset κ) (f : ι → κ → R) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, ih, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_insert ha]

lemma pedCom_zero_sum_smul {n : ℕ} (g h : R) (a rho : Fin n → R) :
    ∑ d : Fin n, a d * pedCom g h 0 (rho d) = pedCom g h 0 (∑ d : Fin n, a d * rho d) := by
  unfold pedCom
  simp only [mul_zero, zero_add]
  have hcomm : ∑ d : Fin n, a d * (h * rho d) = ∑ d : Fin n, h * (a d * rho d) := by
    refine sum_congr rfl fun d _ => ?_
    ring
  rw [hcomm, ← mul_sum_const]

theorem gk_commitment_linear_cancellation {N n : ℕ} (g h x r_secret : R) (C : Fin N → R)
    (ℓ : Fin N) (hC : C ℓ = pedCom g h 0 r_secret) (coeff : Fin N → Fin n → R)
    (rho : Fin n → R) :
    (∑ k : Fin N,
        ((if k = ℓ then (1 : R) else 0) * x ^ n + ∑ d : Fin n, coeff k d * x ^ (d : ℕ)) * C k) -
      (∑ d : Fin n, x ^ (d : ℕ) * (∑ k : Fin N, coeff k d * C k + pedCom g h 0 (rho d))) =
      pedCom g h 0 (x ^ n * r_secret - ∑ d : Fin n, x ^ (d : ℕ) * rho d) := by
  have hexpand :
      (∑ k : Fin N,
          ((if k = ℓ then (1 : R) else 0) * x ^ n + ∑ d : Fin n, coeff k d * x ^ (d : ℕ)) * C k) =
        (∑ k : Fin N, (if k = ℓ then (1 : R) else 0) * x ^ n * C k) +
          ∑ k : Fin N, (∑ d : Fin n, coeff k d * x ^ (d : ℕ)) * C k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hhigh :
      (∑ k : Fin N, (if k = ℓ then (1 : R) else 0) * x ^ n * C k) = x ^ n * C ℓ := by
    rw [sum_eq_single (s := univ) ℓ
      (fun k _ hk => by
        have hk0 : (if k = ℓ then (1 : R) else 0) = 0 := by simp [hk]
        rw [hk0]; ring)
      (fun hℓ => absurd (mem_univ ℓ) hℓ)]
    simp
  have hlow :
      (∑ k : Fin N, (∑ d : Fin n, coeff k d * x ^ (d : ℕ)) * C k) =
        ∑ d : Fin n, x ^ (d : ℕ) * ∑ k : Fin N, coeff k d * C k := by
    rw [show (∑ k : Fin N, (∑ d : Fin n, coeff k d * x ^ (d : ℕ)) * C k) =
        ∑ k : Fin N, ∑ d : Fin n, coeff k d * x ^ (d : ℕ) * C k by
      refine sum_congr rfl fun k _ => ?_
      exact sum_mul_const _ _ _]
    rw [sum_sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum_const univ (x ^ (d : ℕ)) (fun k => coeff k d * C k)]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hsplit :
      (∑ d : Fin n, x ^ (d : ℕ) * (∑ k : Fin N, coeff k d * C k + pedCom g h 0 (rho d))) =
        (∑ d : Fin n, x ^ (d : ℕ) * ∑ k : Fin N, coeff k d * C k) +
          ∑ d : Fin n, x ^ (d : ℕ) * pedCom g h 0 (rho d) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    ring
  have hsecret : x ^ n * C ℓ = pedCom g h 0 (x ^ n * r_secret) := by
    rw [hC, pedCom_smul, mul_zero]
  calc
    (∑ k : Fin N,
          ((if k = ℓ then (1 : R) else 0) * x ^ n + ∑ d : Fin n, coeff k d * x ^ (d : ℕ)) *
            C k) -
        (∑ d : Fin n, x ^ (d : ℕ) * (∑ k : Fin N, coeff k d * C k + pedCom g h 0 (rho d))) =
        (∑ k : Fin N, (if k = ℓ then (1 : R) else 0) * x ^ n * C k) +
            (∑ k : Fin N, (∑ d : Fin n, coeff k d * x ^ (d : ℕ)) * C k) -
          ((∑ d : Fin n, x ^ (d : ℕ) * ∑ k : Fin N, coeff k d * C k) +
            ∑ d : Fin n, x ^ (d : ℕ) * pedCom g h 0 (rho d)) := by
      rw [hexpand, hsplit]
    _ = x ^ n * C ℓ + (∑ d : Fin n, x ^ (d : ℕ) * ∑ k : Fin N, coeff k d * C k) -
          ((∑ d : Fin n, x ^ (d : ℕ) * ∑ k : Fin N, coeff k d * C k) +
            ∑ d : Fin n, x ^ (d : ℕ) * pedCom g h 0 (rho d)) := by
      rw [hhigh, hlow]
    _ = x ^ n * C ℓ - ∑ d : Fin n, x ^ (d : ℕ) * pedCom g h 0 (rho d) := by
      ring
    _ = pedCom g h 0 (x ^ n * r_secret) - pedCom g h 0 (∑ d : Fin n, x ^ (d : ℕ) * rho d) := by
      rw [hsecret, pedCom_zero_sum_smul]
    _ = pedCom g h 0 (x ^ n * r_secret - ∑ d : Fin n, x ^ (d : ℕ) * rho d) :=
      gk_zero_commitment_blind_hom g h _ _

end VerifiedGrothKohlweiss.CommitmentCancellation
