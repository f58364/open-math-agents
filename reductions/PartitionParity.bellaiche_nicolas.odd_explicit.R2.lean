import FormalConjectures.Paper.PartitionParity
import Mathlib

/-!
Alternative reduction of Bellaiche--Nicolas to a finite certificate,
an explicit prime-counting bound via Eichhorn (2009), and an effective
class-number estimate using Ono--Swaminathan (arXiv:2509.09553v4, Theorem 1).
The three inputs are hypotheses, not claimed formalized.
Scalar comparisons adapt the existing R1 reduction.
Credit: @f58364.
-/
namespace OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2
open Real

def H1 : Prop := ∀ x : ℝ, 2 ≤ x → x ≤ 10^10 →
  0.037 * sqrt x / log x ^ (7/8 : ℝ) ≤
    ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

def H2 : Prop := ∀ x : ℝ, 10^10 ≤ x →
  sqrt x / log x ≤
    ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

def H3 : Prop := ∀ x : ℝ, exp (exp 24) ≤ x →
  sqrt x / 32000 ≤
    ({n : ℕ | n ≤ x ∧ Odd (Nat.partitionNumber n)}.ncard : ℝ)

lemma middle_bridge {x : ℝ} (hx : 2 ≤ x) (hmax : x ≤ exp (exp 24)) :
    0.037 * sqrt x / log x ^ (7/8 : ℝ) ≤ sqrt x / log x := by
  have hl : 0 < log x := log_pos (by linarith)
  have hu : log x ≤ exp 24 := by
    calc
      log x ≤ log (exp (exp 24)) := log_le_log (by linarith) hmax
      _ = exp 24 := log_exp _
  have hp : (log x) ^ (1/8 : ℝ) ≤ exp 3 := by
    calc
      (log x) ^ (1/8 : ℝ) ≤ (exp 24) ^ (1/8 : ℝ) :=
        rpow_le_rpow hl.le hu (by norm_num)
      _ = exp 3 := by
        rw [rpow_def_of_pos (exp_pos 24), log_exp]
        norm_num
  have he : exp 3 ≤ 27 := by
    calc
      exp 3 = (exp 1) ^ (3 : ℕ) := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3 : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ = 27 := by norm_num
  have hc : 0.037 * (log x) ^ (1/8 : ℝ) ≤ 1 := by
    linarith [hp.trans he]
  have hd : 0 < (log x) ^ (7/8 : ℝ) := rpow_pos_of_pos hl _
  have hs : (log x) ^ (7/8 : ℝ) * (log x) ^ (1/8 : ℝ) = log x := by
    rw [← rpow_add hl, show (7/8 : ℝ) + 1/8 = 1 by norm_num, rpow_one]
  apply (div_le_div_iff₀ hd hl).2
  calc
    (0.037 * sqrt x) * log x =
        (0.037 * sqrt x) * ((log x) ^ (7/8 : ℝ) * (log x) ^ (1/8 : ℝ)) :=
      congrArg ((0.037 * sqrt x) * ·) hs.symm
    _ = (0.037 * (log x) ^ (1/8 : ℝ)) * sqrt x * (log x) ^ (7/8 : ℝ) := by ring
    _ ≤ 1 * sqrt x * (log x) ^ (7/8 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sqrt_nonneg x)) hd.le
    _ = sqrt x * (log x) ^ (7/8 : ℝ) := by ring

lemma large_bridge {x : ℝ} (hx : 2 ≤ x) (hmin : exp (exp 24) ≤ x) :
    0.037 * sqrt x / log x ^ (7/8 : ℝ) ≤ sqrt x / 32000 := by
  have hl : 0 < log x := log_pos (by linarith)
  have hu : exp 24 ≤ log x := by
    calc
      exp 24 = log (exp (exp 24)) := (log_exp _).symm
      _ ≤ log x := log_le_log (exp_pos _) hmin
  have hp : exp 21 ≤ (log x) ^ (7/8 : ℝ) := by
    calc
      exp 21 = (exp 24) ^ (7/8 : ℝ) := by
        rw [rpow_def_of_pos (exp_pos 24), log_exp]
        norm_num
      _ ≤ (log x) ^ (7/8 : ℝ) :=
        rpow_le_rpow (exp_pos _).le hu (by norm_num)
  have he : (1184 : ℝ) ≤ exp 21 := by
    calc
      (1184 : ℝ) ≤ (2 : ℝ) ^ (21 : ℕ) := by norm_num
      _ ≤ (exp 1) ^ (21 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
      _ = exp 21 := by rw [← exp_nat_mul]; norm_num
  have hd : 0 < (log x) ^ (7/8 : ℝ) := rpow_pos_of_pos hl _
  apply (div_le_div_iff₀ hd (by norm_num : (0 : ℝ) < 32000)).2
  calc
    (0.037 * sqrt x) * 32000 = sqrt x * 1184 := by ring
    _ ≤ sqrt x * (log x) ^ (7/8 : ℝ) :=
      mul_le_mul_of_nonneg_left (he.trans hp) (sqrt_nonneg x)

theorem main : H1 → H2 → H3 → type_of% @PartitionParity.bellaiche_nicolas.odd_explicit := by
  intro hfinite hmiddle hlarge x hx
  by_cases hsmall : x ≤ (10 : ℝ)^10
  · exact hfinite x hx hsmall
  by_cases hmid : x ≤ exp (exp 24)
  · exact (middle_bridge hx hmid).trans (hmiddle x (lt_of_not_ge hsmall).le)
  · exact (large_bridge hx (lt_of_not_ge hmid).le).trans (hlarge x (lt_of_not_ge hmid).le)

end OMA.R_PartitionParity_bellaiche_nicolas_odd_explicit_R2
