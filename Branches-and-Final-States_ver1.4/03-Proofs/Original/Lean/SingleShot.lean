import Quantum

/- 单份样本。使用 Quantum 中的整数化测后矩阵。
   只核对 GHZ 正相态、第一次报正、随后测 Z 的有限代数。
   表项按 000,001,...,111 排列，各占对应矩阵对角元的 1/8。
   选择规则的第 i 位为 1 表示见到 i 猜甲，否则猜乙。 -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace SingleShot
open QuantumAudit

def massA (i : Nat) : Int := 4 * g i i
def massB (i : Nat) : Int := big 1 i i

theorem from_measurements (i : Fin 8) :
    sandwich (big 1) i.val i.val = massA i.val ∧
    group (fun a => sandwich (fine a)) 1 i.val i.val = 16 * massB i.val :=
  two_updates i i

theorem z_counts : ∀ i : Fin 8,
    massA i.val = (if i.val = 0 ∨ i.val = 7 then 4 else 0) ∧ massB i.val = 1 := by
  decide +kernel

theorem different_cases :
    massA 1 = 0 ∧ massB 1 = 1 ∧ massA 0 = 4 ∧ massB 0 = 1 := by
  decide +kernel

/- 先验各半。猜对概率为 score / 16。129 = 2^7 + 2^0。 -/
def score (rule : Nat) : Int :=
  (List.range 8).foldl
    (fun t i => t + (if bit rule i = 1 then massA i else massB i)) 0

theorem best_on_z : score 129 = 14 ∧ ∀ t : Fin 256, score t.val ≤ 14 := by
  decide +kernel

#print axioms from_measurements
#print axioms z_counts
#print axioms different_cases
#print axioms best_on_z
end SingleShot
