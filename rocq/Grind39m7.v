Require Import Arith Lia.
Require Import Grind39h.
Lemma P71s754 : 113409430 + 2 <= 420067288.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
