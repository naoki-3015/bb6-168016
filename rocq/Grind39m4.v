Require Import Arith Lia.
Require Import Grind39h.
Lemma P71s763 : 345307766 + 1 <= 2589186772.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P71u342 : 1 <= 22875955.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
