Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s9914 : 100456519 + 1 <= 5868482478.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P72s8872 : 15183192 <= 20602797.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
