Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s8318 : 165982176 + 1 <= 244401234.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
