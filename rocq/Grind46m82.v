Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s10047 : 183190670 + 1 <= 977604950.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
