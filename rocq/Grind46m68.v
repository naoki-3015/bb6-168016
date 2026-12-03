Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s16245 : 404417349 + 2 <= 1627910598.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
