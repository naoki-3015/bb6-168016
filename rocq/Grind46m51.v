Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s26472 : 428552909 + 1 <= 4004534634.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s28298 : 15169508 <= 17929891.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
