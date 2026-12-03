Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s26526 : 13158009631 <= 13438517066.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s11973 : 15866387 + 2 <= 21963924.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
