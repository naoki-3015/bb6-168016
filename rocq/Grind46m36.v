Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u26526 : 1 <= 13158009631.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s16312 : 20442766 <= 21009901.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
