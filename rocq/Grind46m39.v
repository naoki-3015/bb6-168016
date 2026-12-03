Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s16254 : 1787838220 + 1 <= 10702308948.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78u16312 : 1 <= 20442766.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
