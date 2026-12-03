Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s26476 : 10298636489 <= 11155742314.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78u32427 : 1 <= 20776181.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
