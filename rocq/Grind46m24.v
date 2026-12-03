Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s16282 : 47316076512 <= 48539569758.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s24092 : 20407275 <= 26315486.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
