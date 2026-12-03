Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u16258 : 1 <= 38389245591.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s30271 : 3980519 + 2 <= 24225912.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
