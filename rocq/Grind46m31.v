Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s11254 : 19194622793 <= 20889256363.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78u4172 : 1 <= 23884068.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
