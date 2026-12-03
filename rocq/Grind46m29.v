Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u33721 : 1 <= 28656389833.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s26537 : 19816596 + 1 <= 24069269.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
